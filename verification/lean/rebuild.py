"""Rebuild the local source closure, then replay each module with the pinned kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
VERSION = "4.33.1"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
INVENTORY = "fbcaac00f57014ec8efa52852d3304492cd5c9e781d9ff336219c851ec9d2020"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd, env, cwd=ROOT):
    process = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
    if process.returncode or "PANIC" in process.stdout:
        print(process.stdout, file=sys.stderr)
        raise RuntimeError(f"{cmd[0]} returned {process.returncode}")
    return process.stdout


def require(ok, why):
    if not ok:
        raise ValueError(why)


def parse_axioms(log, requested):
    """Match one recognized answer per requested declaration in this module."""
    require(len(set(requested)) == len(requested), "Duplicate axiom query")
    reports = {}
    chunks = re.split(r"\n(?=')", log.strip()) if log.strip() else []
    for chunk in chunks:
        match = re.fullmatch(
            r"'(\S+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])",
            chunk.strip(),
        )
        require(match is not None, f"Unrecognized axiom report {chunk[:120]}")
        name, raw = match.groups()
        require(name not in reports and name in requested, f"Unexpected or repeated name {name}")
        values = [item.strip() for item in raw.split(",")] if raw else []
        require(set(values) <= ALLOWED and len(values) == len(set(values)),
                f"Unexpected or duplicated axiom in {name}")
        reports[name] = sorted(values)
    require(list(reports) == list(requested), "Missing or reordered axiom report")
    return reports


def check_parser():
    none = "'T.zero' does not depend on any axioms"
    some = "'T.use' depends on axioms: [propext, Quot.sound]"
    both = none + "\n" + some
    names = ["T.zero", "T.use"]
    require(parse_axioms(both, names) == {"T.zero": [], "T.use": ["Quot.sound", "propext"]},
            "Positive axiom parser control failed")
    invalid = [none, none + "\n" + none, both + "\n" + some, both.replace("T.use", "T.other"),
               both.replace("propext", "sorryAx"), both.replace("propext", "Quot.sound"),
               both.replace("depends on", "might require"), both + "\nextra", some + "\n" + none]
    for case in invalid:
        try:
            parse_axioms(case, names)
        except ValueError:
            continue
        raise ValueError(f"Bad axiom report accepted {case}")
    return len(invalid)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="Directory holding the pinned external packages, with Mathlib built")
    parser.add_argument("--toolchain", type=Path, help="Lean installation prefix")
    parser.add_argument("--receipt", type=Path, help="Write an optional machine-readable receipt")
    parser.add_argument("--save-objects", type=Path,
                        help="Optional new output directory for post-replay inspection")
    args = parser.parse_args()
    if args.receipt:
        require(not args.receipt.exists() and not args.receipt.is_symlink(), "Receipt exists")
    if args.save_objects:
        require(not args.save_objects.exists() and not args.save_objects.is_symlink(),
                "The requested object output already exists")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    env.update(LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
    if args.toolchain:
        prefix = args.toolchain.resolve()
    else:
        prefix = Path(run(["lean", "--print-prefix"], env).strip())
    env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]
    compiler = prefix / "bin/lean"
    version = run([compiler, "--version"], env).strip()
    require(f"version {VERSION}," in version and COMMIT in version, version)
    print(version, flush=True)
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    pins = {row["name"]: row["rev"] for row in manifest["packages"]}
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
            "Toolchain file mismatch")
    require(pins["mathlib"] == MATHLIB, "Mathlib revision mismatch")
    libs = []
    for name, revision in pins.items():
        path = (args.packages / name).resolve()
        require(run(["git", "-C", path, "rev-parse", "HEAD"], env).strip() == revision,
                f"Wrong revision in {name}")
        lib = path / ".lake/build/lib/lean"
        if lib.exists():
            libs.append(lib)
    location = ROOT / "audit-index.json"
    require(sha(location) == INVENTORY, "Index changed")
    index = json.loads(location.read_bytes())
    MODULES = index["modules"]
    TARGETS = index["axioms"]
    require(pins == index["pins"], "Package revision drift")
    found = {p.stem for p in ROOT.glob("*.lean")}
    require(found == set(MODULES) and len(MODULES) == len(found) == 43, "Source set")
    require(MODULES[-1] == "MincutAudit" and len(TARGETS) == 523, "Audit set")
    checksums = {}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(Path(name).name == name and name not in checksums, "Manifest entry")
        checksums[name] = digest
        require(not (ROOT / name).is_symlink() and sha(ROOT / name)==digest, "Changed " + name)
    required = {m+".lean" for m in MODULES} | {"README.md", "lakefile.toml",
                "lake-manifest.json", "lean-toolchain", "audit-index.json", "rebuild.py"}
    require(set(checksums)==required, "Manifest coverage")
    require(index["sources"]=={m:checksums[m+".lean"] for m in MODULES}, "Source anchors")
    require(json.loads((ROOT / "lakefile.toml").read_text().split("roots = ",1)[1])==MODULES,
            "Lake roots")
    # Bind every declared module to the single root used by --fresh.
    reached, stack = set(), [MODULES[-1]]
    while stack:
        name = stack.pop()
        if name in reached:
            continue
        reached.add(name)
        src = (ROOT / (name + ".lean")).read_text()
        stack.extend(x for x in re.findall(r"^import\s+(\S+)", src, re.M) if x in found)
    require(reached == found, "The replay root must include every local module")
    parser_checks = check_parser()
    reports = {}
    records = {}
    with tempfile.TemporaryDirectory(prefix="two-forests-") as directory:
        out = Path(directory).resolve()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *libs]))
        require(not list(out.iterdir()), "Local object directory was not empty")
        require(not any((p / (m + ".olean")).exists() for p in [prefix / "lib/lean", *libs]
                        for m in MODULES), "Local module shadowed by an external library")
        compiled = set()
        for module in MODULES:
            src = ROOT / (module + ".lean")
            source = src.read_text()
            require(not re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|run_cmd)\b", source),
                    f"Unexpected proof shortcut in {module}")
            command = [compiler, "-j1", "-DautoImplicit=false", "-R", ROOT, src]
            actual = {Path(p).resolve() for p in run(command + ["--deps"], env).splitlines()}
            imports = re.findall(r"^import\s+(\S+)", source, re.M)
            local = [x for x in imports if x in MODULES]
            require(set(local) <= compiled, "Imports are out of order in " + module)
            expected = {out / (name + ".olean") for name in local}
            require({p for p in actual if p.is_relative_to(out)} == expected,
                    f"Wrong local imports in {module}")
            external = [prefix.resolve() / "lib/lean", *libs]
            require(all(p in expected or any(p.is_relative_to(lib.resolve()) for lib in external)
                        for p in actual), f"Unexpected dependency in {module}")
            for dep in expected:
                require(sha(dep) == records[dep.stem]["object_sha256"], "Object drift " + dep.stem)
            obj = out / (module + ".olean")
            log = run(command + ["-o", obj], env)
            require("warning:" not in log and "error:" not in log, log)
            requested = re.findall(r"^#print axioms (\S+)$", source, re.M)
            answers = parse_axioms(log, requested)
            require(not (set(reports) & set(answers)), "Repeated axiom query across modules")
            require(answers == {x:TARGETS[x] for x in requested},
                    "Named axiom mismatch in "+module)
            reports.update(answers)
            records[module] = {"source_sha256": sha(src), "object_sha256": sha(obj),
                               "direct_imports": imports}
            compiled.add(module)
            print(f"Compiled {module}", flush=True)
        require(set(reports) == set(TARGETS), "Incomplete audit or unexpected declarations")
        require(reports==TARGETS, "Unexpected assumption use")
        print("Checking every module with leanchecker", flush=True)
        normal = run([prefix / "bin/leanchecker", "-v", *MODULES], env, cwd=out)
        replay = re.findall(r"^replaying (\S+)$", normal, re.M)
        require(sorted(replay)==sorted(MODULES), "Incomplete ordinary replay")
        print("Checking the entire closure from an empty environment", flush=True)
        fresh = run([prefix / "bin/leanchecker", "-v", "--fresh", MODULES[-1]], env, cwd=out)
        require(fresh.strip()=="replaying MincutAudit with --fresh", fresh[:280])
        require(all(sha(out / (m+".olean")) == r["object_sha256"] for m,r in records.items()),
                "Compiled object changed during replay")
        require(all(sha(ROOT / m) == d for m,d in checksums.items()), "Input drift")
        if args.save_objects:
            args.save_objects.mkdir(parents=True,exist_ok=False)
            for m in MODULES:
                f = m+".olean"
                shutil.copyfile(out/f,args.save_objects/f)
                require(sha(args.save_objects/f)==records[m]["object_sha256"],"Object copy")
        if args.receipt:
            data={"lean":version, "index_sha256":INVENTORY,
                  "manifest_sha256":sha(ROOT/"SHA256SUMS"),"modules":records,
                  "axioms":reports, "parser_rejections":parser_checks,
                  "dependencies":pins,"replayed_by_leanchecker":sorted(replay),
                  "fresh_replay":fresh.strip(),"local_objects_at_start":0}
            with args.receipt.open("x") as fp:
                fp.write(json.dumps(data,sort_keys=True,indent=2)+"\n")
    print("PASS: 43 modules, 523 named checks and both kernel replays.")


if __name__=="__main__":
    main()
