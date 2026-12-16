"""Compare this checkout with the archive embedded in the two alphaXiv v1 PDFs."""
import hashlib
from pathlib import Path
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "verification.zip"
EXPECTED = "db0b27ffb858b1205942ab69da30965ce8fdbbb2406accdf6fbfcbe289c0997f"


def main():
    if sys.version_info < (3, 10):
        sys.exit("The tests need Python 3.10 or newer. Try python3.12 -IB check_bundle.py")
    if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != EXPECTED:
        sys.exit("verification.zip differs from the published attachment")

    with zipfile.ZipFile(ARCHIVE) as archive:
        files = archive.namelist()
        for name in files:
            path = ROOT / name
            if (not path.is_file() or path.is_symlink()
                    or not path.resolve().is_relative_to(ROOT)
                    or path.read_bytes() != archive.read(name)):
                sys.exit(f"Missing or changed file: {name}")
    print(f"PASS {len(files)} files match the published attachment", flush=True)

    subprocess.run(
        [sys.executable, "-IB", "check.py", "--test-mutations"],
        cwd=ROOT / "verification",
        check=True,
    )


if __name__ == "__main__":
    main()
