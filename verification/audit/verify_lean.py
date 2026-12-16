"""Read a fresh project from a new directory and check outputs and controls."""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile, zipfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent.parent
AUDIT=ROOT/'audit'
EVIDENCE=ROOT/'evidence'
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def require(cond,why):
    if not cond: raise ValueError(why)

def mutate():
    rows=(AUDIT/'Reader.lean.in').read_text().splitlines()
    start=next(i for i,t in enumerate(rows) if t.startswith('example : '))
    edits=json.loads((AUDIT/'mutations.json').read_text())
    broken=[]
    for tag,slot,before,after in edits:
        src=rows[start+slot]
        require(src.count(before)==1 and before!=after,tag)
        broken.append(src.replace(before,after))
    require(len(set(broken))==len(edits)==51,'mutation coverage')
    return '\n'.join(rows[:start]+broken+['end','end Manuscript','']),start+1,broken

def probe(compiler,env,directory):
    def ask(source,code):
        r=subprocess.run([compiler,'-j1','-DautoImplicit=false','--stdin'],
                         cwd=directory,env=env,input=source,capture_output=True,text=True)
        require(r.returncode==code and not r.stderr and not re.search(
            r'warning:|PANIC|sorryAx|timeout|heartbeat',r.stdout,re.I), (r.stdout+r.stderr)[:460])
        return r.stdout
    for name,out in [('environment.lean.in','inventory.jsonl'),('types.lean.in','types.txt')]:
        ans=ask((AUDIT/name).read_text(),0)
        require(ans==(EVIDENCE/out).read_text(),out+' changed')
    good=ask((AUDIT/'Reader.lean.in').read_text(),0)
    expected='depends on axioms: [propext, Classical.choice, Quot.sound]'
    require(good.splitlines()==["'Manuscript."+n+"' "+expected for n in
                                ['graph_statement','failure','global_result']],'reader axiom list')
    bad,first,broken=mutate()
    diag=ask(bad,1)
    require(diag.startswith(good) and diag.count('error:')==len(broken),'unexpected rejection')
    entries=re.split(r'(?=^<stdin>:\d+:\d+: error:)',diag[len(good):],flags=re.M)[1:]
    require(len(entries)==len(broken),'diagnostic count')
    signatures=[]
    for index,(piece,line) in enumerate(zip(entries,broken)):
        m=re.fullmatch(r'<stdin>:(\d+):\d+: error: Type mismatch:?\n  (.+?)\nhas type\n(.+?)\nbut is expected to have type\n(.+)',piece.strip(),re.S)
        require(m and int(m[1])==first+index and m[2]==line.split(' := ')[-1] and
                m[3].strip()!=m[4].strip(),piece[:220])
        signatures.append(hashlib.sha256(piece.strip().encode()).hexdigest())
    return dict(positive=good.strip().splitlines(),rejected=len(broken),diagnostics=signatures)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--toolchain',type=Path,required=True)
    parser.add_argument('--packages',type=Path,required=True)
    parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    tc=args.toolchain.resolve();pkgs=args.packages.resolve()
    out=args.report.resolve()
    out.mkdir(parents=True,exist_ok=False)
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_'))}
    env.update(LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1',GIT_OPTIONAL_LOCKS='0',
               PATH=str(tc/'bin')+os.pathsep+env['PATH'])
    with tempfile.TemporaryDirectory(dir=out) as scratch:
        work=Path(scratch);proj=work/'source-lean';obj=work/'objects'
        scope=json.loads((AUDIT/'scope.json').read_bytes())
        arc=ROOT/'source-lean.zip'
        require(sha(arc)==scope['archive_sha256'],'wrong Lean ZIP')
        with zipfile.ZipFile(arc) as z:
            require(len(z.namelist())==len(set(z.namelist()))==50 and
                    all(re.fullmatch(r'source-lean/[A-Za-z0-9._-]+',i.filename) and
                        (i.external_attr>>28)==8 for i in z.infolist()),'invalid source archive')
            z.extractall(work)
        manifest=proj/'audit-index.json'
        require(sha(manifest)==scope['object_inventory_sha256'],'index mismatch')
        subprocess.run([sys.executable,'-IB',proj/'rebuild.py','--toolchain',tc,
                        '--packages',pkgs,'--receipt',out/'replay.json','--save-objects',obj],
                       check=True,env=env,cwd=work)
        libs=[pkgs/k/'.lake/build/lib/lean' for k in sorted(scope['dependencies'])]
        env['LEAN_PATH']=os.pathsep.join(map(str,[obj,*[p for p in libs if p.is_dir()]]))
        answer=probe(tc/'bin/lean',env,work)
        require(answer==json.loads((EVIDENCE/'consumer.json').read_text()),'changed consumer')
        (out/'consumer.json').write_text(json.dumps(answer,indent=2)+'\n')
    print('PASS independent reader and 51 type controls')
if __name__=='__main__': main()
