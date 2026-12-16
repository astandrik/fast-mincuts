"""Compare direct and Lake object declarations and isolate package metadata.

Supply only trusted .olean objects from completed local builds. The two
temporary serializations are byte comparisons. Neither is ever imported.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
SOURCE=HERE/'object-compare.lean.in'
SCOPE='b75dc0300ad4a3887fd532b9c85abbb8946657c2080e5da5bd385d4345828724'


def require(test, msg):
    if not test:
        raise ValueError(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def compare(lean,env,left,right,out,modules):
    paths={'LEFT_DIRECTORY':str(left),'RIGHT_DIRECTORY':str(right),
           'COMPARISON_DIRECTORY':str(out),'SELECTED_MODULES':','.join(modules)}
    return subprocess.run([lean,'-j1','-DautoImplicit=false','--stdin'],
                          cwd=out,env=env|paths,input=SOURCE.read_text(),text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def control(lean,env,tmp):
    # Same statement, different proof term. The negative outcome must come
    # from the comparison itself, even though both proofs pass the kernel.
    dirs=[]
    for p in ['_first','_second']:
        sub=tmp/p
        sub.mkdir()
        dirs.append(sub)
        (sub/'Contrast.lean').write_text('theorem selected (P : Prop) '
            '(_first _second : P) : P := '+p+'\n')
        r=subprocess.run([lean,'-j1','-DautoImplicit=false','Contrast.lean',
                          '-o','Contrast.olean'],env=env,text=True,capture_output=True,cwd=sub)
        require(r.returncode==0 and not (r.stdout+r.stderr).strip(),'Control compiler')
    r=compare(lean,env,*dirs,tmp,['Contrast'])
    require(r.returncode==1 and 'Different declarations in Contrast at selected' in r.stdout
        and r.stdout.count('error:')==1,'Changed proof was not detected: '+r.stdout[-600:])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--toolchain',type=Path,required=True)
    ap.add_argument('--direct',type=Path,required=True)
    ap.add_argument('--lake',type=Path,required=True)
    ap.add_argument('--left',type=Path,required=True)
    ap.add_argument('--right',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    require(not args.output.exists(),'Choose a new report path')
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_'))}
    env.update(LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1')
    compiler=args.toolchain.resolve()/'bin/lean'
    version=subprocess.check_output([compiler,'--version'],env=env,text=True).strip()
    require('819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,'Wrong compiler')
    require(sha(HERE/'scope.json')==SCOPE,'Manifest mismatch')
    direct=json.loads(args.direct.read_bytes())
    lake=json.loads(args.lake.read_bytes())
    scope=json.loads((HERE/'scope.json').read_bytes())
    require(direct['index_sha256']==scope['object_inventory_sha256'] and
        lake['archive_sha256']==scope['archive_sha256'] and
        direct['dependencies']==lake['pins']==scope['dependencies'],'Build identity')
    left=args.left.resolve()
    right=args.right.resolve()
    require(not left.samefile(right),'Same object directory')
    modules=sorted(scope['records_per_module'])
    require(sorted(direct['modules'])==sorted(lake['object_sha256'])==modules,'Different modules')
    rows={}
    with tempfile.TemporaryDirectory(prefix='compare-modules-') as work:
        tmp=Path(work).resolve()
        control(compiler,env,tmp)
        print('Rejected a different proof of the same type',flush=True)
        for i in range(0,len(modules),48):
            group=modules[i:i+48]
            with tempfile.TemporaryDirectory(dir=tmp) as scratch:
                out=Path(scratch)
                meta={}
                for m in group:
                    file=m+'.olean'
                    a,b=left/file,right/file
                    require(sha(a)==direct['modules'][m]['object_sha256'] and
                            sha(b)==lake['object_sha256'][m], 'Wrong objects for '+m)
                    meta[m]=b.stat().st_size-a.stat().st_size
                test=compare(compiler,env,left,right,out,group)
                require(test.returncode==0,test.stdout[-1100:])
                comparisons=[json.loads(t) for t in test.stdout.splitlines()]
                require([x['file'] for x in comparisons]==group,'Missing result')
                for row in comparisons:
                    m=row['file']
                    size=scope['records_per_module'][m]
                    require(row=={'file':m,'constants':size,'aux':True,
                        'leftOnly':[],'rightOnly':[]},'Changes in '+m)
                    file=m+'.olean'
                    d=sha(out/(m+'.direct'))
                    l=sha(out/(m+'.named'))
                    require(d==sha(left/file)==direct['modules'][m]['object_sha256'] and
                            l==sha(right/file)==lake['object_sha256'][m], 'Round trip '+m)
                    rows[m]={'records':size,'size_delta':meta[m],
                             'lake_to_direct_sha256':d,'direct_to_lake_sha256':l}
            print('Matched',len(rows),'modules',flush=True)
    evidence={'archive_sha256':scope['archive_sha256'],'toolchain':version,
              'changed_proof_rejected':True,'scope_sha256':SCOPE,'records':rows,
              'extension':'_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt',
              'probe_sha256':sha(SOURCE),'script_sha256':sha(Path(__file__)),
              'left_sha256':sha(args.direct),'right_sha256':sha(args.lake)}
    with args.output.open('x') as f:
        f.write(json.dumps(evidence,indent=2,sort_keys=True)+'\n')
    print('PASS',len(rows),'modules and',sum(r['records'] for r in rows.values()),'declarations')


if __name__=='__main__':
    main()
