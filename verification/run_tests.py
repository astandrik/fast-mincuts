#!/usr/bin/env python3
"""Rebuild C++ checks outside the bundle. By default run the short suite."""
from pathlib import Path
import argparse,json,os,subprocess,sys,tempfile
ROOT=Path(__file__).resolve().parent
CODE=ROOT/'code'
EVIDENCE=ROOT/'evidence'
def need(ok,s):
    if not ok: raise ValueError(s)
def launch(args,stdin=None):
    x=subprocess.run(args,cwd=CODE,input=stdin,text=True,capture_output=True)
    if x.returncode or x.stderr: raise ValueError((args,x.returncode,x.stdout[-500:],x.stderr[:1000]))
    return x.stdout

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all',action='store_true',help='include all seven-vertex runs and interval stress')
    parser.add_argument('--ubsan',action='store_true',help='enable undefined-behaviour sanitizer')
    parser.add_argument('--cxx',default=os.environ.get('CXX','c++'))
    args=parser.parse_args()
    flags=['-std=c++17','-O3','-Wall','-Wextra','-Wpedantic']
    if args.ubsan:flags+=['-fsanitize=undefined','-fno-sanitize-recover=all']
    for k in ['five','referee_cases','four_vertices','obstruction','targets']:
        raw=launch([sys.executable,'-IB',k+'.py'])
        need(json.loads(raw)==json.loads((EVIDENCE/(k+'.json')).read_text()),k)
        print('PASS',k,flush=True)
    route=[sys.executable,'-IB',CODE/'routing.py']
    if not args.all:route.append('--quick')
    expected = 'routing.json' if args.all else 'routing-quick.json'
    need(json.loads(launch(route))==json.loads((EVIDENCE/expected).read_text()),'routing')
    print('PASS routing',flush=True)
    def compare(result,tag):
        expected=(EVIDENCE/(tag+'.txt')).read_text().splitlines()
        rows=result.splitlines()
        need(rows[-1]=='PASS',tag)
        # std::shuffle can differ between C++ standard libraries.
        def stable(seq):
            return [x for x in seq if not x.startswith('sampled ') and x!='PASS']
        need(stable(rows)==stable(expected),tag)
        need(sum(t.startswith('sampled ') for t in rows)==sum(t.startswith('sampled ') for t in expected),tag)
        print('PASS',tag,'(identical)' if rows==expected else '(sample ordering differs)',flush=True)
    with tempfile.TemporaryDirectory(prefix='mincut-tests-') as t:
        def build(target):
            exe=Path(t)/target
            subprocess.run([args.cxx,*flags,CODE/(target+'.cpp'),'-o',exe],cwd=t,check=True)
            return exe
        result=launch([build('mincuts')],(CODE/'example.in').read_text())
        need(result==(CODE/'example.out').read_text(),'CLI output')
        print('PASS input example',flush=True)
        for f,tag in [('check','dag'),('verify_cuts','finite'),('verify_flow','flow'),('verify_reconstruction','reconstruction')]:
            exe=build(f)
            if args.all:
                compare(launch([exe]),tag)
                if f in ('verify_cuts','verify_flow'): compare(launch([exe,'--seven']),tag+'-seven')
            else:compare(launch([exe,'--quick']),tag+'-ubsan')
        if args.all:compare(launch([build('range_test')]),'packed')
    print('PASS all requested executable checks')
if __name__=='__main__':main()
