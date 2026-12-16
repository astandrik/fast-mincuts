"""Offline integrity checks. This program does not invoke Lean or a compiler."""
import argparse,hashlib,json,zipfile,re,shutil,sys,subprocess,tempfile
from pathlib import Path
def need(ok,s):
    if not ok:raise ValueError(s)
def sha(d):return hashlib.sha256(d).hexdigest()
def digest(p):return sha(p.read_bytes())
root=Path(__file__).resolve().parent
ev=root/'evidence'
def read(p):return json.loads(p.read_bytes())
scope=read(root/'audit/scope.json')
def verify_all():
    got={}
    for line in (root/'SHA256SUMS').read_text().splitlines():
        d,k=line.split('  ',1)
        f=root/k
        need(f.resolve().is_relative_to(root) and f.is_file() and not f.is_symlink() and
             k not in got and digest(f)==d,k)
        got[k]=d
    for d in ['audit','code','evidence','lean']:
        for f in (root/d).iterdir():
            need(f.is_file() and f.relative_to(root).as_posix() in got,f)
    for f in ['README.md','VERIFICATION.md','PRIOR-ART.md','STATEMENTS.md',
              'source-lean.zip','check.py','run_tests.py']:
        need(f in got,'unbound: '+f)
    z=root/'source-lean.zip'
    need(digest(z)==scope['archive_sha256'],'source identity')
    with zipfile.ZipFile(z) as arc:
        names=arc.namelist()
        need(len(names)==len(set(names))==50 and arc.testzip() is None,'bad archive')
        pref='source-lean/'
        for member in arc.infolist():
            need(re.fullmatch(r'source-lean/[a-zA-Z0-9._-]+',member.filename) and
                 member.external_attr>>28==8,'archive path')
            label='lean/'+member.filename[len(pref):]
            need(label in got and sha(arc.read(member))==got[label],'Lean tree mismatch '+label)
        need({k for k in got if k.startswith('lean/')}==
             {'lean/'+n[len(pref):] for n in names},'unarchived Lean file')
        need({f.name for f in (root/'lean').glob('*.lean')}==
             {Path(n).name for n in names if n.endswith('.lean')},'extra Lean module')
        index=arc.read(pref+'audit-index.json')
        need(sha(index)==scope['object_inventory_sha256'],'index')
        idx=json.loads(index)
        mods=idx['modules']
        need(len(mods)==43 and set(mods)==set(scope['records_per_module']),'modules')
        need(len(idx['targets'])==523 and set(idx['targets'])==set(idx['axioms']),'targets')
        for n in mods:
            body=arc.read(pref+n+'.lean')
            need(sha(body)==idx['sources'][n],n)
        for name,t in idx['targets'].items():
            row=arc.read(pref+t['file']).decode().splitlines()[t['line']-1]
            need(row.removeprefix('noncomputable ').startswith(t['kind']+' ') and
                 name.endswith('.'+row.removeprefix('noncomputable ').split()[1]),name)
    direct=read(ev/'direct.json');lake=read(ev/'lake.json');comp=read(ev/'comparison.json')
    need(direct['local_objects_at_start']==lake['initial_project_objects']==0 and
         direct['dependencies']==lake['pins']==scope['dependencies'],'clean inputs')
    need(lake['archive_sha256']==digest(z) and direct['index_sha256']==sha(index),'binding')
    need(direct['fresh_replay']=='replaying MincutAudit with --fresh' and
         direct['replayed_by_leanchecker']==sorted(mods),'kernel')
    need(direct['axioms']==idx['axioms'] and lake['axioms_checked']==523,'axioms')
    need(comp['scope_sha256']==digest(root/'audit/scope.json') and
         comp['left_sha256']==digest(ev/'direct.json') and comp['right_sha256']==digest(ev/'lake.json')
         and comp['changed_proof_rejected'] and set(comp['records'])==set(mods),'comparison provenance')
    for n in mods:
        d=direct['modules'][n];r=comp['records'][n]
        need(d['source_sha256']==idx['sources'][n] and d['object_sha256']==r['lake_to_direct_sha256']
             and lake['object_sha256'][n]==r['direct_to_lake_sha256'] and
             r['records']==scope['records_per_module'][n],n)
    need(digest(ev/'types.txt')==scope['types_sha256'] and
         digest(ev/'inventory.jsonl')==scope['inventory_sha256'],'inventory')
    rows=[json.loads(t) for t in (ev/'inventory.jsonl').read_text().splitlines()]
    traces={r['target']:r['trace']['axioms'] for r in rows if 'target' in r}
    allowed={'Classical.choice','Quot.sound','propext'}
    need(traces==direct['axioms'],'wrong traced axioms')
    need([r['module'] for r in rows if 'module' in r]==mods,'coverage')
    recorded=[row for r in rows if 'module' in r for row in r['declarations']]
    need(len(recorded)==len(set(r[0] for r in recorded))==822,'declarations')
    need(all(not r[3] and set(r[4])<=allowed for r in recorded),'unexpected dependencies')
    reader=read(ev/'consumer.json')
    need(reader['rejected']==len(reader['diagnostics'])==len(set(reader['diagnostics']))==51,'reader')
    need(len(read(root/'audit/mutations.json'))==51,'mutations')
    body=(root/'audit/Reader.lean.in').read_text()
    need(len(re.findall('^example : ',body,re.M))==15,'consumer types')
    need(comp['probe_sha256']==digest(root/'audit/object-compare.lean.in') and
        comp['script_sha256']==digest(root/'audit/compare.py'),'comparator drift')
    need(direct['parser_rejections']==9,'axiom parser')
    need(len(idx['targets'])==523 and sum(t['kind']=='theorem' for t in idx['targets'].values())==353,
         'theorem inventory')
    need(len([p for p in rows if 'raw' in p])==1 and
         all(set(p['raw']['axioms'])==allowed for p in rows if 'raw' in p),'whole closure')
    for f in ['routing.json','routing-quick.json']:
        d=read(ev/f)
        need(d['drops']>0 and d['common_entries']>0 and d['profiles']==50977,'routing')
    need(read(ev/'routing.json')['routes']==332205,'route counts')
    cases=read(ev/'obstruction.json')
    need([(r['vertices'],r['reduced_forest_number'],r['closed_forest_number'])
          for r in cases]==[(133,3,3),(204,4,3)],'width test')
    ts=read(ev/'targets.json')
    need(ts['views']==32768 and ts['strict']==101008 and ts['hops']==149296,'prefix targets')
    for name in ['dag','finite','flow','packed','flow-seven','finite-seven','reconstruction','reconstruction-ubsan','flow-ubsan','dag-ubsan','finite-ubsan']:
        need((ev/(name+'.txt')).read_text().endswith('PASS\n'),name)
    for name,keys in [('flow-seven',['graphs=2097152','updates=102760448','points=719323136','flows=12118080']),
                      ('reconstruction',['rejected=3','sourceFacing=35 missingComplement=28 recoveredByBasis=28','graphs=83934','canonical=93102','coneChecks=2336398',
                                         'constraints=152651610','rankTests=503503']),
                      ('finite-seven',['graphs=1866256','updates=59456208']),
                      ('dag',['accepted=1527015','pairs=74823735'])]:
        text=(ev/(name+'.txt')).read_text()
        need(all(k in text for k in keys),name)
    print('PASS',len(got),'files, 43 modules, 822 declarations, 523 named checks, 51 reader controls')


def self_test():
    # Exercise the actual verifier on a temporary copy. In two cases the file
    # hashes are updated too, so the logical checks must detect the changes.
    def mutate(name,transform,reason,rehash=True):
        f=work/name
        original=f.read_bytes()
        f.write_bytes(transform(original))
        prior=sums.read_text()
        if rehash:
            sums.write_text(prior.replace(sha(original)+'  '+name+'\n',digest(f)+'  '+name+'\n'))
        r=subprocess.run([sys.executable,'-IB',work/'check.py'],cwd=work,text=True,capture_output=True)
        need(r.returncode!=0 and r.stderr.strip().splitlines()[-1]=='ValueError: '+reason,
             'Wrong rejection for '+name+' '+r.stderr[-270:])
        f.write_bytes(original)
        sums.write_text(prior)
    with tempfile.TemporaryDirectory(prefix='mincut-controls-') as td:
        work=Path(td)
        sums=work/'SHA256SUMS'
        shutil.copyfile(root/sums.name,sums)
        for line in sums.read_text().splitlines():
            name=line.split('  ',1)[1]
            (work/name).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(root/name,work/name)
        mutate('code/flow.hpp',lambda b:b+b'\n','code/flow.hpp',False)
        mutate('lean/OneFlow.lean',lambda b:b+b'\n','Lean tree mismatch lean/OneFlow.lean')
        def duplicate(raw):
            d=json.loads(raw)
            d['diagnostics'][1]=d['diagnostics'][0]
            return json.dumps(d,indent=2).encode()
        mutate('evidence/consumer.json',duplicate,'reader')
        subprocess.run([sys.executable,'-IB',work/'check.py'],check=True,cwd=work,
                       stdout=subprocess.DEVNULL)
        print('PASS rejected code drift, mismatched Lean tree and repeated rejection fingerprint')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test-mutations',action='store_true')
    args=parser.parse_args()
    verify_all()
    if args.test_mutations:self_test()
