"""Use the focused verifier with the broader converted-hit parent and padding."""
import hashlib
import os
import json
from pathlib import Path
import runpy
import sys
import tarfile

work=Path(__file__).resolve().parent
repo=work.parent.parent
base=repo/'docs/direct-r-handoff/verification/step2-parallel-continuation'
parent=base/'converted-hit'
prior=parent/'padding'
out=base/'chosen-witness-costs'
core=runpy.run_path(str(base/'compact-typing/audit.py'))
sha=lambda b:hashlib.sha256(b).hexdigest()
digest=core['digest']
read=lambda path:json.loads(path.read_bytes())
write=core['write']
known_padding='900d1e7c1f9ddc1b4210a47c6aec781480a826331a5fc06a9d7c580fa6309a0e'
supplement='--supplement' in sys.argv
nested='--nested' in sys.argv
retained='--retained' in sys.argv
spine='--spine' in sys.argv
terminal='--terminal' in sys.argv
application='--application' in sys.argv
conversion='--conversion' in sys.argv
if conversion:
    sys.argv.remove('--conversion')
    parent=out/'retained-binder'/'terminal'
    prior=out/'retained-binder'/'interior-application'
    out=out/'retained-binder'/'interior-conversion'
    known_padding='1764730bde28044d5920d2e7cf4544a3d9075193944dbcd11c1539a7d6e591e6'
elif application:
    sys.argv.remove('--application')
    parent=out/'retained-binder'/'spine'
    prior=out/'retained-binder'/'terminal'
    out=out/'retained-binder'/'interior-application'
    known_padding='cd5d5cc9c95f3ed79b4a6a4194c024825ec1c161cbea5328f1ce7ba2883d4141'
elif terminal:
    sys.argv.remove('--terminal')
    parent=out/'retained-binder'
    prior=parent/'spine'
    out=parent/'terminal'
    known_padding='9aeedbf6b4c4c4b50f9ba8cca5eb84aa3092d01506d525a86d20c0e0937db2ea'
elif spine:
    sys.argv.remove('--spine')
    parent=out/'nested'
    prior=out/'retained-binder'
    out=prior/'spine'
    known_padding='a4c67e2d4e62917c5323b984e73b60ec77222d5dbec1d6d56843f6cbdb073bbf'
elif retained:
    sys.argv.remove('--retained')
    parent=out/'converted'
    prior=out/'nested'
    out=out/'retained-binder'
    known_padding='a0af228311c8cdf1a3eeb1cc21a4735c878c335a1873f3b578693385518f56cb'
elif nested:
    sys.argv.remove('--nested')
    parent=out
    prior=out/'converted'
    out=out/'nested'
    known_padding='9f217f8e31f3defd2382419a47f9f5ae9784f190cb220905bacc2e7049769b5c'
elif supplement:
    sys.argv.remove('--supplement')
    parent=prior
    prior=out
    out=out/'converted'
    known_padding='ad47e4d8d26a1f5c7fe5dd79077da2710946745c34244b8ae49dfcda678acb9f'
assert digest(prior/'receipt.json')==known_padding
assert digest(parent/'receipt.json')==read(prior/'receipt.json')['previous_receipt_sha256']

def verified_objects(path,context):
    receipt=read(path/'receipt.json')
    assert receipt['pristine']==core['PRISTINE'] and receipt['context_matches'] and receipt['uncovered']==0
    assert receipt['context_sha256']==sha(context)
    arc=path/'macos-evidence.tar.gz'
    assert digest(arc)==receipt['evidence_archive_sha256']
    with tarfile.open(arc) as t:
        assert t.extractfile('pristine-context.txt').read()==context
        files={}
        for name,key in [('coverage','coverage_sha256'),('frozen','freeze_sha256'),('targets','target_sha256')]:
            data=t.extractfile(f'{name}.json').read()
            assert sha(data)==receipt[key]
            files[name]=json.loads(data)
    cover=files['coverage']
    assert len(cover)==receipt['loaded']==len(files['frozen'])
    assert all(r['sha256']==files['frozen'][n]['object'] for n,r in cover.items())
    assert all(cover[n]['proof']=='direct' for n in files['targets']['modules'])
    return {r['sha256']:'verified converted-hit receipt '+digest(path/'receipt.json') for r in cover.values()}

if __name__=='__main__':
    phase=sys.argv[1]
    if phase=='freeze':
        sources=[repo/s for s in (work/'scope.txt').read_text().splitlines() if s]
        assert len(set(sources))==len(sources)
        write(work/'source-freeze.json',{str(s.relative_to(repo)):digest(s) for s in sources})
        write(work/'registrations.json',{str(d.relative_to(repo)):digest(d) for d in {s.parent/'dune' for s in sources}})
    elif phase=='candidate':
        baseline=core['accepted_parents']
        def parents(repo,ctx):
            result=baseline(repo,ctx)
            result.update(verified_objects(parent,ctx))
            return result
        core['candidate'].__globals__['accepted_parents']=parents
        core['candidate'](repo,work,repo/'_build/nov30-source-pass-scope/build/default',[],work/'scope.txt',prior,sys.argv[2:])
    elif phase=='probe':
        maps={p:p.name for p in (work/'frozen').iterdir() if p.is_dir()}
        name=sys.argv[2]
        src=work/(name+'.v')
        i=1+len(list(work.glob(name+'-*.json')))
        phase=f'{name}-{i}'
        try:
            log=core['run'](work,phase,core['tool']('rocq','repl','-q','-batch',*core['flags'](maps),'-l',src),work)
        except RuntimeError:
            print((work/(phase+'.log')).read_text()[-2000:]);raise
        reports=src.read_text().count('Print Assumptions ')
        assert log.read_text().splitlines().count('Closed under the global context')==reports
        write(work/(name+'-receipt.json'),dict(phase=phase,types=src.read_text().count('Check ('),deductions=reports,source_sha256=digest(src),log_sha256=digest(log)))
    elif phase=='seal':
        core['seal'](work,out)
        rec=read(out/'receipt.json')
        assert rec['previous_receipt_sha256']==known_padding
        assert rec['coverage_sha256']==digest(work/'coverage.json')
        focus=read(work/'source-freeze.json');regs=read(work/'registrations.json')
        frozen=read(work/'frozen.json')
        targets=read(work/'targets.json')
        assert {frozen[n]['path'] for n in targets['modules']}==set(focus)
        with tarfile.open(out/'sources.tar.gz') as t:
            for member in t:
                data=t.extractfile(member).read()
                p=Path(member.name)
                if member.name in regs:
                    assert sha(data)==regs[member.name]==digest(repo/p)
                else:
                    n=next(n for n,v in frozen.items() if v.get('path')==member.name)
                    assert sha(data)==frozen[n]['source']
                if member.name in focus:
                    assert sha(data)==focus[member.name]==digest(repo/p)
            assert set(focus)|set(regs)<=set(t.getnames())
        with tarfile.open(out/'macos-evidence.tar.gz') as t:
            for member in t:
                assert sha(t.extractfile(member).read())==digest(work/member.name)
        assert digest(out/'sources.tar.gz')==rec['source_archive_sha256']
        assert digest(out/'macos-evidence.tar.gz')==rec['evidence_archive_sha256']
        probes={p.name:read(p) for p in work.glob('*-receipt.json') if 'phase' in read(p)}
        rec.update(prior_directory=os.path.relpath(prior,out),
                   additional_parent_directory=os.path.relpath(parent,out),
                   additional_parent_sha256=digest(parent/'receipt.json'),independent_pristine=not (supplement or nested or spine or terminal),
                   registrations=len(regs),registration_manifest_sha256=digest(work/'registrations.json'),interface_probes=probes)
        write(out/'receipt.json',rec)
        print(digest(out/'receipt.json'),rec['loaded'],rec['direct'],rec['prior_only'],rec['reports'],flush=True)
