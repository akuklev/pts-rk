"""Run a local focused outer-pass audit from a private _build child directory."""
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
ancestry=base/'chosen-witness-costs'/'retained-binder'
prior=ancestry/'interior-conversion'
parent=ancestry/'interior-application'
fixture_parent=base/'converted-hit/padding'
fixture_hash='900d1e7c1f9ddc1b4210a47c6aec781480a826331a5fc06a9d7c580fa6309a0e'
out=base/'outer-positive-pass'
core=runpy.run_path(str(base/'compact-typing/audit.py'))
sha=lambda b:hashlib.sha256(b).hexdigest()
digest=core['digest']
read=lambda path:json.loads(path.read_bytes())
write=core['write']
prior_hash='1a56ef60fb46a64fb230aaf282813702a07696f4eee9c9bb406e2bbf46520a47'
assert digest(prior/'receipt.json')==prior_hash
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
        for path,sha256 in read(work/'registrations.json').items():
            assert digest(repo/path)==sha256, f'Registration changed: {path}'
        baseline=core['accepted_parents']
        def parents(repo,ctx):
            result=baseline(repo,ctx)
            result.update(verified_objects(parent,ctx))
            assert digest(fixture_parent/'receipt.json')==fixture_hash
            result.update(verified_objects(fixture_parent,ctx))
            # The signed example is an independent probe and needs this library in the kernel closure.
            anchor=work/'frozen/ManuscriptHigherApplication/DomainCodes.vo'
            result.pop(digest(anchor),None)
            return result
        initial_probe=core['probe_source']
        def with_fixture(work,focus,reports):
            initial_probe(work,focus,reports)
            p=work/'Closure.v'
            p.write_text(p.read_text()+'Require ManuscriptHigherApplication.DomainCodes.\n')
        core['candidate'].__globals__['probe_source']=with_fixture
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
        assert rec['previous_receipt_sha256']==prior_hash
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
                   fixture_support='ManuscriptHigherApplication.DomainCodes',fixture_parent_sha256=fixture_hash,
                   additional_parent_sha256=digest(parent/'receipt.json'),independent_pristine=True,
                   registrations=len(regs),registration_manifest_sha256=digest(work/'registrations.json'),interface_probes=probes)
        write(out/'receipt.json',rec)
        print(digest(out/'receipt.json'),rec['loaded'],rec['direct'],rec['prior_only'],rec['reports'],flush=True)
