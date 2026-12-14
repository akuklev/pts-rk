"""Run a local focused funded-source formation audit from a private _build child directory."""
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
prior=base/'outer-positive-pass'
out=base/'funded-source-formation'
core=runpy.run_path(str(base/'compact-typing/audit.py'))
sha=lambda b:hashlib.sha256(b).hexdigest()
digest=core['digest']
read=lambda path:json.loads(path.read_bytes())
write=core['write']
prior_hash='d41bc682a24842258e65eff62b6fcb62be9c6c8f17a3464ab559dbcacc97ce3c'
assert digest(prior/'receipt.json')==prior_hash

def verify_prior():
    rec=read(prior/'receipt.json')
    ctx=(work/'pristine-context.txt').read_bytes()
    assert rec['context_matches'] and rec['pristine']==core['PRISTINE'] and rec['context_sha256']==sha(ctx)
    assert rec['uncovered']==0
    evidence=prior/'macos-evidence.tar.gz'
    sources=prior/'sources.tar.gz'
    assert digest(evidence)==rec['evidence_archive_sha256']
    assert digest(sources)==rec['source_archive_sha256']
    with tarfile.open(evidence) as arc:
        assert arc.extractfile('pristine-context.txt').read()==ctx
        covered=arc.extractfile('coverage.json').read()
        frozen=arc.extractfile('frozen.json').read()
        assert sha(covered)==rec['coverage_sha256'] and sha(frozen)==rec['freeze_sha256']
        covered=json.loads(covered);frozen=json.loads(frozen)
        assert set(covered)==set(frozen) and len(covered)==rec['loaded']
        assert all(row['sha256']==frozen[n]['object'] for n,row in covered.items())
        assert all(covered[n]['proof']=='direct' for n in rec['focus_roots'])
        for member in arc:
            assert len(arc.extractfile(member).read())==member.size
        registrations=json.load(arc.extractfile('registrations.json'))
    by_path={row['path']:row['source'] for row in frozen.values() if 'path' in row}
    by_path.update(registrations)
    with tarfile.open(sources) as arc:
        for member in arc:
            assert sha(arc.extractfile(member).read())==by_path[member.name]
    result=dict(receipt=prior_hash,sources=digest(sources),evidence=digest(evidence),
        covered=len(covered),fresh_pristine=read(work/'pristine.json')['libraries'],context_sha256=sha(ctx))
    write(work/'parent-readback.json',result)
    print(result,flush=True)

if __name__=='__main__':
    phase=sys.argv[1]
    if phase=='baseline':
        verify_prior()
    elif phase=='freeze':
        sources=[repo/s for s in (work/'scope.txt').read_text().splitlines() if s]
        assert len(set(sources))==len(sources)
        write(work/'source-freeze.json',{str(s.relative_to(repo)):digest(s) for s in sources})
        write(work/'registrations.json',{str(d.relative_to(repo)):digest(d) for d in {s.parent/'dune' for s in sources}})
    elif phase=='candidate':
        for path,sha256 in read(work/'registrations.json').items():
            assert digest(repo/path)==sha256, f'Registration changed: {path}'
        # The independent concrete specimen uses the earlier native-term quotation helpers.
        fixture='ManuscriptHigherApplication.RawServices'
        make_probes=core['probe_source']
        def include_fixture(work,focus,reports):
            make_probes(work,focus,reports)
            closure=work/'Closure.v'
            closure.write_text(closure.read_text()+f'Require {fixture}.\n')
        def include_fixture_in_kernel(path,data):
            if path.name=='direct.json' and fixture not in data:
                data.append(fixture)
                data.sort()
            write(path,data)
        core['candidate'].__globals__.update(probe_source=include_fixture,write=include_fixture_in_kernel)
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
        tar=core['sealed_tar']
        def include_scripts(path, files):
            if path.name=='macos-evidence.tar.gz':
                files=list(files)+[(s.name,s) for s in sorted(work.glob('*.py'))]
            tar(path,files)
        core['seal'].__globals__['sealed_tar']=include_scripts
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
                   independent_pristine=True,fixture_support="ManuscriptHigherApplication.RawServices",
                   registrations=len(regs),registration_manifest_sha256=digest(work/'registrations.json'),interface_probes=probes)
        write(out/'receipt.json',rec)
        print(digest(out/'receipt.json'),rec['loaded'],rec['direct'],rec['prior_only'],rec['reports'],flush=True)
