#!/usr/bin/env python3
"""Fresh source replay of singleton W2 and its literal probe, with a pristine kernel comparison.

Usage: python3 replay.py /path/to/new/output [--switch /path/to/pinned/opam/switch]
Requires this Git checkout (including the pristine revision) and the project Rocq switch.
All compiler objects, logs and evidence are written under the output directory.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
PRISTINE = "723cf2ec61c737ae82ba33d2e7db44f650122b0e"
UNITS = {
    "PTSrk": "AbstractRewriting Syntax Congruence Reduction Confluence DefEq Context Typing Inversions Preservation SN Ranks".split(),
    "Interpretation_of_R": "DirectRKernel DirectRCommonCodes DirectRStructural DirectREval DirectRCheck".split(),
    "HRealization": ["HInterpretWFDomain"],
    "ClassifierTest": ["Observation", "Admission"],
    "HullTest": ["Singleton", "Table", "Reconstruction", "Endpoint", "Probe"],
}
REPORTS = {
    "Singleton": ["reverse_typed", "target_admitted"],
    "Table": ["observe_typed"],
    "Reconstruction": ["choose_typed"],
    "Endpoint": ["forward_typed", "guarded_w2", "proper_child_typed", "child_distinct"],
    "Probe": ["witness_at_W2"],
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def kernel_inventory(log, mounts, expected):
    body = log.read_bytes()
    require(body.count(b'Modules were successfully checked') == 1 and body.count(b'CONTEXT SUMMARY') == 1,
            f'Incomplete kernel output in {log}')
    checked = set(re.findall(r'^Checking library: (\S+)\s*$', body.decode(), re.M))
    inventory = {}
    for filename in re.findall(rb'^\[intern (.+?\.vo) \.\.\.', body, re.M):
        path = Path(os.fsdecode(filename))
        for directory, prefix in mounts.items():
            if path.is_relative_to(directory):
                name = '.'.join((*prefix, *path.relative_to(directory).with_suffix('').parts))
                require(name not in inventory, f'Duplicate loaded library {name}')
                inventory[name] = sha(path)
                break
        else:
            raise SystemExit(f'Unexpected library path {path}')
    require(set(inventory) == checked and expected <= checked, f'Incomplete recursive coverage in {log}')
    return inventory, body[body.index(b'CONTEXT SUMMARY'):]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='fresh output directory, created by this command')
    parser.add_argument('--switch', type=Path, default=os.environ.get('PTSRK_SWITCH_PREFIX',
                        Path.home()/'.local/share/pts-rk-ci/opam/pts-rk-ci'))
    args = parser.parse_args()
    output = args.output.resolve()
    switch = args.switch.resolve()
    rocq = switch / 'bin/rocq'
    output.mkdir(parents=True, exist_ok=False)
    (output/'logs').mkdir()
    print(output, flush=True)
    env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch/'lib'))
    for name in ('COQPATH', 'ROCQPATH'):
        env.pop(name, None)
    stages = []

    def run(stage, command, cwd=output):
        argv = list(map(str, command))
        log = output/'logs'/f'{stage}.log'
        start = datetime.now(timezone.utc).isoformat()
        with log.open('wb') as stream:
            process = subprocess.run(argv, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
        stages.append(dict(stage=stage, argv=argv, cwd=str(cwd), start=start,
                           end=datetime.now(timezone.utc).isoformat(), exit=process.returncode,
                           log=str(log.relative_to(output)), log_sha256=sha(log)))
        write(output/'stages.json', stages)
        require(process.returncode == 0, f'{stage} exited {process.returncode}. See {log}')
        return log

    versions = run('versions', [rocq, '--print-version']).read_text().strip()
    require(versions == '9.2 4.14.2', f'Unexpected Rocq/OCaml version {versions}')
    packages = ['rocq-core.9.2.0', 'rocq-stdlib.9.1.0', 'rocq-equations.1.3.2+9.2', 'ocaml-base-compiler.4.14.2']
    package_hashes = {pkg: sha(switch/'.opam-switch/packages'/pkg/'opam') for pkg in packages}
    shutil.copyfile(__file__, output/'replay.py')

    archive = output/'pristine-sources.tar'
    paths = [f'theories/{unit}.v' for unit in UNITS['PTSrk']]
    run('pristine-archive', ['git', 'archive', '--format=tar', '-o', archive, PRISTINE, *paths], REPO)
    pristine_src = output/'pristine/PTSrk'
    pristine_src.mkdir(parents=True)
    with tarfile.open(archive) as tar:
        for path in paths:
            (pristine_src/Path(path).name).write_bytes(tar.extractfile(path).read())

    source_dirs = {'PTSrk': REPO/'theories', 'Interpretation_of_R': REPO/'theories/Interpretation_of_R',
                   **{name: HERE.parent/name for name in ('HRealization', 'ClassifierTest', 'HullTest')}}
    sources = {}
    checks = {}
    reports = {}
    for build, libraries, root in [('pristine', ['PTSrk'], 'PTSrk.Ranks'),
                                    ('candidate', list(UNITS), 'HullTest.Probe')]:
        directories = {name: output/build/name for name in libraries}
        # Upstream PTSrk uses unqualified imports of sibling modules.
        flags = [arg for name, folder in directories.items()
                 for arg in ('-R' if name == 'PTSrk' else '-Q', folder, name)]
        sources[build] = {}
        for name, folder in directories.items():
            folder.mkdir(parents=True, exist_ok=True)
            for unit in UNITS[name]:
                key = f'{name}.{unit}'
                source = folder/f'{unit}.v'
                if build == 'candidate':
                    shutil.copyfile(source_dirs[name]/source.name, source)
                stage = f'{build}-{key}'
                log = run(stage, [rocq, 'compile', '-q', *flags, source])
                sources[build][key] = dict(source=str(source.relative_to(output)), source_sha256=sha(source),
                                           object_sha256=sha(source.with_suffix('.vo')), stage=stage)
                if name == 'HullTest':
                    named = re.findall(r'^Print Assumptions (\w+)\.$', source.read_text(), re.M)
                    closed = log.read_text().splitlines().count('Closed under the global context')
                    require(named == REPORTS[unit] and len(named) == closed, f'Assumption report mismatch for {key}')
                    reports[key] = [f'{key}.{decl}' for decl in named]
        stage = f'{build}-kernel'
        log = run(stage, [rocq, 'check', '-o', '-bytecode-compiler', 'yes', *flags, root])
        mounts = {folder: [name] for name, folder in directories.items()}
        mounts[switch/'lib/coq/theories'] = ['Corelib']
        mounts[switch/'lib/coq/user-contrib'] = []
        inventory, context = kernel_inventory(log, mounts, set(sources[build]))
        for name, record in sources[build].items():
            require(inventory[name] == record['object_sha256'], f'Object changed before kernel checking {name}')
        (output/build/'context.txt').write_bytes(context)
        write(output/build/'objects.json', inventory)
        checks[build] = dict(root=root, recursive_libraries=len(inventory), stage=stage,
                             log=str(log.relative_to(output)), log_sha256=sha(log),
                             inventory=build+'/objects.json', inventory_sha256=sha(output/build/'objects.json'),
                             context=build+'/context.txt', context_sha256=sha(output/build/'context.txt'))

    require((output/'pristine/context.txt').read_bytes() == (output/'candidate/context.txt').read_bytes(),
            'Candidate kernel context differs from pristine. Inspect both context.txt files.')
    write(output/'sources.json', sources)
    receipt = dict(theorem='HullTest.Endpoint.guarded_w2', witness='HullTest.Endpoint.witness',
                   probe='HullTest.Probe.witness_at_W2', probe_source='candidate/HullTest/Probe.v',
                   pristine_revision=PRISTINE, pristine_context_matches=True, checks=checks,
                   reports=reports, closed_reports=sum(map(len, reports.values())),
                   rocq_ocaml=versions, opam_package_metadata=package_hashes,
                   replay_sha256=sha(output/'replay.py'), sources='sources.json', sources_sha256=sha(output/'sources.json'),
                   stages='stages.json', stages_sha256=sha(output/'stages.json'))
    write(output/'receipt.json', receipt)
    print(f"{receipt['closed_reports']} closed reports; candidate {checks['candidate']['recursive_libraries']}, "
          f"pristine {checks['pristine']['recursive_libraries']}; identical kernel context", flush=True)


if __name__ == '__main__':
    main()
