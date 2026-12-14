# Source equality at a certified branch height

The macOS source-only build compiled all 2,323 project modules with the Dune cache disabled. Rocq 9.2 recursively checked 2,524 libraries, covered every project module and printed thirteen closed assumption reports. The separate 150-library pristine build at `723cf2ec` produced the same kernel context. [Result and tool versions](macos.json) · [Logs, commands and context](macos-evidence.tar.gz)

The roots are `ManuscriptHeightEquality.Endpoint`, `Setup`, `ManuscriptFormationHeight.Original` and `ManuscriptHeightSchedule.ChildSlot`. They check all sixteen original rule cases, the signed β interpreter, exact physical child heights and their tower funding. The later direct entry from the original cut and the canonical Bottom classifier have separate build records. [Frozen sources and verifier](sources.tar.gz)

To replay, extract the source archive into an empty working directory and run `opam exec -- python3 -u linux.py` there with the pinned environment active. The same runner works on macOS and Linux. This run used `DIRECT_R_JOBS=2`. The SHA-256 digests are `46aac834562be04e877d3a34a6832cb244d2bfc3206b48ff8a6f42e0e7166191` for the sources and `64b41a0a83d59317f767a2f865af3ea3ffb7d9fc907bff72025d48d1f5091585` for the evidence.
