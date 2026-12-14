# PTS-rk research archive

This branch preserves the research checkout of 14 December 2026. Historical papers, comparison implementations, proof experiments and their verification records retain their original paths.

| Development | Entry point |
| --- | --- |
| Internal-consistency research, direct witnesses and Hw transfer | [Research index](theories/self_consistency/README.md) |
| Step 2 and its verification history | [Handoff](docs/direct-r-handoff/STATE.md) |
| Equivalence of the 49-shape and full pointfree catalogues | [Rocq theorem](theories/CombinatoryLogic-rk/CatalogueProductCompression.v) |
| MM0 frame projections | [Source](theories/CombinatoryLogic-rk/mm0/FrameProjections.mm1) |
| Historical explicit-certificate Nat experiment | [Measurements and reproduction](explicit/experiments/nat-widths/README.md) |
| Reference and material Zermelo models | [Archive and offline Git bundle](archives/zermelo-model/README.md) |
| Original 66-scheme pointfree checker | [Source and paper](pointfree-typechecker/archive/66-scheme/README.md) |
| Base-255 normalizing checker | [WebAssembly source](normsubst-typechecker/archive/base255/typechecker.wat) |
| Earlier H/R internal-consistency paper | [Paper and source](internal-consistency/archive/h-r/README.md) |

The standalone H/R build, its copy of Pakhomov’s sources, and the complete dependency closure can be reproduced together at [00bdbb707](https://github.com/akuklev/pts-rk/tree/00bdbb707703cfbee38e2aea529a7eae8d9c9ff6). The original archive commit for the Zermelo models is also a parent of this snapshot. The active releases are on the fork’s [main branch](https://github.com/akuklev/pts-rk/tree/main).
