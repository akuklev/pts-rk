# Source equality, product congruence and classifier instantiation

The cache-disabled macOS build compiled 2,191 frozen project modules. Rocq 9.2 recursively checked 2,392 libraries and covered every project module in the inventory. All nine marked assumption reports closed. A separate build of pristine `723cf2ec` produced the identical context summary across 150 libraries. [Result and tool versions](macos.json) · [Commands, logs and context](macos-evidence.tar.gz)

The roots cover instantiating a classifier at a common operand, selecting the middle term in transitivity, transporting both fields of a product, allocating the receivers, and pricing source occurrences. The complete original equality interpreter, the height-based schedule for reconstructed formations, and the final consistency sentence are outside this snapshot. [Frozen sources and verifier](sources.tar.gz)

For reproduction, extract `sources.tar.gz` in an empty directory on the main drive. In the pinned switch run `opam exec -- python3 -u linux.py`. The verifier checks project coverage and compares the two kernel context summaries. The verified SHA-256 values are `1ccb8cda823ca84a9abea169c57533c1d6b7a02ef02922676492858d91e1fa04` for the sources and `30a28f87d77f055139610286f1008919a92f2090a7c63426a4ecdd8b0f05ed21` for the evidence.
