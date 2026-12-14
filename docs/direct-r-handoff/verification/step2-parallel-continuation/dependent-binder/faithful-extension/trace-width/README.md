# The formation-end width exceeds the address bound

From `TraceEntry.entry e` alone, `TraceWidth.wide` derives `invoke Tree [Succ (2^(2^(e 8))); Zero] ≤ e 0` in EA. The physical root supplies its key bound in the input checker, the first source digit covers that checker, and the formation-end digit pays 256 iterations over the first digit. Consequently a uniform address guard even at the double-exponential key ceiling yields falsity when specialized to the formation-end width. The theorem compares the two widths on the same trace. It does not assert that a particular Tree is installed at the threshold address.

Both deductions closed on Rocq 9.2.0. Four of 2,400 loaded objects were checked directly and 2,396 matched the full-shift receipt. The kernel context matched this run's fresh 150-library pristine context. [Receipt](receipt.json) · [Proof and kernel logs](evidence.tar.gz)
