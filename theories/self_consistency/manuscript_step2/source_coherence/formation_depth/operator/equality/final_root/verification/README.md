# Root specialization and the induction ceiling

`ManuscriptFinalRoot.Endpoint.at_occurrence` takes the six physical typing writers, `forall k, Walk.writer k`, and proves `Writer.at_occurrence`. `Root.elaborate` composes that theorem with `ManuscriptWholeStart.Formation.elaborate` to obtain `TraceEndpoint.elaborates` under the same hypothesis.

For a physical occurrence with key `c`, `Digit.open_at` reads the original tower at `typing(typing_base(trace 15, trace 10, trace 8), Succ c)`. The paired certificate has key at most that digit `u`, and `u ≤ z` for the supplied root digit `z`. The caller's raw, six and label tables all have width `z`. The construction installs the six empty telescope row there and uses the faithful empty prefix. It publishes the same witness in the caller's table.

`Ceiling.limit z R H K` is the bound for all 23 registers in the bounded universal. It equals `capacity(Succ z) + (z + (R + (H + K)))`. Here `R,H,K` are the actual table codes. `Rooms.fresh` covers an allocated table whose width is at most `z` and whose code fits that width's set capacity. `Rooms.child_fit` accepts bounds by `z` for ordinary fields and by the ceiling for table-code fields 16, 18 and 20. A strengthened recursive writer can keep the ceiling under renaming via `Rooms.moved` and supply its comparison with `e 0` at each child call.

`ContextRoom.stage` proves `it512(trace 0) ≤ u` from the trace entry, `c ≤ trace 8` and the actual stage row. `ContextRoom.write_fee` gives `PhysicalWrites.width b ≤ u` for any chosen `b ≤ it256(trace 0)`. This pays the write for a transformed telescope once the recursive binder invariant bounds the telescope fields by `b`.

The receipt records private single-job compilation and focused, nonrecursive kernel checks. The upstream modules are the registered objects from the receiving cache. Exact command lines, times and outputs are in `checks.tar.gz`.
