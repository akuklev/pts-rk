# Why the initial export was abandoned

Rocq proves an exact size identity for the literal guarded arithmetic formula. An independent evaluation of the embedded bounded checker gives 261,055,413 syntax nodes and 26,105,861 bounded quantifiers. Adding the tower guard at every quantifier and closing both input variables gives 6,082,662,866 nodes. A flat encoding that uses at least a byte per node exceeds the Wasm32 address space. The alternate classifier uses references to a selected primitive row. [Size theorem](../../../../../theories/self_consistency/direct_witness/window/Size.v) · [Fresh count probe](../Counts.v)

The separate proof-tree measurement is engineering evidence. With access to opaque source declarations enabled, stock Haskell extraction produced a 103,892,918-byte generator for the original guarded EA deduction. The raw constructor walk reached its ten-million-node cutoff. Memoization by GHC stable identity saturated a lower-count accumulator at 10¹⁸ unfolded occurrences within the first 200,000 visited objects. Unavailable helper bodies and unvisited branches contribute zero. This measures a partial demand-driven exploration. The formal formula count above and the final typing proof are independent of this profiler. [Measurement and hashes](measurement.json)

To reproduce the partial exploration, compile `Extract.v` on the registered loadpath used by the verifier. Put the resulting `CheckedSource.hs` beside copies of the scripts and Haskell drivers in a scratch directory. The pinned measurement used GHC 8.2.2.

```sh
python3 compact.py
python3 slice.py 8
ghc -O0 -rtsopts -o census Main.hs
./census 10000000
ghc -O0 -rtsopts -o shared Shared.hs
./shared 200000 1000000000000000000
```
