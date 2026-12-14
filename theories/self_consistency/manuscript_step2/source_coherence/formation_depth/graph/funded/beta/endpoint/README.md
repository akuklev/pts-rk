# Funded four-premise β rule

`Endpoint.at_layout` supplies the four child requests of original rule 11 for cut and weakening at an arbitrary visited occurrence. It takes the physical source guard and child rows, funded layout, and destination numeral and context. The same guard and tape pay the successor clock, decoded depth and extended context. The proof uses `Select.cut` for substitution, `WeakBank.run` for weakening and `Plan.run` to issue all four requests. [Endpoint.v](Endpoint.v) · [Finish.v](Finish.v)

A separate Rocq unit checks the definition `layout : Site.at_layout true := Endpoint.at_layout` against the caller's public interface. The private objects are in `_build/dec2-funded-beta-endpoint`. The archive contains the probe source, exact commands, logs, source hashes and pristine context comparison. [Receipt](verification/receipt.json) · [Archive](verification/local-checks.tar.gz)

The recheck with the revised height proof in `Select.cut` uses the pinned objects in `_build/dec2-funded-beta-endpoint-select2`. The two affected units and the caller declaration compiled closed. The focused kernel context matched pristine. [Recheck receipt](verification/select-recheck.json)
