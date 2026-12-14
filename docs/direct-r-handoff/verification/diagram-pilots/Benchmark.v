From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From DirectDiagramTests Require SharedLedger.
Extraction Language OCaml.
Extraction "ledger_bench.ml" SharedLedger.raw_bench SharedLedger.share_bench.
