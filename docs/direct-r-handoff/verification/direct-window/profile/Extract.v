From Stdlib Require Import Extraction.
From ManuscriptStepTwo Require Endpoint.
Set Extraction AccessOpaque.
Extraction Language Haskell.
Extraction "CheckedSource.hs" Endpoint.consistency.
