(** Specialize the lower bound to the exact two native producer calls. *)
From ManuscriptFormationBounds Require FormationBound Unavoidable.
From ManuscriptSourceDecoration Require Formation Regular.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ArithmeticTreeCodes.
Local Abbreviation code p := (ArithmeticTreeCodes.encode (ExplicitProofChecker.quote_typing p)).
Definition lookup := Formation.lookup_formed FormationBound.valid fzero.
Theorem lookup_larger : code FormationBound.original < code (Formation.proof lookup).
Proof. apply Unavoidable.every_formation. Qed.
Theorem regular_larger : code FormationBound.original < code (Formation.proof (Regular.regular FormationBound.original)).
Proof. apply Unavoidable.every_formation. Qed.
Print Assumptions lookup_larger.
Print Assumptions regular_larger.
