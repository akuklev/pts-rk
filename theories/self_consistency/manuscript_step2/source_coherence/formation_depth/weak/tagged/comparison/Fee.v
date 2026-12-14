(** The entering lookup digit pays the return from a physical tag offset. *)
From Stdlib Require Import List Lia.
From ManuscriptShiftComparison Require Offset.
From ManuscriptShiftSyntax Require Recover.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptArithmeticDecoration Require TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticScopeCarrier
 ArithmeticOffsetShiftEnvelopes ArithmeticInterchangeCarrier ArithmeticOffsetScopeOperations ArithmeticCallSyntax.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Lemma substituted w f:subst_term f(Offset.bill w)=Offset.bill(subst_term f w).
Proof.
 unfold Offset.bill,Recover.completion,ArithmeticInterchangeCarrier.limit,ArithmeticOffsetScopeOperations.limit;
 cbn [subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];
 unfold Recover.images,Offset.scope;rewrite !ArithmeticOffsetShiftEnvelopes.limit_subst,
 ArithmeticScopeCarrier.scope_limit_subst,TagPackets.ceiling_sub;reflexivity.
Qed.
Lemma computed:Offset.levels<=Schedule.levels. Proof. vm_compute;lia. Qed.
Theorem paid G w q z (old:le G w q)(parent:le G(it Schedule.levels q)z):le G(Offset.bill w)z.
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Offset.bill(Var 0)) G(fun _=>w)q(fun _=>old))as fee.
 rewrite substituted in fee.
 exact(transitive _ _ _ _ fee(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone _ _ computed G q)parent)).
Qed.
Eval vm_compute in Offset.levels.
Print Assumptions paid.
