(** The cases left after the original classifier comparison and the
    independent clocked operand payment. All tests occur in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticScopedRenaming
 ArithmeticSourceModelWitnesses ArithmeticFusedOccurrenceCopyHead ArithmeticBinderSkeletonCertified ArithmeticHereditaryNormalSetup.
Module ArithmeticDevelopedSelectedBranches.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Definition rest b eq0 dom cod:=Or b(And(Not eq0)(Or(Not dom)(Not cod))).
Definition pending Q U W body:=rest(shape true body)(Eq W U)(pure(normal_bound Q)U)(pure(normal_bound Q)W).
Lemma pending_ren Q U W body f:rename_formula f(pending Q U W body)=pending(rename_parameters f Q)(rename_term f U)(rename_term f W)(rename_term f body).
Proof. unfold pending,rest,Not;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,!ArithmeticBinderSkeletonCertified.pure_rename;reflexivity. Qed.
Local Ltac member:=first[apply here|apply under;member].
Local Ltac at_id work:=
 match goal with |-derives ?J ?R=>rewrite <-(ArithmeticScopedRenaming.identity R);
 eapply(work J(fun i=>i));first[intros B h;rewrite ArithmeticScopedRenaming.identity;repeat apply under;exact h|rewrite ArithmeticScopedRenaming.identity;member] end.
Lemma split G b eq0 dom cod R
 (same:forall J f,mv G J f->derives J(rename_formula f(Not b))->derives J(rename_formula f eq0)->derives J(rename_formula f R))
 (trees:forall J f,mv G J f->derives J(rename_formula f(Not b))->derives J(rename_formula f dom)->derives J(rename_formula f cod)->derives J(rename_formula f R)):
 derives G(Or(rest b eq0 dom cod)R).
Proof.
 eapply or_elim;[exact(classical G b)|apply or_left,or_left,here|].
 eapply or_elim;[apply(classical _ eq0)| |].
 - apply or_right;at_id same.
 - eapply or_elim;[apply(classical _ dom)| |].
   + eapply or_elim;[apply(classical _ cod)| |].
     * apply or_right;at_id trees.
     * apply or_left,or_right,and_intro;[member|apply or_right,here].
   + apply or_left,or_right,and_intro;[member|apply or_left,here].
Qed.
End ArithmeticDevelopedSelectedBranches.
Print Assumptions ArithmeticDevelopedSelectedBranches.split.
