(** Preserve the atomic read on an application spine. The argument
    needs a full read and may itself contain arbitrary beta contractions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticBinaryConstructors
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedCompactPackage ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedReadTreeNeutralApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record. Local Opaque iterate.
Record room G K v n k u a b:=Room{
 model0:derives G(conditions K);cost:derives G(paid v K);subject:derives G(Le(app a b)(base v));depth:derives G(Le n(base v));cut:derives G(Le k(base v));replacement:derives G(Le u(base v)) }.
Lemma later {G K v n k u a b J f}(more:mv G J f)(s:room G K v n k u a b):room J(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f a)(rn f b).
Proof.
 destruct s as [mk cash bs nn kk uu];constructor;[lift more mk conditions_rename|lift more cash ArithmeticDevelopedCompactPackage.funded_ren| | | |].
 - pose proof(more _ bs)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;unfold base in h;rewrite iterate_rename in h;exact h.
 - pose proof(more _ nn)as h;cbn[rename_formula]in h;unfold base in h;rewrite iterate_rename in h;exact h.
 - pose proof(more _ kk)as h;cbn[rename_formula]in h;unfold base in h;rewrite iterate_rename in h;exact h.
 - pose proof(more _ uu)as h;cbn[rename_formula]in h;unfold base in h;rewrite iterate_rename in h;exact h.
Qed.
Lemma after_left G full K v n k u a b ar da x (s:room G K v n k u a b)(left:derives G(rec false K v n k u a ar da x))(right:derives G(result true K v n k u b)):
 derives G(result full K v n k u(app a b)).
Proof.
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ right);intros J f br db y more right0.
 rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticBinaryConstructors.binary_rename.
 destruct(later more s)as [mk money size nn kk uu].
 pose proof(more _ left)as left0;rewrite ArithmeticDevelopedReadTreeWitness.rec_ren in left0.
 destruct full;eapply ArithmeticDevelopedReadTreeWitness.pack;
 [exact(ArithmeticDevelopedReadTreeNodes.completed J ArithmeticBinaryConstructors.AppNode _ _ _ _ _ _ _ _ _ _ _ _ _ _ mk money size nn kk uu(eq_reflexivity _ _)left0 right0)|
  exact(ArithmeticDevelopedReadTreeNodes.assembled J ArithmeticBinaryConstructors.AppNode _ _ _ _ _ _ _ _ _ _ _ _ _ _ mk money size nn kk uu(eq_reflexivity _ _)left0 right0)].
Qed.
Theorem join G full K v n k u a b (s:room G K v n k u a b)(left:derives G(result false K v n k u a))(right:derives G(result true K v n k u b)):
 derives G(result full K v n k u(app a b)).
Proof.
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ left);intros J f ar da x more row.
 rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply after_left;[exact(later more s)|exact row|lift more right ArithmeticDevelopedReadTreeWitness.result_ren].
Qed.
End ArithmeticDevelopedReadTreeNeutralApplication.
Print Assumptions ArithmeticDevelopedReadTreeNeutralApplication.join.
