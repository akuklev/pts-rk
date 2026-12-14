(** Recover a named substitution at any legal binder cutoff. The carrier
    of the original witness is independent of the bound used for recovery. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticModelCarrier
 ArithmeticSubstitutionCrossModel ArithmeticFactTransport.
Module ArithmeticFusedScopedRaw.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation sub W R k u t x:=(fact R(Succ W)Substitute[k;u;t;x]).
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Opaque iterate.
Lemma recover G v n k u t x W R X (mw:derives G(model W R(Succ W)))(sx:derives G(sub W R k u t x))
 (su:sc G n u)(st:sc G(Succ n)t)(cut:derives G(Le k n))(nb:derives G(Le n v))(ub:derives G(Le u v))(tb:derives G(Le t v))
 (go:forall J f y,mv G J f->val J(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)y->derives J(Eq y(rn f x))->derives J(rename_formula f X)):
 derives G X.
Proof.
 eapply(ArithmeticProjectedRawInput.observe G v n k u t X su st cut nb ub tb);intros J f y m p.
 apply(go J f y m p).
 eapply(ArithmeticSubstitutionCrossModel.unique J _ _ _ _ (rn f k)(rn f u)(rn f t)y(rn f x));
 [exact(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ p)|lift m mw model_rename|exact(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ p)|lift m sx fact_rename].
Qed.
Theorem bound G v n k u t x W R (mw:derives G(model W R(Succ W)))(sx:derives G(sub W R k u t x))
 (su:sc G n u)(st:sc G(Succ n)t)(cut:derives G(Le k n))(nb:derives G(Le n v))(ub:derives G(Le u v))(tb:derives G(Le t v)):
 derives G(Le x(iterate 153 v)).
Proof.
 eapply(recover G v n k u t x W R _ mw sx su st cut nb ub tb);intros J f y m p eq;cbn[rename_formula];rewrite iterate_rename.
 eapply left_equality;[exact eq|exact(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ p)].
Qed.
Theorem copy G v n k u t x W R B S (mw:derives G(model W R(Succ W)))(sx:derives G(sub W R k u t x))
 (su:sc G n u)(st:sc G(Succ n)t)(cut:derives G(Le k n))(nb:derives G(Le n v))(ub:derives G(Le u v))(tb:derives G(Le t v))
 (mb:derives G(model B S(Succ B)))(space:derives G(Le(iterate 153 v)B)):derives G(sub B S k u t x).
Proof.
 eapply(recover G v n k u t x W R _ mw sx su st cut nb ub tb);intros J f y m p eq;rewrite fact_rename.
 pose proof(m _ space)as cap;cbn[rename_formula]in cap;rewrite iterate_rename in cap.
 pose(sy:=ArithmeticModelCarrier.original_fact J _ _ _ _ Substitute _ cap (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ p)
 ltac:(lift m mb model_rename)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ p)).
 eapply ArithmeticFactTransport.transport;[|exact sy];repeat first[split|apply eq_reflexivity|exact eq|exact tt].
Qed.
End ArithmeticFusedScopedRaw.
Print Assumptions ArithmeticFusedScopedRaw.bound.
Print Assumptions ArithmeticFusedScopedRaw.copy.
