From Stdlib Require Import Lia.
(** Read the erased scope of an operand stored in a sampled donor. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticOrderDeductions.
From ManuscriptArithmeticPass Require Import TowerSampling.
From ManuscriptErasureScope Require Scope.
From ManuscriptErasureSubstitute Require Import Frame Geometry CarryState RawWrites.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition window_of (e:nat->term):=window(e 5)(e 6)(e 7)(e 8)(e 9).
Lemma donor_size G e n k u w b r h j (f:derives G(frame e))(c:derives G(state(window_of e)(e 3)n k u w b r h)):
 derives G(Le b(level e j)).
Proof. exact(transitive _ _ _ _ (CarryState.below _ _ _ _ _ _ _ _ _ _ c)(grow G e 0 j ltac:(lia)f)). Qed.
Definition operand_scope G e n k u w b r h(f:derives G(frame e))(c:derives G(state(window_of e)(e 3)n k u w b r h)):
 derives G(scoped(e 22)(e 23)n w).
Proof. exact(Scope.scope G b h b r(e 22)(e 23)(CarryState.six _ _ _ _ _ _ _ _ _ _ c)(CarryState.raw _ _ _ _ _ _ _ _ _ _ c)
 (get _ _ seed_raw f)(donor_size _ _ _ _ _ _ _ _ _ 1 f c)(price _ _ _ f(CarryState.below _ _ _ _ _ _ _ _ _ _ c))
 (digits _ _ f)n u w(CarryState.operand _ _ _ _ _ _ _ _ _ _ c)). Qed.
Print Assumptions operand_scope.
