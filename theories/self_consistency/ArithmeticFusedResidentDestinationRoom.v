(** Price the actual offset destination used for the parent operand.
    The original beta and application reserves cover the subsequent
    weakening from its 3,590-row upper bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderBudget
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedHigherReturnCost ArithmeticFusedHigherRankTwoSourceRoom ArithmeticSourceApplicationObservations ArithmeticSourceBetaLeafCases
 ArithmeticTypedSourceTransfer ArithmeticSourceLocations.
Module ArithmeticFusedResidentDestinationRoom.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation bound:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation ready K N v:=(ArithmeticProjectedBinderWeakening.available K N(syntax_bound K)(iterate 3590 v)).
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Opaque iterate.
Lemma upper G F T A v (alloc:derives G(ArithmeticProjectedBinderBudget.allocation F(wide v))):derives G(bound(dst F T A)(iterate 3590 v)).
Proof. pose proof(ArithmeticFusedPathDeclarationAllocation.compact G F T A(wide v)alloc)as u.
 unfold wide in u;rewrite <-iterate_add in u;exact u. Qed.
Lemma at_destination G Q K F T A v r Z (M:=dst F T A)(rs:res G Q K M F T A(wide v)v r)
 (limit:derives G(ArithmeticFusedHigherReturnCost.room Z v)):derives G(ready M Z v).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)))).
 pose(bd:=upper _ F T A v alloc).
 pose(funded:=height_monotone (197+3590) 10000 ltac:(apply Nat.leb_le;vm_compute;reflexivity) G v);rewrite iterate_add in funded.
 unfold ArithmeticProjectedBinderWeakening.available,ArithmeticProjectedBinderWeakening.price.
 repeat first[solve[exact(ArithmeticFusedPathDeclarationProductRanks.normal rs)]|field limit|field bd|solve[eapply transitive;[exact funded|field limit]]|apply and_intro].
Qed.
Lemma inclusion G M Z v (ok:derives G(ready M Z v)):derives G(inc M Z).
Proof.
 pose(b:=iterate 3590 v). pose(step:=increasing 197 G b).
 apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;field ok|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;field ok|]].
 apply and_intro;eapply transitive with(t:=b);[field ok| |field ok|].
 all:eapply transitive;[exact step|field ok].
Qed.
Theorem beta G e a z c r d i k w p wa wc wt wx v q j h u out K F T A root (Q:=ArithmeticSourceLocations.at_model w)(M:=dst F T A)
 (obs:ArithmeticSourceBetaLeafCases.observations G e a z c r d i k w p wa wc wt wx v q j h u out)
 (rs:res G Q K M F T A(wide v)v root):derives G(ready M(ArithmeticSourceLocations.at_model z)v).
Proof. exact(at_destination G Q K F T A v root _ rs(ArithmeticFusedHigherRankTwoSourceRoom.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)). Qed.
Theorem application G b e mid stop r d h C p w s mode v q j k u z K F T A root (Q:=ArithmeticSourceLocations.at_model mid)(M:=dst F T A)
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (rs:res G Q K M F T A(wide v)v root):derives G(ready M(ArithmeticSourceLocations.at_model stop)v).
Proof. exact(at_destination G Q K F T A v root _ rs(ArithmeticFusedHigherRankTwoSourceRoom.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)). Qed.
End ArithmeticFusedResidentDestinationRoom.
Print Assumptions ArithmeticFusedResidentDestinationRoom.beta.
Print Assumptions ArithmeticFusedResidentDestinationRoom.application.
