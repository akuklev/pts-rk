(** Interface probe joining the independently checked observer and cost
    theorems at the same concrete Walk fields. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From PTSrk.FiniteObservations Require ArgumentSelection.
From ObserverExpansion Require WalkSyntax WalkCollect WalkObserver WalkProgram WalkCostGraft CostGraft.
From ManuscriptCostedExpansion Require Import ScratchPrice.
From ManuscriptObserverWindow Require CostFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation nilc:=(atom GEmpty).
Theorem at_written_graft G W R V H X J T S U K M B a E A b u y q d ys es e p k
 (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (wm:derives G(WalkProgram.model X R W J))(dest:derives G(ObservationProgram.model T R(Succ W)S))
 (cm:derives G(CostProgram.model U K))(dm:derives G(CostProgram.model(ScratchPrice.width X k)M))
 (wf:raw_fit G B W)(vf:raw_fit G B V)(af:raw_fit G B A)(space:raw_fit G T(WalkObserver.width V B X))
 (cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))(input:derives G(accepted V H U K true a E y q d p k))
 (walk:derives G(ask J X(WalkProgram.row true Zero b q d nilc nilc ys es e))):
 derives G(bounded_accepted T S(ScratchPrice.width X k)M a E(binary TApp(binary TLam A b)u)q
 (CostGraft.witness ys e es)p(Succ(Mul k(numeral 5)))).
Proof.
 pose proof(and_left _ _ _ input) as obs;pose proof(and_right _ _ _ input) as wt0.
 assert(qfit:raw_fit G (WalkObserver.pool B X) q).
 { eapply transitive;[exact(within _ _ _ _ _ 3 obs)|];eapply transitive;[exact vf|].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|apply ArithmeticTermTowerBounds.increasing]. }
 pose proof(CostFormation.from_weight _ _ _ _ _ _ _ _ true _ _ _ _ cm dest (WalkObserver.room _ _ _ _ _ space) wt0 qfit) as fm0.
 pose proof(WalkObserver.from_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw old wm dest wf vf af space cut obs fm0 walk) as parts.
 apply join_observed;[exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ parts)))|
 exact(actual_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wm cm dm walk wt0)].
Qed.
Print Assumptions at_written_graft.
Definition returned T S U K a E s q p n:=BEx T(bounded_accepted(shift_term T)(shift_term S)(shift_term U)(shift_term K)
 (shift_term a)(shift_term E)(shift_term s)(shift_term q)(Var 0)(shift_term p)(shift_term n)).
Lemma accepted_sub V H U K a E s q d p k f:subst_formula f(accepted V H U K true a E s q d p k)=
 accepted(subst_term f V)(subst_term f H)(subst_term f U)(subst_term f K)true(subst_term f a)(subst_term f E)
 (subst_term f s)(subst_term f q)(subst_term f d)(subst_term f p)(subst_term f k).
Proof. unfold accepted,ask,wt;cbn [subst_formula fst snd];rewrite !fact_subst;reflexivity. Qed.
Lemma accepted_ren V H U K a E s q d p k f:rename_formula f(accepted V H U K true a E s q d p k)=
 accepted(rename_term f V)(rename_term f H)(rename_term f U)(rename_term f K)true(rename_term f a)(rename_term f E)
 (rename_term f s)(rename_term f q)(rename_term f d)(rename_term f p)(rename_term f k).
Proof. unfold accepted,ask,wt;cbn [rename_formula fst snd];rewrite !fact_rename;reflexivity. Qed.
Local Abbreviation rn:=rename_term.
Lemma bounded_sub V H U K a E s q d p k f:subst_formula f(bounded_accepted V H U K a E s q d p k)=
 bounded_accepted(subst_term f V)(subst_term f H)(subst_term f U)(subst_term f K)(subst_term f a)(subst_term f E)
 (subst_term f s)(subst_term f q)(subst_term f d)(subst_term f p)(subst_term f k).
Proof. unfold bounded_accepted,BEx;cbn [subst_formula];rewrite accepted_sub;cbn [subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma bounded_ren V H U K a E s q d p k f:rename_formula f(bounded_accepted V H U K a E s q d p k)=
 bounded_accepted(rn f V)(rn f H)(rn f U)(rn f K)(rn f a)(rn f E)(rn f s)(rn f q)(rn f d)(rn f p)(rn f k).
Proof. unfold bounded_accepted,BEx;cbn [rename_formula];rewrite accepted_ren;cbn [rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma returned_ren T S U K a E s q p k f:rename_formula f(returned T S U K a E s q p k)=
 returned(rn f T)(rn f S)(rn f U)(rn f K)(rn f a)(rn f E)(rn f s)(rn f q)(rn f p)(rn f k).
Proof. unfold returned,BEx;cbn [rename_formula];rewrite bounded_ren;cbn [rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma enclose G V H U K a E s q d p k (F:derives G(bounded_accepted V H U K a E s q d p k)):derives G(returned V H U K a E s q p k).
Proof. apply(ex_intro _ _ d);unfold inst;cbn [subst_formula];rewrite bounded_sub;cbn [subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[|exact F]. eapply(ex_elim _ _ _ F);
 match goal with |-derives (?A::?J) _=>pose proof(and_right _ _ _(here J A)) as P end;exact(within _ _ _ _ _ 4(and_left _ _ _ P)).
Qed.
Theorem from_priced_contractum G W R V H X J T S U K M B a E A b u y q d p k
 (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (wm:derives G(WalkProgram.model X R W J))(dest:derives G(ObservationProgram.model T R(Succ W)S))
 (cm:derives G(CostProgram.model U K))(dm:derives G(CostProgram.model(ScratchPrice.width X k)M))
 (wf:raw_fit G B W)(vf:raw_fit G B V)(af:raw_fit G B A)(walk_room:raw_fit G X(WalkCollect.width B))(space:raw_fit G T(WalkObserver.width V B X))
 (cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))(input:derives G(accepted V H U K true a E y q d p k)):
 derives G(returned T S(ScratchPrice.width X k)M a E(binary TApp(binary TLam A b)u)q p(WalkCostGraft.cap k)).
Proof.
 pose proof(WalkCollect.from_original G true W R V H X J B Zero u b y a E q d raw old wm wf vf walk_room cut (and_left _ _ _ input)) as O.
 eapply(WalkSyntax.use_result _ _ _ _ _ _ _ _ _ _ _ O);intros L f ys es e move P;rewrite returned_ren.
 pose proof(and_right _ _ _(and_right _ _ _(and_right _ _ _ P))) as graph.
 apply enclose with (d:=CostGraft.witness ys e es).
 eapply(at_written_graft L (rn f W)(rn f R)(rn f V)(rn f H)(rn f X)(rn f J)(rn f T)(rn f S)(rn f U)(rn f K)(rn f M)(rn f B)
 (rn f a)(rn f E)(rn f A)(rn f b)(rn f u)(rn f y)(rn f q)(rn f d)ys es e(rn f p)(rn f k)).
 - pose proof(move _ raw) as Z;rewrite model_rename in Z;exact Z.
 - pose proof(move _ old) as Z;rewrite ArgumentSelection.model_rename in Z;exact Z.
 - pose proof(move _ wm) as Z;rewrite WalkProgram.model_ren in Z;exact Z.
 - pose proof(move _ dest) as Z;rewrite ArgumentSelection.model_rename in Z;exact Z.
 - pose proof(move _ cm) as Z;rewrite CostProgram.model_ren in Z;exact Z.
 - pose proof(move _ dm) as Z;rewrite CostProgram.model_ren in Z;exact Z.
 - exact(move _ wf).
 - exact(move _ vf).
 - exact(move _ af).
 - exact(move _ space).
 - pose proof(move _ cut) as Z;rewrite fact_rename in Z;exact Z.
 - pose proof(move _ input) as Z;rewrite accepted_ren in Z;exact Z.
 - exact graph.
Qed.
Print Assumptions from_priced_contractum.
