(** Bring an arbitrary priced input to one scratch cost table for this Walk.
    The identical numeric mass, input witness and input charge are preserved. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments ArithmeticCallSyntax.
From ObserverExpansion Require Export WalkCostGraft.
From ObserverExpansion Require WalkProgram CostGraft WalkCollect WalkSyntax.
From ManuscriptObserverWindow Require CostWindow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation nilc:= (atom GEmpty).
Definition field V k:=Add(WalkCostGraft.space V)(CostWindow.width k).
Definition width V k:=Payment.width(field V k).
Lemma budget G V k:derives G(Le(CostWindow.width k)(width V k)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|];unfold width;apply transitive with(t:=registers(field V k));[|apply width_reg].
 eapply transitive;[apply successor_right,reflexive|apply reg]. Qed.
Theorem actual_walk G V H R W U K T a b q d ys es e p k
 (M:derives G(WalkProgram.model V R W H))(N:derives G(CostProgram.model U K))(target:derives G(CostProgram.model(width V k)T))
 (walk:derives G(ask H V(WalkProgram.row true a b q d nilc nilc ys es e)))
 (input:derives G(cost U K true q d p k)):
 derives G(bounded_weight(width V k)T q(CostGraft.witness ys e es)p(WalkCostGraft.cap k)).
Proof. eapply from_walk_at;[exact M|exact target|apply ArithmeticAdditionCancellation.extend_right|exact walk|].
 exact(CostWindow.same_cost _ _ _ _ _ _ true _ _ _ _ N target (budget G V k) input (reflexive _ _)). Qed.
Definition bounded_accepted V H U K a E s q d p n:=BEx n
 (accepted(shift_term V)(shift_term H)(shift_term U)(shift_term K)true(shift_term a)(shift_term E)(shift_term s)
 (shift_term q)(shift_term d)(shift_term p)(Var 0)).
Lemma join_observed G V H U K a E s q d p n (O:derives G(ObservationProgram.observes V H a E s q d))
 (C:derives G(bounded_weight U K q d p n)):derives G(bounded_accepted V H U K a E s q d p n).
Proof.
 eapply ex_elim;[exact C|];eapply(ex_intro _ _ (Var 0));unfold bounded_accepted,accepted,inst;cbn [rename_formula subst_formula].
 unfold ask,wt;cbn [fst snd];rewrite !fact_rename,!fact_subst;cbn [map subst_term rename_term lift_rename replace_zero];
 rewrite !ArithmeticFormulaActions.rename_shift;cbn [subst_term];rewrite !instantiate_shift_term.
 apply and_intro;[exact(and_left _ _ _(here _ _))|apply and_intro;[|exact(and_right _ _ _(here _ _))]].
 apply under;pose proof(renaming _ _ S O) as Hs;unfold ObservationProgram.observes in Hs;rewrite fact_rename in Hs;exact Hs.
Qed.
Print Assumptions actual_walk.

(** The measured conclusion threads the literal outputs of the original
    subtraction-free substitution walk, including its physical proof number. *)
Definition priced_walk X H U K b q d ys es e p k:=And
 (ask H X(WalkProgram.row true Zero b q d nilc nilc ys es e))
 (bounded_weight U K q(CostGraft.witness ys e es)p(WalkCostGraft.cap k)).
Definition result X H U K b q d p k:=ArithmeticBoundedQuantifierBlocks.exists_block 3 X
 (priced_walk(ArithmeticClauseFormula.up 3 X)(ArithmeticClauseFormula.up 3 H)
 (ArithmeticClauseFormula.up 3 U)(ArithmeticClauseFormula.up 3 K)(ArithmeticClauseFormula.up 3 b)
 (ArithmeticClauseFormula.up 3 q)(ArithmeticClauseFormula.up 3 d)(Var 2)(Var 1)(Var 0)
 (ArithmeticClauseFormula.up 3 p)(ArithmeticClauseFormula.up 3 k)).
Lemma save G X H U K b q d ys es e p k (W:derives G(ask H X(WalkProgram.row true Zero b q d nilc nilc ys es e)))
 (P:derives G(bounded_weight U K q(CostGraft.witness ys e es)p(WalkCostGraft.cap k))):derives G(result X H U K b q d p k).
Proof. unfold result;eapply(ArithmeticWitnessAssignments.witnesses _ 3 X _ (regs[e;es;ys])).
 - intros [|[|[|i]]] z;first[exact(within _ _ _ _ _ 8 W)|exact(within _ _ _ _ _ 7 W)|exact(within _ _ _ _ _ 6 W)|lia].
 - unfold priced_walk,bounded_weight,ask,WalkProgram.row;cbn [subst_formula fst snd];rewrite fact_subst,witness_sub.
   cbn [map subst_term];rewrite !ArithmeticLocalAssignments.assign_up.
   unfold CostGraft.witness,WalkCostGraft.cap;rewrite ?ArithmeticCallSyntax.pair_subst;cbn [subst_term];rewrite ?ArithmeticLocalAssignments.assign_up.
   apply and_intro;[exact W|exact P].
Qed.
Lemma cap_ren k f:rn f(WalkCostGraft.cap k)=WalkCostGraft.cap(rn f k). Proof. reflexivity. Qed.
Theorem from_source G W R V O X H B U K T a E b u y q d p k
 (raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(obs:derives G(ObservationProgram.model V R(Succ W)O))
 (cm:derives G(CostProgram.model U K))(wm:derives G(WalkProgram.model X R W H))(scratch:derives G(CostProgram.model(width X k)T))
 (wfit:raw_fit G B W)(vfit:raw_fit G B V)(room:raw_fit G X(WalkCollect.width B))
 (cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))(inrow:derives G(accepted V O U K true a E y q d p k)):
 derives G(result X H(width X k)T b q d p k).
Proof.
 pose proof(WalkCollect.from_original G true W R V O X H B Zero u b y a E q d raw obs wm wfit vfit room cut (and_left _ _ _ inrow)) as A.
 eapply(WalkSyntax.use_result _ _ _ _ _ _ _ _ _ _ _ A);intros J f ys es e move F;
 unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold priced_walk,ask,WalkProgram.row;cbn [rename_formula fst snd];
 rewrite fact_rename;unfold bounded_weight;rewrite witness_ren;cbn [map rename_term];
 fold (ArithmeticClauseFormula.up 3);rewrite ?cap_ren,?ArithmeticBoundedClauseSyntax.up_rename.
 pose proof(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))) as graph.
 pose proof(move _ wm) as WM;rewrite WalkProgram.model_ren in WM;pose proof(move _ scratch) as S;rewrite model_ren in S;
 pose proof(move _ cm) as C;rewrite model_ren in C.
 pose proof(move _ (and_right _ _ _ inrow)) as D;change (derives J(rename_formula f(cost U K true q d p k))) in D;rewrite cost_ren in D.
 pose proof(actual_walk J (rn f X)(rn f H)(rn f R)(rn f W)(rn f U)(rn f K)(rn f T) Zero(rn f b)(rn f q)(rn f d)ys es e(rn f p)(rn f k) WM C S graph D) as price.
 exact(save _ _ _ _ _ _ _ _ _ _ _ _ _ graph price).
Qed.
Print Assumptions from_source.
