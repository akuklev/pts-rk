(** A numerical receipt for a generated original proof supplies its actual
    height row. Each descent squares the available bound on the child. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationHeight Require Depth DepthView Construct Original.
From ManuscriptFormationBounds Require HeightCredit.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticCallCongruence
 ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticTypedSourceApplicationRules ArithmeticNormalHistoryTraversal ArithmeticFormulaActions ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticTypedSourceGenerationRules.ArithmeticTypedSourceGenerationRules.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation sh := shift_term.
Local Abbreviation fits := HeightCredit.fits.
Local Abbreviation node j key cs := (pair_term j (pair_term key (codes cs))).
Definition query W V H c := BAll W
 (Imp (fits (Var 0) (sh c)) (Depth.tree (sh V) (sh H) (sh c) (Var 0))).
Lemma query_ren W V H c f : rename_formula f (query W V H c) = query (rn f W) (rn f V) (rn f H) (rn f c).
Proof.
 unfold query,BAll,fits,HeightCredit.limit,Depth.tree; cbn [rename_formula]; rewrite DepthView.row_ren;
 rewrite !ArithmeticFormulaActions.rename_shift; reflexivity.
Qed.
Lemma query_sub W V H c f : subst_formula f (query W V H c) = query (st f W) (st f V) (st f H) (st f c).
Proof.
 unfold query,BAll,fits,HeightCredit.limit,Depth.tree,Depth.row; cbn [subst_formula]; rewrite fact_subst;
 cbn [map subst_term]; rewrite !ArithmeticDigitSubstitution.lift_shift; reflexivity.
Qed.
Lemma read G W V H c h (all : derives G (query W V H c)) (cap : derives G (Le h W))
 (size : derives G (fits h c)) : derives G (Depth.tree V H c h).
Proof.
 pose proof (all_elim _ _ h all) as at_h.
 unfold inst,fits,HeightCredit.limit,Depth.tree,Depth.row in at_h; cbn [subst_formula] in at_h;
 rewrite fact_subst in at_h; cbn [map subst_term] in at_h; rewrite !instantiate_shift_term in at_h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ at_h cap) size).
Qed.
Lemma zero_height G h j key ps (z : derives G (Eq h Zero)) (size : derives G (fits h (node j key ps))) : derives G Bot.
Proof.
 apply (HeightCredit.no_node G j (pair_term key (codes ps))).
 eapply right_equality; [exact (exponential _ _ _ (exponential _ _ _ z))|exact size].
Qed.
Lemma child G W V H h j key ps i p (member : nth_error ps i = Some p)
 (cap : derives G (Le h W)) (size : derives G (fits h (node j key ps)))
 (ih : derives G (query W V H p)) : derives G (DepthView.below V H p h).
Proof.
 eapply or_elim; [exact (ArithmeticNormalHistoryTraversal.split G h)| |].
 - apply false_elim. eapply zero_height; [apply here|apply under; exact size].
 - eapply ex_elim; [apply here|].
   match goal with |-derives (?F::?C) _ => pose (m := ArithmeticSourceModelWitnesses.under_binder ((BEx h (Eq (sh h) (Succ (Var 0))))::G) F);
     pose (lower := and_left _ _ _ (here C F)); pose (eqh := and_right _ _ _ (here C F)) end.
   pose proof (m _ (under _ _ _ ih)) as all; rewrite query_ren in all.
   pose proof (m _ (under _ _ _ size)) as credit.
   unfold fits,HeightCredit.limit in credit; cbn [rename_formula] in credit.
   rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in credit.
   pose proof (right_equality _ _ _ _ (exponential _ _ _ (exponential _ _ _ eqh)) credit) as pos.
   pose proof (HeightCredit.descend _ (Var 0) (sh j) (sh key) (map (rn S) ps) i pos) as amount.
   pose proof (nth_error_map (rn S) i ps) as entry; rewrite member in entry.
   replace (nth i (map (rn S) ps) Zero) with (sh p) in amount by (symmetry; eapply nth_error_nth;exact entry).
   unfold shift_formula; rewrite DepthView.below_ren.
   eapply (DepthView.put _ _ _ _ _ (Var 0)).
   + eapply right_equality; [apply symmetry;exact eqh|apply reflexive].
   + eapply read; [exact all|eapply transitive;[exact lower|exact (m _ (under _ _ _ cap))]|exact amount].
Qed.

Definition template := query (Var 2) (Var 4) (Var 5) (Var 1).
Lemma small : bounded template.
Proof. unfold template,query; apply bounded_all,bounded_imp; [constructor|apply fact_bounded]. Qed.
Lemma value e c j : result template e c j = query (e 0) (e 2) (e 3) c.
Proof. unfold result,template; rewrite query_sub; reflexivity. Qed.

Lemma at_rule cl (s : layout cl) : local_with_prior template Original.ambient cl s.
Proof.
 intros G e c cs funds raw root src children _ _ hist _.
 unfold assumptions in funds; rewrite Original.available in funds; rewrite value.
 eapply (TagInductionChildren.open_list _ G (e 0) (e 1) cs (subgoals s) _ eq_refl raw children).
 intros J f move ps len same rows. rewrite query_ren.
 pose proof (move _ root) as eqc; cbn [rename_formula] in eqc; rewrite !ArithmeticCallSyntax.pair_rename in eqc.
 pose proof (move _ funds) as m; rewrite Original.funded_ren in m.
 pose proof (move _ hist) as prev; rewrite ArithmeticInductionSyntax.before_rename,property_rename in prev.
 pose proof (move _ (Payment.within _ _ _ _ _ 0 src)) as bound.
 pose (j := rn f (judgment s)); pose (r := rn f (rule_code s)).
 assert (eqroot : derives J (Eq (node j r ps) (rn f c))).
 { eapply transitivity; [|exact eqc]. apply ArithmeticCallCongruence.pair_equal; [apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal; [apply eq_reflexivity|exact same]. }
 assert (kids : forall i p, nth_error ps i = Some p -> derives J (query (rn f (e 0)) (rn f (e 2)) (rn f (e 3)) p)).
 { intros i p member. assert (idx : i < length ps) by (apply nth_error_Some;rewrite member;discriminate).
   replace p with (nth i ps Zero) by (eapply nth_error_nth;exact member).
   assert (lt : derives J (Le (Succ (nth i ps Zero)) (rn f c))).
   { eapply right_equality;[exact eqroot|]. eapply ArithmeticOrderDeductions.transitive.
     - apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component.
     - eapply ArithmeticOrderDeductions.transitive; [apply ArithmeticPairDeductions.right_bound|].
       apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
   pose proof (prior _ template (acted f e) (rn f c) (nth i ps Zero) _ prev lt (rows i ltac:(lia))) as ih.
   rewrite value in ih;exact ih. }
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?I _ => assert (u : ArithmeticSourceModelWitnesses.extends J I S) by
   (intros A d;do 2 apply under;exact (renaming _ _ S d)) end.
 pose proof (u _ eqroot) as eqn; cbn [rename_formula] in eqn; rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in eqn.
 pose proof (u _ m) as md; rewrite Original.funded_ren in md.
 eapply two_equal; [exact eqn|apply eq_reflexivity|].
 eapply (Construct.node _ _ _ _ _ _ (Var 0) _ (and_left _ _ _ md) (and_right _ _ _ md)).
 - apply under,here.
 - eapply left_equality; [apply symmetry;exact eqn|exact (u _ bound)].
 - intros i p member.
   destruct (nth_error ps i) as [v|] eqn:old.
   + rewrite nth_error_map,old in member; inversion member; subst p.
     eapply child; [rewrite nth_error_map,old;reflexivity|apply under,here| |].
     * eapply left_equality; [apply symmetry;exact eqn|apply here].
     * pose proof (u _ (kids i v old)) as ih;rewrite query_ren in ih;exact ih.
   + rewrite nth_error_map,old in member;discriminate.
Qed.
Lemma cases : rule_cases_with_prior template Original.ambient.
Proof. unfold rule_cases_with_prior;cbn [ArithmeticCheckerRules.rules cases_with_prior all_layouts fst snd];
 repeat split; first [apply at_rule|exact tt]. Qed.
Theorem from_code G W R V H c j h (raw : derives G (model W R (Succ W)))
 (md : derives G (Depth.model V H)) (room : derives G (Le (Workspace.price W) V))
 (row : derives G (fact R (Succ W) Tree [c;j])) (height : derives G (Le h W))
 (size : derives G (fits h c)) : derives G (Depth.tree V H c h).
Proof.
 pose (e := fun i => nth i [W;R;V;H] Zero).
 assert (funds : assumptions G Original.ambient e) by
 (unfold assumptions;rewrite Original.available;exact (and_intro _ _ _ md room)).
 pose proof (tree_with_prior G template Original.ambient e c j small cases funds raw row) as all.
 rewrite value in all; exact (read _ _ _ _ _ _ all height size).
Qed.
Print Assumptions from_code.
