(** Bounded source-only traversal of the conversion spine of a physical
    operator certificate. At its first abstraction, k is the body proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax
 ArithmeticSourceModelWitnesses ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticTreeDeductions
 ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptRetainedOperator Require Grammar.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition at_ M c k:=And(Le c M)(And(Le k M)(BEx(Grammar.capacity M)
 (And(Grammar.model(sh M)(Var 0))(Grammar.row(sh M)(Var 0)(sh c)(sh k))))).
Lemma small M c k:bounded(at_ M c k).
Proof. apply bounded_and;[constructor|apply bounded_and;[constructor|apply bounded_ex,bounded_and;
 [apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|apply ArithmeticCheckerFacts.fact_bounded]]]. Qed.
Lemma at_sub M c k f:subst_formula f(at_ M c k)=at_(subst_term f M)(subst_term f c)(subst_term f k).
Proof. unfold at_,BEx;cbn [subst_formula];rewrite Grammar.model_sub,Grammar.row_sub,!ArithmeticDigitSubstitution.lift_shift,Grammar.capacity_sub;reflexivity. Qed.
Lemma at_ren M c k f:rename_formula f(at_ M c k)=at_(rn f M)(rn f c)(rn f k).
Proof. unfold at_,BEx;cbn [rename_formula];rewrite Grammar.model_ren,Grammar.row_ren,!ArithmeticFormulaActions.rename_shift,Grammar.capacity_ren;reflexivity. Qed.
Lemma put G M c k H (fit:derives G(Le c M))(tip:derives G(Le k M))(bound:derives G(Le H(Grammar.capacity M)))
 (model:derives G(Grammar.model M H))(row:derives G(Grammar.row M H c k)):derives G(at_ M c k).
Proof.
 apply and_intro;[exact fit|apply and_intro;[exact tip|apply(ex_intro _ _ H)]]. unfold inst;cbn [subst_formula].
 rewrite Grammar.model_sub,Grammar.row_sub,!ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[exact bound|apply and_intro;assumption].
Qed.
Lemma open_at G M c k Z (ok:derives G(at_ M c k))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall H,
 derives J(Le H(Grammar.capacity(rn f M)))->derives J(Grammar.model(rn f M)H)->
 derives J(Grammar.row(rn f M)H(rn f c)(rn f k))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(and_right _ _ _(and_right _ _ _ ok))|].
 apply(use _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0)).
 - rewrite <-Grammar.capacity_ren;eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Qed.
Lemma size G M c k (p:derives G(at_ M c k)):derives G(Le c M).
Proof. exact(and_left _ _ _ p). Qed.
Lemma tip_size G M c k (p:derives G(at_ M c k)):derives G(Le k M).
Proof. exact(and_left _ _ _(and_right _ _ _ p)). Qed.
Lemma transport G M c c' k k' (C:derives G(Eq c c'))(K:derives G(Eq k k'))(old:derives G(at_ M c k)):
 derives G(at_ M c' k').
Proof.
 pose proof(eq_subst G c c'(at_(sh M)(Var 0)(sh k)))as mc.
 pose proof(eq_subst G k k'(at_(sh M)(sh c')(Var 0)))as mk.
 unfold inst in mc,mk;rewrite !at_sub,!ArithmeticEquality.instantiate_shift_term in mc,mk.
 exact(mk K(mc C old)).
Qed.
Lemma on_key G M head c k (eqn:derives G(Eq head c))(old:derives G(at_ M c k)):
 derives G(at_ M head k).
Proof. exact(transport _ _ _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eqn)(eq_reflexivity _ _)old). Qed.

Definition child G M kind (v:nat->term):Type:=match kind with
 | Grammar.binder=>unit|Grammar.converted=>derives G(at_ M(v 2)(v 4)) end.
Lemma cases G M c k Z (ok:derives G(at_ M c k))
 (use:forall kind J f,ArithmeticSourceModelWitnesses.extends G J f->forall v,
    derives J(Eq(Grammar.key kind v)(rn f c))->derives J(Eq(Grammar.endpoint kind v)(rn f k))->
    child J(rn f M)kind v->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose proof(size _ _ _ _ ok) as cost;pose proof(tip_size _ _ _ _ ok) as tip.
 eapply(open_at _ _ _ _ _ ok);intros J f m H cap model row.
 eapply(Grammar.inspect _ _ _ _ _ _ model row);intros kind I j v mv eqn endeq rec.
 pose(combined:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticEquality.rename_term_comp in eqn,endeq.
 apply(use kind I _ combined v eqn endeq);destruct kind;[exact tt|]. unfold child.
 rewrite <-ArithmeticEquality.rename_term_comp.
 pose proof(mv _ cap)as cap';cbn [rename_formula] in cap';rewrite Grammar.capacity_ren in cap'.
 pose proof(mv _ model)as model';rewrite Grammar.model_ren in model'.
 eapply(put _ _ _ _ (rn j H));[| |exact cap'|exact model'|exact rec];rewrite ArithmeticEquality.rename_term_comp.
 - eapply transitive;[|exact(combined _ cost)]. eapply right_equality;[exact eqn|].
   exact(ArithmeticCallBounds.forget_successor _ _ _
    (GradeInduction.child_code I CConversion(Grammar.fields Grammar.converted v)2 ltac:(cbn;lia))).
 - eapply left_equality;[apply ArithmeticEquality.symmetry;exact endeq|exact(combined _ tip)].
Qed.
Lemma abstraction G M a b A s T p k (ok:derives G(at_ M(node CAbstraction[a;b;A;s;T;p])k)):
 derives G(Eq p k).
Proof.
 eapply(cases _ _ _ _ _ ok);intros kind J f mv v key tip rec;rewrite LabelViews.code_ren in key.
 destruct kind;[|apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact key];discriminate].
 eapply ArithmeticEquality.transitivity;[|exact tip];apply ArithmeticEquality.symmetry.
 exact(LabelViews.component _ _ _ 5(ArithmeticTreeDeductions.unary_injective _ CAbstraction _ _ key)eq_refl).
Qed.
Lemma conversion G M A B p e k (ok:derives G(at_ M(node CConversion[A;B;p;e])k)):derives G(at_ M p k).
Proof.
 eapply(cases _ _ _ _ _ ok);intros kind J f mv v key tip rec;rewrite LabelViews.code_ren in key.
 destruct kind;[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact key];discriminate|].
 rewrite at_ren;eapply transport;[|exact tip|exact rec].
 exact(LabelViews.component _ _ _ 2(ArithmeticTreeDeductions.unary_injective _ CConversion _ _ key)eq_refl).
Qed.
Definition regs (xs:list term)i:=nth i xs Zero.
Lemma lambda_intro G M a b A s T p (fit:derives G(Le(node CAbstraction[a;b;A;s;T;p])M)):
 derives G(at_ M(node CAbstraction[a;b;A;s;T;p])p).
Proof.
 assert(tip:derives G(Le p M)).
 { eapply transitive;[|exact fit]. exact(ArithmeticCallBounds.forget_successor _ _ _
    (GradeInduction.child_code G CAbstraction[a;b;A;s;T;p]5 ltac:(cbn;lia))). }
 eapply ex_elim;[exact(Grammar.allocate G M)|].
 unfold shift_formula;rewrite at_ren,LabelViews.code_ren;cbn [map].
 pose(mv:=ArithmeticSourceModelWitnesses.under_binder G (And(Le(Var 0)(sh(Grammar.capacity M)))(Grammar.model(sh M)(Var 0)))).
 pose proof(mv _ fit)as cost;cbn [rename_formula] in cost;rewrite LabelViews.code_ren in cost.
 apply(put _ _ _ _ (Var 0) cost (mv _ tip));[rewrite <-Grammar.capacity_ren;eapply and_left;apply here|eapply and_right;apply here|].
 apply(Grammar.install _ _ _ Grammar.binder (regs(map(rn S)[a;b;A;s;T;p])));[eapply and_right;apply here|exact cost|exact(mv _ tip)|exact tt].
Qed.
Lemma conv_intro G M A B p e k (fit:derives G(Le(node CConversion[A;B;p;e])M))(old:derives G(at_ M p k)):
 derives G(at_ M(node CConversion[A;B;p;e])k).
Proof.
 eapply(open_at _ _ _ _ _ old);intros J f mv H bound model rec.
 rewrite at_ren,LabelViews.code_ren;pose proof(mv _ fit)as cost;cbn [rename_formula] in cost;rewrite LabelViews.code_ren in cost.
 pose(tip:=mv _ (tip_size _ _ _ _ old)).
 apply(put _ _ _ _ H cost tip bound model).
 exact(Grammar.install _ _ _ Grammar.converted (regs(map(rn f)[A;B;p;e;k]))model cost tip rec).
Qed.
Print Assumptions small.
Print Assumptions cases.
Print Assumptions abstraction.
Print Assumptions conversion.
Print Assumptions lambda_intro.
Print Assumptions conv_intro.
