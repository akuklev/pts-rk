(** Bounded membership of an old key in the least five-clause application
    checker. Both the checker and its carrier are determined by M. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax
 ArithmeticSourceModelWitnesses ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticTreeDeductions
 ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticPositiveMonotonicity ArithmeticFiniteLeastRelation.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptApplicationDomain Require Program.
Import ListNotations StructuralCodes ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition good M c:=And(Le c M)(BEx(Program.capacity M)
 (And(Program.model(sh M)(Var 0))(Program.row(sh M)(Var 0)(sh c)))).
Lemma small M c:bounded(good M c).
Proof. apply bounded_and;[constructor|apply bounded_ex,bounded_and;
 [apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|apply ArithmeticCheckerFacts.fact_bounded]]. Qed.
Lemma good_sub M c f:subst_formula f(good M c)=good(subst_term f M)(subst_term f c).
Proof. unfold good,BEx;cbn [subst_formula];rewrite Program.model_sub,Program.row_sub,!ArithmeticDigitSubstitution.lift_shift,Program.capacity_sub;reflexivity. Qed.
Lemma good_ren M c f:rename_formula f(good M c)=good(rn f M)(rn f c).
Proof. unfold good,BEx;cbn [rename_formula];rewrite Program.model_ren,Program.row_ren,!ArithmeticFormulaActions.rename_shift,Program.capacity_ren;reflexivity. Qed.
Lemma put G M c H (fit:derives G(Le c M))(bound:derives G(Le H(Program.capacity M)))
 (model:derives G(Program.model M H))(row:derives G(Program.row M H c)):derives G(good M c).
Proof.
 apply and_intro;[exact fit|apply(ex_intro _ _ H)]. unfold inst;cbn [subst_formula].
 rewrite Program.model_sub,Program.row_sub,!ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[exact bound|apply and_intro;assumption].
Qed.
Lemma open_good G M c Z (ok:derives G(good M c))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall H,
 derives J(Le H(Program.capacity(rn f M)))->derives J(Program.model(rn f M)H)->
 derives J(Program.row(rn f M)H(rn f c))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(and_right _ _ _ ok)|].
 apply(use _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0)).
 - rewrite <-Program.capacity_ren;eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Qed.
Lemma size G M c (p:derives G(good M c)):derives G(Le c M).
Proof. exact(and_left _ _ _ p). Qed.
Lemma transport G M c t (E:derives G(Eq c t))(p:derives G(good M c)):derives G(good M t).
Proof. pose proof(eq_subst G c t(good(sh M)(Var 0))) as eqn.
 unfold inst in eqn;rewrite !good_sub,!ArithmeticEquality.instantiate_shift_term in eqn;exact(eqn E p). Qed.

Lemma rejected G M tag tail
 (different:forall k,ArithmeticTreeCodes.tag_number(Program.tag k)<>ArithmeticTreeCodes.tag_number tag)
 (ok:derives G(good M(unary tag tail))):derives G Bot.
Proof.
 eapply(open_good _ _ _ _ ok);intros J f m H bound model row.
 rewrite ArithmeticArgumentPruning.unary_rename in row.
 eapply(Program.inspect _ _ _ _ Bot model row);intros k I j a mv eqn rec.
 rewrite ArithmeticArgumentPruning.unary_rename in eqn.
 eapply ArithmeticTreeDeductions.unary_distinct;[|exact eqn].
 exact(different k).
Qed.
Lemma no_conv G M tail:derives G(good M(unary CConversion tail))->derives G Bot.
Proof. apply rejected;destruct k;discriminate. Qed.

Lemma lambda_child G M a b A s T k (ok:derives G(good M(node CAbstraction[a;b;A;s;T;k]))):
 derives G(good M k).
Proof.
 assert(fit:derives G(Le k M)).
 { eapply ArithmeticOrderDeductions.transitive;[|exact(size _ _ _ ok)].
   exact(ArithmeticCallBounds.forget_successor _ _ _
    (GradeInduction.child_code G CAbstraction[a;b;A;s;T;k]5 ltac:(cbn;lia))). }
 eapply(open_good _ _ _ _ ok);intros J f m H bound model row.
 rewrite good_ren;rewrite LabelViews.code_ren in row;cbn [map] in row.
 apply(put _ _ _ H (m _ fit) bound model).
 eapply(Program.inspect _ _ _ _ _ model row);intros kind I j v mv eqn rec.
 rewrite LabelViews.code_ren in eqn;destruct kind.
 all:try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eqn];discriminate].
 rewrite Program.row_ren. eapply(ArithmeticFactTransport.transport _ _ _ _ [v 5]);[|exact rec].
 split;[|exact tt]. exact(LabelViews.component _ _ _ 5(ArithmeticTreeDeductions.unary_injective _ CAbstraction _ _ eqn)eq_refl).
Qed.

Lemma at_model G M c H (known:derives G(good M c))(cap:derives G(Le H(Program.capacity M)))
 (dst:derives G(Program.model M H)):derives G(Program.row M H c).
Proof.
 eapply(open_good _ _ _ _ known);intros J f m X bound old row;rewrite Program.row_ren.
 pose proof(m _ cap)as lim;cbn [rename_formula]in lim;rewrite Program.capacity_ren in lim.
 pose proof(m _ dst)as target;rewrite Program.model_ren in target.
 pose(incl:=ArithmeticFiniteLeastRelation.below_included _ _ _ _ _ old lim
   (ArithmeticFiniteLeastRelation.least_closed _ _ _ _ target)).
 exact(and_intro _ _ _ (and_left _ _ _ row)(ArithmeticPositiveMonotonicity.use_included _ _ _ _ _ incl
   (and_left _ _ _ row)(and_right _ _ _ row))).
Qed.

Lemma application_child G M ca cb A B s t op arg (fn:bool)
 (known:derives G(good M(node CApplication[ca;cb;A;B;s;t;op;arg]))):
 derives G(good M(if fn then op else arg)).
Proof.
 assert(fit:derives G(Le(if fn then op else arg)M)).
 { eapply ArithmeticOrderDeductions.transitive;[|exact(size _ _ _ known)].
   destruct fn;apply ArithmeticCallBounds.forget_successor;
     [exact(GradeInduction.child_code G CApplication[ca;cb;A;B;s;t;op;arg]6 ltac:(cbn;lia))|
      exact(GradeInduction.child_code G CApplication[ca;cb;A;B;s;t;op;arg]7 ltac:(cbn;lia))]. }
 eapply(open_good _ _ _ _ known);intros J f m H bound model row.
 rewrite good_ren;rewrite LabelViews.code_ren in row;cbn [map]in row.
 apply(put _ _ _ H (m _ fit) bound model).
 eapply(Program.inspect _ _ _ _ _ model row);intros kind I j v mv eqn rec.
 rewrite LabelViews.code_ren in eqn;destruct kind.
 all:try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eqn];discriminate].
 rewrite Program.row_ren;destruct rec as [left right];destruct fn.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [v 6]);[|exact left];split;[|exact tt].
   exact(LabelViews.component _ _ _ 6(ArithmeticTreeDeductions.unary_injective _ CApplication _ _ eqn)eq_refl).
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [v 7]);[|exact right];split;[|exact tt].
   exact(LabelViews.component _ _ _ 7(ArithmeticTreeDeductions.unary_injective _ CApplication _ _ eqn)eq_refl).
Qed.
Theorem application_children G M ca cb A B s t op arg
 (known:derives G(good M(node CApplication[ca;cb;A;B;s;t;op;arg]))):
 derives G(And(good M op)(good M arg)).
Proof.
 exact(and_intro _ _ _ (application_child _ _ _ _ _ _ _ _ _ _ true known)
  (application_child _ _ _ _ _ _ _ _ _ _ false known)).
Qed.
Print Assumptions lambda_child.
Print Assumptions no_conv.
Print Assumptions application_children.
