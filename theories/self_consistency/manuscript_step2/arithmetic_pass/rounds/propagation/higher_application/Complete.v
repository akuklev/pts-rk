(** Four bounded existential witnesses, at exactly the four literal widths.
    The original model is shared by the pass and typing models. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticOriginalModelExistence ArithmeticFiniteSetActions
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping.
From ManuscriptArithmeticPass Require DegreeProgram PassRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptHigherApplication Require PhysicalPass HigherApplication Realized BudgetShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation cap x:=(ArithmeticFiniteSetActions.capacity(Succ x)).
Local Abbreviation sh:=shift_term.
Local Abbreviation context:=ArithmeticBoundedQuantifierBlocks.context.
Local Abbreviation map_one:=(ArithmeticBoundedBlockMapping.map_block 1).
Definition lift G A B X (p:derives G X):derives(B::context 1 A G)(shift_formula X).
Proof. apply under;exact(ArithmeticBoundedQuantifierBlocks.push 1 A G X p). Qed.
Section Allocation.
Variables W P V L:term.
Hypotheses (cw:sh W=W)(cp:sh P=P)(cv:sh V=V)(cl:sh L=L).
Definition matrix R F H K:=And(model W R(Succ W))(And(DegreeProgram.table P W R F)
 (And(TypingProgram.model V R(Succ W)H)(And(CertificateLabels.model L K)(HigherApplication.result P F V H L K)))).
Definition labelled R F H:=BEx(cap L)(matrix(sh R)(sh F)(sh H)(Var 0)).
Definition typed R F:=BEx(cap V)(labelled(sh R)(sh F)(Var 0)).
Definition passed R:=BEx(cap P)(typed(sh R)(Var 0)).
Definition allocated:=BEx(cap W)(passed(Var 0)).
Hypothesis run:forall J R F H K,derives J(model W R(Succ W))->derives J(DegreeProgram.table P W R F)->
 derives J(TypingProgram.model V R(Succ W)H)->derives J(CertificateLabels.model L K)->derives J(HigherApplication.result P F V H L K).
Lemma lift_raw G A B R (p:derives G(model W R(Succ W))):derives(B::context 1 A G)(model W(sh R)(Succ W)).
Proof. pose proof(lift G A B _ p)as h;unfold shift_formula in h;rewrite model_rename in h;
 change(derives(B::context 1 A G)(model(sh W)(sh R)(Succ(sh W))))in h;rewrite cw in h;exact h. Qed.
Lemma lift_pass G A B R F (p:derives G(DegreeProgram.table P W R F)):
 derives(B::context 1 A G)(DegreeProgram.table P W(sh R)(sh F)).
Proof. pose proof(lift G A B _ p)as h;unfold shift_formula in h;rewrite PassRows.table_ren in h;
 fold shift_term in h;rewrite cw,cp in h;exact h. Qed.
Lemma lift_six G A B R H (p:derives G(TypingProgram.model V R(Succ W)H)):
 derives(B::context 1 A G)(TypingProgram.model V(sh R)(Succ W)(sh H)).
Proof. pose proof(lift G A B _ p)as h;unfold shift_formula in h;rewrite TypingViews.model_ren in h;
 change(derives(B::context 1 A G)(TypingProgram.model(sh V)(sh R)(Succ(sh W))(sh H)))in h;rewrite cw,cv in h;exact h. Qed.
Lemma label_step G R F H (raw:derives G(model W R(Succ W)))(pass:derives G(DegreeProgram.table P W R F))
 (six:derives G(TypingProgram.model V R(Succ W)H)):derives G(labelled R F H).
Proof. pose proof(CertificateLabels.build G L)as labels;rewrite cl in labels.
 unfold labelled;eapply map_one;[|exact labels].
 pose(r:=lift_raw G (cap L)(CertificateLabels.model L(Var 0))R raw).
 pose(p:=lift_pass G (cap L)(CertificateLabels.model L(Var 0))R F pass).
 pose(s:=lift_six G (cap L)(CertificateLabels.model L(Var 0))R H six).
 apply and_intro;[exact r|apply and_intro;[exact p|apply and_intro;[exact s|apply and_intro;[apply here|]]]].
 exact (run _ (sh R) (sh F) (sh H) (Var 0) r p s (here _ _)).
Qed.
Lemma six_step G R F (raw:derives G(model W R(Succ W)))(pass:derives G(DegreeProgram.table P W R F)):
 derives G(typed R F).
Proof. pose proof(TypingProgram.build G V R(Succ W))as six.
 change(derives G(BEx(cap V)(TypingProgram.model(sh V)(sh R)(Succ(sh W))(Var 0))))in six;rewrite cv,cw in six.
 unfold typed;eapply map_one;[|exact six];apply label_step;[apply lift_raw,raw|apply lift_pass,pass|apply here].
Qed.
Lemma pass_step G R (raw:derives G(model W R(Succ W))):derives G(passed R).
Proof. pose proof(DegreeProgram.exists_table G P W R)as pass;rewrite cp,cw in pass.
 unfold passed;eapply map_one;[|exact pass];apply six_step;[apply lift_raw,raw|apply here].
Qed.
Lemma construct G:derives G allocated.
Proof. pose proof(ArithmeticOriginalModelExistence.exists_model G W(Succ W))as raw.
 change(derives G(BEx(cap W)(model(sh W)(Var 0)(Succ(sh W)))))in raw;rewrite cw in raw.
 unfold allocated;eapply map_one;[|exact raw];apply pass_step,here.
Qed.
End Allocation.
Definition sentence:=allocated Realized.raw_budget(PhysicalPass.budget PhysicalPass.stages)Realized.six_budget HigherApplication.budget.
Theorem checked:derives [] sentence.
Proof.
 apply(construct _ _ _ _ BudgetShift.raw BudgetShift.passes BudgetShift.six BudgetShift.labels).
 intros J R F H K raw pass six labels;apply(Realized.checked J _ R _ F _ H _ K raw pass six labels);
 apply ArithmeticOrderDeductions.reflexive.
Qed.
Print Assumptions checked.
