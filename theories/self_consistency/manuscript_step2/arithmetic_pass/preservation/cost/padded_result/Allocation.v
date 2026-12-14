(** The five model codes are bounded quantifiers of the closed EA sentence. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFiniteSetActions ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticOriginalModelExistence ArithmeticTermTowerBounds.
From ManuscriptHigherApplication Require BudgetShift Complete Realized HigherApplication PhysicalPass.
From ManuscriptArithmeticPass Require DegreeProgram PassRows Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews SixCode.
From ManuscriptPassLabels Require CertificateLabels Quotation.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptPaddedHit Require Site Padding Board.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation cl := BudgetShift.closed.
Local Abbreviation sh := shift_term.
Local Abbreviation cap x := (ArithmeticFiniteSetActions.capacity(Succ x)).
Local Abbreviation map_one := (ArithmeticBoundedBlockMapping.map_block 1).
Lemma tower k t (h:cl t):cl(ArithmeticTermTowerBounds.iterate k t).
Proof. unfold BudgetShift.closed,shift_term in *;rewrite ArithmeticTermTowerBounds.iterate_rename,h;reflexivity. Qed.
Lemma proof_closed k t (h:cl t):cl(Padding.proof k t).
Proof. induction k;apply BudgetShift.unary0;assumption. Qed.
Lemma price_closed xs (h:Forall cl xs):cl(SignedRows.price xs).
Proof. apply tower,BudgetShift.seqcode,h. Qed.
Lemma fee k n t (d:cl n)(h:cl t):cl(Padding.price k n t).
Proof.
 induction k;cbn [Padding.price].
 - apply price_closed;repeat constructor;assumption.
 - apply BudgetShift.plus;[exact IHk|apply price_closed].
   repeat constructor;first[assumption|apply proof_closed,h].
Qed.
Local Opaque Padding.depth Site.old_depth.
Local Ltac list_fields := repeat apply Forall_cons; try apply Forall_nil.
Lemma closed_key B:cl(Site.q B).
Proof.
 apply BudgetShift.unary0,BudgetShift.seqcode;list_fields.
 - apply BudgetShift.lit.
 - apply BudgetShift.lit.
 - apply BudgetShift.certificate.
 - apply proof_closed,BudgetShift.lit.
Qed.
Lemma raw_closed:cl Site.raw_width.
Proof. exact(BudgetShift.plus _ _ BudgetShift.raw (BudgetShift.num _)). Qed.
Lemma middle_closed B:cl(Site.middle B).
Proof.
 apply BudgetShift.sum;unfold Site.bills;list_fields.
 - exact BudgetShift.six.
 - exact BudgetShift.labels.
 - exact BudgetShift.passes.
 - apply fee;[reflexivity|apply BudgetShift.lit].
 - apply BudgetShift.qs;list_fields.
   + reflexivity.
   + apply BudgetShift.type_context.
   + apply BudgetShift.grade_context.
   + apply closed_key.
   + apply BudgetShift.lit.
   + apply BudgetShift.lit.
   + apply BudgetShift.num.
 - apply BudgetShift.qs;list_fields;[apply closed_key|apply BudgetShift.lit].
 - apply BudgetShift.certificate.
 - apply BudgetShift.certificate.
 - apply closed_key.
Qed.
Lemma width_shift m:sh(Room.six m)=Room.six(sh m).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Section Tables.
Variable B:nat.
Let W:=Site.raw_width.
Local Lemma cw:sh W=W. Proof. exact raw_closed. Qed.
Local Abbreviation V := Room.six.
Definition matrix m R F H K M:=And(model W R(Succ W))(And(DegreeProgram.table(V m) W R F)
 (And(TypingProgram.model(V m)R(Succ W)H)(And(CertificateLabels.model(V m)K)(And(Rewrite.table(V m)M)(Board.result B m F H K M))))).
Definition traced m R F H K:=BEx(cap(V m))(matrix(sh m)(sh R)(sh F)(sh H)(sh K)(Var 0)).
Definition labelled m R F H:=BEx(cap(V m))(traced(sh m)(sh R)(sh F)(sh H)(Var 0)).
Definition typed m R F:=BEx(cap(V m))(labelled(sh m)(sh R)(sh F)(Var 0)).
Definition passed m R:=BEx(cap(V m))(typed(sh m)(sh R)(Var 0)).
Definition allocated m:=BEx(cap W)(passed(sh m)(Var 0)).
Local Abbreviation ctx:=ArithmeticBoundedQuantifierBlocks.context.
Local Lemma lift_fits G a X m (fund:derives G(Le(Site.middle B)m)):
 derives(X::ctx 1 a G)(Le(Site.middle B)(sh m)).
Proof. pose proof(Complete.lift G a X _ fund)as F;change(derives (X::ctx 1 a G)(Le(sh(Site.middle B))(sh m)))in F;
 rewrite (middle_closed B)in F;exact F. Qed.
Local Lemma lift_table G a X k m R T (h:derives G(Supply.real k(V m)W R T)):
 derives(X::ctx 1 a G)(Supply.real k(V(sh m))W(sh R)(sh T)).
Proof.
 pose proof(Complete.lift G a X _ h)as F;unfold shift_formula in F;rewrite Supply.real_ren in F.
 fold shift_term in F;rewrite width_shift,cw in F;exact F.
Qed.
Local Lemma trace_step G m R F H K (fit:derives G(Le(Site.middle B)m))
 (r:derives G(model W R(Succ W)))(p:derives G(DegreeProgram.table(V m) W R F))
 (t:derives G(TypingProgram.model(V m)R(Succ W)H))(l:derives G(CertificateLabels.model(V m)K)):derives G(traced m R F H K).
Proof.
 pose proof(Rewrite.build G(V m))as tab;rewrite width_shift in tab.
 unfold traced;eapply map_one;[|exact tab].
 pose(h:=Rewrite.table(V(sh m))(Var 0));pose(r':=Complete.lift_raw W cw G (cap(V m)) h R r).
 pose(p':=lift_table G (cap(V m)) h Supply.passes m R F p).
 pose(t':=lift_table G (cap(V m)) h Supply.typing m R H t).
 pose(l':=lift_table G (cap(V m)) h Supply.labels m R K l).
 apply and_intro;[exact r'|apply and_intro;[exact p'|apply and_intro;[exact t'|apply and_intro;[exact l'|apply and_intro;[apply here|]]]]].
 exact(Board.checked _ B _ _ _ _ _ _ (lift_fits _ _ h _ fit)r' p' t' l' (here _ _)).
Qed.
Local Lemma label_step G m R F H (fit:derives G(Le(Site.middle B)m))
 (r:derives G(model W R(Succ W)))(p:derives G(DegreeProgram.table(V m) W R F))
 (t:derives G(TypingProgram.model(V m)R(Succ W)H)): derives G(labelled m R F H).
Proof.
 pose proof(CertificateLabels.build G(V m))as tab;rewrite width_shift in tab.
 unfold labelled;eapply map_one;[|exact tab];apply trace_step;
 [apply lift_fits,fit|eapply Complete.lift_raw;[exact cw|exact r]|
 exact(lift_table G _ _ Supply.passes m R F p)|exact(lift_table G _ _ Supply.typing m R H t)|apply here].
Qed.
Local Lemma six_step G m R F (fit:derives G(Le(Site.middle B)m))
 (r:derives G(model W R(Succ W)))(p:derives G(DegreeProgram.table(V m) W R F)):derives G(typed m R F).
Proof.
 pose proof(TypingProgram.build G(V m)R(Succ W))as tab.
 change(derives G(BEx(cap(V m))(TypingProgram.model(sh(V m))(sh R)(Succ(sh W))(Var 0))))in tab;
 rewrite width_shift,cw in tab.
 unfold typed;eapply map_one;[|exact tab];apply label_step;
 [apply lift_fits,fit|eapply Complete.lift_raw;[exact cw|exact r]|
 exact(lift_table G _ _ Supply.passes m R F p)|apply here].
Qed.
Local Lemma pass_step G m R (fit:derives G(Le(Site.middle B)m))(r:derives G(model W R(Succ W))):derives G(passed m R).
Proof.
 pose proof(DegreeProgram.exists_table G(V m)W R)as tab;rewrite width_shift,cw in tab.
 unfold passed;eapply map_one;[|exact tab];apply six_step;[apply lift_fits,fit|eapply Complete.lift_raw;[exact cw|exact r]|apply here].
Qed.
Theorem at_board G m (fit:derives G(Le(Site.middle B)m)):derives G(allocated m).
Proof.
 pose proof(ArithmeticOriginalModelExistence.exists_model G W(Succ W))as tab.
 change(derives G(BEx(cap W)(model(sh W)(Var 0)(Succ(sh W)))))in tab;rewrite cw in tab.
 unfold allocated;eapply map_one;[|exact tab];apply pass_step;[apply lift_fits,fit|apply here].
Qed.
Definition sentence:=allocated(Site.middle B).
Theorem checked:derives [] sentence.
Proof. apply at_board,ArithmeticOrderDeductions.reflexive. Qed.
End Tables.
Print Assumptions at_board.
Print Assumptions checked.
