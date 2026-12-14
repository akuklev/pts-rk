(** Write the two physical children. The converted operator pays for a
    single actual beta edge between its erased classifiers. The operand
    is a physical abstraction; its degree follows from its domain grade. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceTyping Require PhysicalWrites FormationSites.
From ManuscriptSourceWrites Require ApplicationBridge.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From PTSrk.SelfConsistency Require Import ArithmeticMaximumFunctionality ArithmeticSuccessorDeductions
 ArithmeticHornProofs ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pair:=CertificateLabels.paired.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.params {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Ltac get H:=first[exact(and_left _ _ _ H)|let next:=constr:(and_right _ _ _ H)in get next].
Lemma grades G Q R a (F:derives G(FormationSites.premises Q R ArithmeticCheckerRules.rule_lambda a)):
 derives G(And(row Q R Natural[a 7;a 9])(row Q R Natural[a 8;a 10])).
Proof.
 unfold FormationSites.premises in F;
 cbn [ArithmeticCheckerRules.rule_lambda ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in F;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map] in F;
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in F.
 apply and_intro;get F.
Qed.
Definition beta_proof A b u:=unary EReduce(SignedRows.contraction A b u).
Definition converted old T pre A b u:=TypingProgram.node CConversion[old;T;pre;beta_proof A b u].
Definition abstraction(t:nat->term) B pb:=TypingProgram.node CAbstraction[t 6;t 7;t 11;t 13;B;pb].
Definition lambda_type(t:nat->term) B:=TypingProgram.prod(t 6)(t 7)(t 11)B.

Section Children.
Variables (G:list formula)(e:nat->term)(tags p d C sub T x l:term)(a t:nat->term).
Variables S J Y N n D E base:term.
Let Q:=e 0. Let R:=e 1.
Context (md:derives G(TypingProgram.model S R(Succ Q)J))(labels:derives G(CertificateLabels.model Y N)).
Context (fit:derives G(Le(PhysicalWrites.width base)S))(mfit:derives G(Le(PhysicalWrites.width base)Y)).
Section Conversion.
Variables old target pre g A b u er:term.
Let step:=beta_proof A b u.
Let regs:=fun i=>nth i[n;D;E;old;target;pre;step;t 9;g;SignedRows.redex A b u;er]Zero.
Record beta_data:=beta_inputs{
 before:derives G(pair Y N S J n D E pre(t 9)(t 10)old g);
 erase_before:derives G(SignedRows.er S J n old(SignedRows.redex A b u)); erase_after:derives G(SignedRows.er S J n target er);
 domain_scope:derives G(row Q R Scope[n;A]); body_scope:derives G(row Q R Scope[Succ n;b]); operand_scope:derives G(row Q R Scope[n;u]);
 reduction:derives G(row Q R Substitute[Zero;u;b;er]); beta_room:derives G(Le(SignedRows.beta_cost n A b u er)S);
 conv_regs:Workspace.small G regs base; forwarded_label:derives G(Le(t 10)base)
}.
Theorem operator (view:CaseContext.site G e tags p d C sub T x l SubjectTags.conversion_case a t)(w:beta_data):
 derives G(And(row Q R Tree[t 8;ej(a 0)(a 1)(a 5)(a 6)(unary TSort(a 7))])
  (pair Y N S J n D E(converted old target pre A b u)x l target g)).
Proof.
 destruct w as [before eb ea sa sb su cut cost bounds lf].
 pose(eq:=SignedRows.beta G S R(Succ Q)J n A b u er md sa sb su cut cost).
 pose(written:=PhysicalWrites.write G base Q R S J Y N SubjectTags.conversion_case regs(t 10)Zero
  md labels fit mfit bounds lf(zero _ _)
  (and_intro _ _ _ (and_left _ _ _ before)(and_intro _ _ _ eb(and_intro _ _ _ ea(and_intro _ _ _ eq(eq_reflexivity _ _)))))
  (eq_reflexivity _ _)(and_intro _ _ _ (and_right _ _ _ before)(eq_reflexivity _ _))).
 exact(and_intro _ _ _ (SelectedNode.children view 1 ltac:(cbn;lia))
  (ApplicationBridge.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.full view)(SelectedNode.labels view)written)).
Qed.
End Conversion.
Section Lambda.
Variables B pb i:term.
Let regs:=fun k=>nth k[n;D;E;t 6;t 7;t 11;t 13;B;pb;a 9;a 10;i]Zero.
Record lambda_data:=lambda_inputs{
 body:derives G(pair Y N S J(Succ n)(TypingProgram.extend D(t 11))(TypingProgram.extend E(a 9))pb(t 13)(t 14)B(a 10));
 maximum:derives G(row Q R Maximum[Succ(a 9);a 10;i]);
 positive:derives G(Le(Succ Zero)(a 9)); lam_regs:Workspace.small G regs base; body_label:derives G(Le(t 14)base)
}.
Theorem operand (raw:derives G(model Q R(Succ Q)))(view:CaseContext.site G e tags p d C sub T x l SubjectTags.lambda_case a t)
 (w:lambda_data):derives G(And(Le(Succ(Succ Zero))i)(pair Y N S J n D E(abstraction t B pb)x l(lambda_type t B)i)).
Proof.
 destruct w as [body mx pos bounds lf].
 pose(nums:=grades _ _ _ _ (SelectedNode.premises view)).
 pose(g1:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ (SelectedNode.params view 5 ltac:(cbn;lia)))(eq_reflexivity _ _)(and_left _ _ _ nums)).
 pose(g2:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ (SelectedNode.params view 6 ltac:(cbn;lia)))(eq_reflexivity _ _)(and_right _ _ _ nums)).
 pose(written:=PhysicalWrites.write G base Q R S J Y N SubjectTags.lambda_case regs(t 14)Zero md labels fit mfit bounds lf(zero _ _)
  (and_intro _ _ _ (and_left _ _ _ body)(eq_reflexivity _ _))
  (and_intro _ _ _ g1(and_intro _ _ _ g2(and_intro _ _ _ mx(eq_reflexivity _ _))))
  (and_intro _ _ _ (and_right _ _ _ body)(eq_reflexivity _ _))).
 pose(rank:=and_left _ _ _ (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ raw mx)).
 exact(and_intro _ _ _ (transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ pos)rank)
  (ApplicationBridge.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.full view)(SelectedNode.labels view)written)).
Qed.
End Lambda.
End Children.
Print Assumptions operator.
Print Assumptions operand.
