(** Direct consumer check against the live observer, kept outside the syntax
    library to allow the observer itself to depend on the writers. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump.
From ManuscriptFullCutSyntax Require Bank Nodes Endpoint Observed Tip.
From ManuscriptFullCutObserver Require Schema Children Case Binder.
From ManuscriptFundedSource Require Fees.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutPlan.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptShiftNodes Require Node.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts SubjectTags.
Local Abbreviation rn:=rename_term.
Theorem binders G e v op a b ps qs k full marks u n x xm y ym
 (binder:{op=product_case}+{op=lambda_case})(D:Case.facts G e op a b ps qs)(fees:derives G(Fees.conditions e))
 (p:Children.input G e a k full marks u n)
 (left:derives G(Schema.tag e true(Node.key op a ps)x xm))(right:derives G(Schema.tag e false(Node.key op b qs)y ym))
 (old:CutPlan.source_children G e v ps(RuleGraph.kids(TaggedReplay.instruction op)a))
 (ports:Binder.ports G e v op a ps b):
 derives G(Schema.cut e k u x y).
Proof.
 pose(rr:=Binder.ranks G e v op a ps b binder(Case.dst D)old ports).
 assert(ranks:Nodes.ranks G op a b)by(destruct binder as [->| ->];[exact rr|exact tt]).
 eapply(Tip.binder G e(a 0)n k full marks u _ (Case.tabs D)fees(Case.src D)(Case.dst D)(Case.tree D)
  (Children.base p)(Children.level p)(Children.donor p)(Children.lifted p)).
 intros J f m next same;unfold Schema.cut;rewrite fact_rename.
 pose(d:=Case.move _ _ _ _ _ _ _ _ _ m D).
 pose(child:=Children.input_move _ _ _ _ _ _ _ _ _ _ m p).
 eapply(Case.write J(act f e)op(act f a)(act f b)(map(rn f)ps)(map(rn f)qs)(rn f k)(rn f full)(rn f marks)
 (rn f u)next(rn f n)(rn f x)(rn f xm)(rn f y)(rn f ym)d child).
 - exact(Observed.row_move _ _ _ _ _ _ _ _ _ _ m left).
 - exact(Observed.row_move _ _ _ _ _ _ _ _ _ _ m right).
 - exact(Observed.rank_move _ _ _ _ _ _ m ranks).
 - destruct binder as [->| ->];exact same.
Qed.
Theorem survivor G e a b ps qs k full marks u n x xm y ym
 (D:Case.facts G e variable_case a b ps qs)(p:Children.input G e a k full marks u n)
 (left:derives G(Schema.tag e true(Node.key variable_case a ps)x xm))
 (right:derives G(Schema.tag e false(Node.key variable_case b qs)y ym))
 (index:derives G(ArithmeticIndexBump.bump k(b 5)(a 5))):derives G(Schema.cut e k u x y).
Proof. exact(Case.write _ _ variable_case _ _ _ _ _ _ _ _ Zero _ _ _ _ _ D p left right tt index). Qed.
Theorem sort G e a b ps qs k full marks u n x xm y ym bare
 (D:Case.facts G e sort_case a b ps qs)(p:Children.input G e a k full marks u n)
 (left:derives G(Schema.tag e true(Node.key sort_case a ps)x xm))
 (right:derives G(Schema.tag e false(Node.key sort_case b qs)y ym))
 (physical:derives G(Bank.cut(e 5)(e 6)k bare
   (unary StructuralCodes.TSort(a 4))(unary StructuralCodes.TSort(b 4)))):
 derives G(Schema.cut e k u x y).
Proof.
 eapply(Case.write _ _ sort_case _ _ _ _ _ _ _ _ Zero _ _ _ _ _ D p left right).
 - exact(Endpoint.sort_rank _ _ _ _ _ _ _ (Case.dst D)physical).
 - exact tt.
Qed.
Theorem application_conversion G e op a b ps qs k full marks u n x xm y ym
 (kind:{op=application_case}+{op=conversion_case})
 (D:Case.facts G e op a b ps qs)(p:Children.input G e a k full marks u n)
 (left:derives G(Schema.tag e true(Node.key op a ps)x xm))
 (right:derives G(Schema.tag e false(Node.key op b qs)y ym)):
 derives G(Schema.cut e k u x y).
Proof.
 eapply(Case.write _ _ op _ _ _ _ _ _ _ _ Zero _ _ _ _ _ D p left right);
 destruct kind as [->| ->];exact tt.
Qed.
Print Assumptions binders.
Print Assumptions survivor.
Print Assumptions sort.
Print Assumptions application_conversion.
