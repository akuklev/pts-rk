(** The original result of rule 6 for [Pi X:U_i.#1] at the open
    product [Pi Y:U_k.#1]. Its free index becomes [#2] in the result. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes ArithmeticBinaryConstructors
 ArithmeticTypedSourceApplicationRules ArithmeticCallArguments ArithmeticEquality.
From ManuscriptCompoundWeak Require Converted Example.
From ManuscriptQuotedBinder Require Reference Cut.
From ManuscriptTaggedProduct Require Rule6.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptSourceDecoration Require SourceCut.
From ManuscriptSourceWrites Require ApplicationBridge ApplicationWrite.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation qt := Reference.term_wire.
Local Abbreviation ctx := Reference.ctx_wire.
Local Abbreviation sym := ArithmeticEquality.symmetry.
Local Abbreviation eqt := ArithmeticEquality.transitivity.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.

Section Application.
Context {n}(prefix:Ctx nat n)(wf:SourceCut.E.wf prefix)(i j k:nat).
Let D:=Context.cons prefix(𝓤 j).
Let domain:=@𝓤 nat (S n)(Converted.rank j).
Let u:=@Converted.operand n k.
Let b:=@Converted.family n i.
Let arg:=Converted.operand_proof prefix wf j k.
Let fam:=Converted.family_proof prefix wf i j.
Context {G e H c d C s T x l a t}
 (node:CaseContext.site G e H c d C s T x l SubjectTags.application_case a t).
Record shape := Shape {
 depth:derives G(Eq(a 0)(nc(S n)));
 telescope:derives G(Eq(a 1)(ctx D));
 domain_at:derives G(Eq(a 4)(qt domain));
 family_at:derives G(Eq(a 5)(qt b));
 operand_at:derives G(Eq(a 7)(qt u))
}.

Theorem selected_cut (sh:shape) B j0 X g ds h n1 W R
 (world:Agreement.trace G e H)(fees:Cut.budget arg fam G e)
 (arg_height:derives G(Depth.tree(e 18)(e 19)(t 8)h))(arg_fits:derives G(Le h(e 8)))
 (successor:derives G(Eq ds(nc(S(S n)))))
 (fam_depth:derives G(row(e 0)(e 1)Natural[ds;n1]))
 (body:FormationChoice.selected G e H ds(binary GExtend(a 1)(a 4))(a 5)B j0)
 (out:FormationChoice.selected G e H d C T X g)
 (dst:derives G(raw W R))(raw_fee:derives G(Le(Example.cut_fee b u)W))
 (tag_fee:derives G(Le(Cut.price arg fam)W)):
 derives G(And(row W R Substitute[Zero;t 11;B;X])(Eq j0 g)).
Proof.
 pose(env:=and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world))).
 pose(old:=Resources.original _ _ env).
 pose(op:=Rule6.operand node _ _ _ _ (depth sh)(telescope sh)(operand_at sh)arg_height arg_fits).
 pose(rawcut:=Example.named_cut b u G W R dst raw_fee).
 pose(target:=Rule6.result node W R _ _ _ old dst (operand_at sh)(family_at sh)rawcut).
 pose(fields:=CaseContext.fields node).
 pose(dd:=eqt _ _ _ _ (sym _ _ _(fst fields))(depth sh)).
 pose(cc:=eqt _ _ _ _ (sym _ _ _(fst(snd fields)))(telescope sh)).
 pose(arg_dn:=two_equal _ _ _ _ _ _ _ _ (depth sh)(eq_reflexivity _ _)
    (CaseContext.number _ _ _ _ _(SelectedNode.premises node))).
 pose(body_dn:=two_equal _ _ _ _ _ _ _ _ successor(eq_reflexivity _ _)fam_depth).
 pose(ext:=ArithmeticBinaryConstructors.binary_equal _ GExtend _ _ _ _ (telescope sh)(domain_at sh)).
 pose(body0:=Rule6.select_at _ _ _ _ _ _ _ _ _ _ _ _ body successor ext(family_at sh)(eq_reflexivity _ _)).
 pose(out0:=Rule6.select_at _ _ _ _ _ _ _ _ _ _ _ _ out dd cc target(eq_reflexivity _ _)).
 pose(ids:=Cut.identifies arg fam G e H(t 11)B X j0 g(a 2)n1 world fees arg_dn body_dn op body0 out0).
 pose(rest:=and_right _ _ _ ids). pose(last:=and_right _ _ _ rest).
 apply and_intro;[|exact(and_right _ _ _ last)].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|exact(and_left _ _ _ ids)|
  exact(and_left _ _ _ rest)|exact(and_left _ _ _ last)|exact(Cut.reference arg fam G W R dst tag_fee)].
Qed.
End Application.
Print Assumptions selected_cut.
