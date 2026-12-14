(** Arbitrary represented operand and family at an actual original rule 6.
    Read its original output and write at precisely its two selected wires. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes CodeSubstitution ArithmeticCheckerOperations
 ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors
 ArithmeticCallArguments ArithmeticEquality.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptQuotedBinder Require Reference Cut Endpoint.
From ManuscriptTaggedProduct Require Rule6.
From ManuscriptSourceDecoration Require SourceCut.
From ManuscriptSourceStageTyping Require ApplicationPair.
From ManuscriptSourceWrites Require ApplicationBridge ApplicationWrite.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticEquations Require AgreementLiteralValues.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation qt:=Reference.term_wire.
Local Abbreviation ctx:=Reference.ctx_wire.
Local Abbreviation sym:=ArithmeticEquality.symmetry.
Local Abbreviation eqt:=ArithmeticEquality.transitivity.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Section Physical.
Context {n Gamma u dom b j0}
 (arg:@SourceCut.E.typ n Gamma u dom)(family:SourceCut.E.typ(Context.cons Gamma dom)b(𝓤 j0)).
Context {G e tags c d C s T x l a t}
 (node:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t).
Record shape := Shape {
 depth:derives G(Eq(a 0)(nc n));
 telescope:derives G(Eq(a 1)(ctx Gamma));
 domain_at:derives G(Eq(a 4)(qt dom));
 family_at:derives G(Eq(a 5)(qt b));
 operand_at:derives G(Eq(a 7)(qt u))
}.

Lemma raw_result (sh:shape)(old:derives G(model(e 0)(e 1)(Succ(e 0)))):
 derives G(Eq T(qt(Syntax.subst b u))).
Proof.
 pose(facts:=ApplicationPair.inspect _ _ _ _(SelectedNode.premises node)).
 pose(edge:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ facts)))).
 pose(aligned:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)(operand_at sh)(family_at sh)(eq_reflexivity _ _)edge).
 assert(value:CodeSubstitution.raw_replace (ArithmeticCheckerOperations.replacement 0(encode_term u))
    (encode_term b)=Some(encode_term(Syntax.subst b u))).
 { rewrite(ArithmeticCheckerOperations.replace_agreement _ _ _(ArithmeticCheckerOperations.replacement_zero _)).
   apply CodeSubstitution.raw_subst_encode. }
 pose(result:=AgreementLiteralValues.substitute_value _ b _ u 0 _ value G _ _ (a 8)old aligned).
 exact(eqt _ _ _ _ (sym _ _ _(snd(snd(snd(CaseContext.fields node)))))result).
Qed.

Theorem from_site (sh:shape) D E ac bc A B cp cq i j r X g ds h n1 S J Y N W R V H L K
 (v:=ApplicationBridge.registers a t D E ac bc A B cp cq i j r)
 (world:Agreement.trace G e tags)(fees:Cut.budget arg family G e)
 (arg_height:derives G(Depth.tree(e 18)(e 19)(t 8)h))(arg_fits:derives G(Le h(e 8)))
 (successor:derives G(Eq ds(nc(Datatypes.S n))))(fam_depth:derives G(row(e 0)(e 1)Natural[ds;n1]))
 (body:FormationChoice.selected G e tags ds(binary GExtend(a 1)(a 4))(a 5)B j)
 (out:FormationChoice.selected G e tags d C T X g)
 (dst:derives G(model W R(Succ W)))(small:derives G(TypingProgram.model S(e 1)(Succ(e 0))J))
 (six:derives G(TypingProgram.model V R(Succ W)H))(saved:derives G(CertificateLabels.model Y N))
 (labels:derives G(CertificateLabels.model L K))
 (qw:derives G(Le(e 0)W))(sw:derives G(Le S W))(yw:derives G(Le Y W))
 (vf:derives G(Le(PhysicalWrites.width W)V))(lf:derives G(Le(PhysicalWrites.width W)L))
 (room:derives G(Le(ArithmeticTermTowerBounds.iterate 153 S)W))
 (operator:derives G(ApplicationWrite.fn Y N S J v(t 10)))
 (operand:derives G(ApplicationWrite.arg Y N S J v(t 12)))
 (grades:derives G(ApplicationWrite.grades(e 0)(e 1)v)):
 derives G(And(ApplicationWrite.cut W R v X)
   (CertificateLabels.paired L K V H(a 2)D E(ApplicationWrite.proof v)x l X g)).
Proof.
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(op:=Rule6.operand node _ _ _ _ (depth sh)(telescope sh)(operand_at sh)arg_height arg_fits).
 pose(fields:=CaseContext.fields node).
 pose(dd:=eqt _ _ _ _ (sym _ _ _(fst fields))(depth sh)).
 pose(cc:=eqt _ _ _ _ (sym _ _ _(fst(snd fields)))(telescope sh)).
 pose(arg_dn:=two_equal _ _ _ _ _ _ _ _ (depth sh)(eq_reflexivity _ _)
    (CaseContext.number _ _ _ _ _(SelectedNode.premises node))).
 pose(body_dn:=two_equal _ _ _ _ _ _ _ _ successor(eq_reflexivity _ _)fam_depth).
 pose(ext:=ArithmeticBinaryConstructors.binary_equal _ GExtend _ _ _ _ (telescope sh)(domain_at sh)).
 pose(body0:=Rule6.select_at _ _ _ _ _ _ _ _ _ _ _ _ body successor ext(family_at sh)(eq_reflexivity _ _)).
 pose(out0:=Rule6.select_at _ _ _ _ _ _ _ _ _ _ _ _ out dd cc(raw_result sh raw)(eq_reflexivity _ _)).
 pose(result:=ManuscriptQuotedBinder.Endpoint.from_children arg family G e tags v(t 10)(t 12)g X(a 2)n1 S J Y N W R V H L K
    world fees arg_dn body_dn op body0 out0 dst small six saved labels qw sw yw vf lf room operator operand grades).
 apply and_intro;[exact(and_left _ _ _ result)|].
 exact(ApplicationBridge.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (SelectedNode.full node)(SelectedNode.labels node)(and_right _ _ _ result)).
Qed.
End Physical.
Print Assumptions raw_result.
Print Assumptions from_site.
