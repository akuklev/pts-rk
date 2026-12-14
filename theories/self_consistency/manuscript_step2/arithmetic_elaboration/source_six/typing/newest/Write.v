(** Original rule 6 at Pi (U b) (#0). Both six children use their
    physical tagger outputs. The cut writes the full operand; comparison
    transports that very certificate to the supplied result formation. *)
From Stdlib Require Import List.
From ManuscriptNewestApplication Require Physical SelectedCut RootBudget.
From ManuscriptSourceWrites Require FormationWrite ApplicationBridge ApplicationWrite.
From ManuscriptSourceTyping Require PhysicalWrites Faithful.
From ManuscriptComparisonCases Require CaseContext PairLevel.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerFacts ArithmeticTypedSourceTreeViews ArithmeticScopeViews ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation newest:=(unary TVar(nc 0)).
Local Abbreviation pair:=CertificateLabels.paired.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Section Node.
Variables (G:list formula)(e:nat->term)(tags c d C s T x l:term)(a t:nat->term).
Variable view:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t.
Variables D E ac b cp cq i j r S J Y N B O W R V H L K:term.
Let v:=ApplicationBridge.registers a t D E ac b (U b) newest cp cq i j r.
Let Q:=e 0. Let P:=e 1.
Context (dst:derives G(model W R(Succ W)))(small:derives G(TypingProgram.model S P(Succ Q)J))
 (six:derives G(TypingProgram.model V R(Succ W)H))(saved:derives G(CertificateLabels.model Y N))
 (labels:derives G(CertificateLabels.model L K))
 (qw:derives G(Le Q W))(sw:derives G(Le S W))(yw:derives G(Le Y W))
 (vfit:derives G(Le(PhysicalWrites.width W)V))(lfit:derives G(Le(PhysicalWrites.width W)L))
 (operator:derives G(ApplicationWrite.fn Y N S J v(t 10)))(operand:derives G(ApplicationWrite.arg Y N S J v(t 12)))
 (numbers:derives G(ApplicationWrite.grades Q P v))
 (scope_model:derives G(model B O(Succ B)))(scope_room:derives G(Le(Workspace.price B)W)).
Section OperandScope.
Context (scope:derives G(fact O(Succ B)Scope[a 2;t 11])).
Theorem at_operand (raw:derives G(model Q P(Succ Q))):
 derives G(pair L K V H(a 2)D E(ApplicationWrite.proof v)x l(t 11)j).
Proof.
 pose(cut:=SelectedCut.selected G B O W R(a 2)(t 11)scope_model dst scope_room scope).
 pose(written:=ApplicationWrite.from_cut G Q P S J Y N W R V H L K v(t 10)(t 12)(t 11)
  raw dst small six saved labels qw sw yw vfit lfit operator operand numbers cut).
 exact(ApplicationBridge.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(SelectedNode.full view)(SelectedNode.labels view)written).
Qed.
Theorem at_height h k q ay A' mark g'
 (models:derives G(PairLevel.resources e tags))(frame:derives G(RootBudget.frame e))
 (dom:derives G(Eq(a 4)(U b)))(body:derives G(Eq(a 5)newest))
 (tree:derives G(fact P(Succ Q)Tree[c;tj d C s T]))(parent:derives G(Depth.tree(e 18)(e 19)c h))
 (cap:derives G(Le h(e 8)))(credit:derives G(Depth.tree(e 18)(e 19)q k))(other:derives G(Le k(e 8)))
 (chosen:derives G(Faithful.formed Q P tags d C T ay q A' mark g')):
 derives G(pair L K V H(a 2)D E(ApplicationWrite.proof v)x l A' g').
Proof.
 pose(env:=and_left _ _ _ models). pose(raw:=Resources.original _ _ env).
 pose(child:=Physical.at_node G e tags c d C s T x l a t b h view dom body raw
  (Resources.depth _ _ env)(and_left _ _ _(and_right _ _ _ models))tree parent).
 pose(depth:=two_equal _ _ _ _ _ _ _ _ (fst(CaseContext.fields view))(eq_reflexivity _ _)
  (CaseContext.number _ _ _ _ _ (SelectedNode.premises view))).
 pose(fm:=and_right _ _ _ chosen).
 pose(eq:=RootBudget.compare G e tags(t 8)q h k d C T b ay(a 2)(t 11)(t 12)A' mark j g'
  models frame (and_right _ _ _ child)credit cap other (and_left _ _ _ child)(and_left _ _ _ chosen)depth
  (SelectedNode.tag_rows view 1 _ eq_refl)(and_left _ _ _(and_right _ _ _ fm))
  (and_left _ _ _(and_right _ _ _ numbers))(and_left _ _ _ fm)).
 exact(FormationWrite.at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(and_left _ _ _ eq)(and_right _ _ _ eq)(at_operand raw)).
Qed.
End OperandScope.
Theorem from_original k q ay A' mark g'
 (models:derives G(PairLevel.resources e tags))(frame:derives G(RootBudget.frame e))
 (dom:derives G(Eq(a 4)(U b)))(body:derives G(Eq(a 5)newest))
 (tree:derives G(fact P(Succ Q)Tree[c;tj d C s T]))
 (height_room:derives G(Le(Workspace.price Q)(e 18)))(cap:derives G(Le c(e 8)))
 (scope:derives G(fact O(Succ B)Scope[a 2;x]))
 (credit:derives G(Depth.tree(e 18)(e 19)q k))(other:derives G(Le k(e 8)))
 (chosen:derives G(Faithful.formed Q P tags d C T ay q A' mark g')):
 derives G(And(MeasuredRow.pack Q P(e 18)(e 19)(tj d C T(U b))c)
  (pair L K V H(a 2)D E(ApplicationWrite.proof v)x l A' g')).
Proof.
 pose(env:=and_left _ _ _ models). pose(raw:=Resources.original _ _ env). pose(dim:=Resources.depth _ _ env).
 pose(packed:=Physical.formation G e tags c d C s T x l a t b view dom body raw dim
  (and_left _ _ _(and_right _ _ _ models))height_room tree).
 pose(ht:=Original.from_tree _ _ _ _ _ _ _ raw dim height_room tree).
 pose(app_scope:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ (SelectedNode.full view))scope).
 pose(sc:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode B O(a 2)(t 9)(t 11)scope_model app_scope).
 exact(and_intro _ _ _ packed(at_height (and_right _ _ _ sc)c k q ay A' mark g' models frame dom body tree ht cap credit other chosen)).
Qed.
End Node.
Print Assumptions at_operand.
Print Assumptions at_height.
Print Assumptions from_original.
