(** Write an original application whose codomain ignores the deleted binder.
    The original outside formation and its selected full wire can have
    arbitrary size. Only the two measured heights price their comparison. *)
From Stdlib Require Import List.
From ManuscriptShiftedApplication Require Cut.
From ManuscriptNewestApplication Require RootBudget.
From ManuscriptSourceWrites Require FormationWrite ApplicationBridge ApplicationWrite.
From ManuscriptSourceTyping Require PhysicalWrites Faithful.
From ManuscriptComparisonCases Require CaseContext PairLevel.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags TagPackets.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptUntaggedEquality Require StagePrices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticSourceModelWitnesses ArithmeticAdditionOrder
 ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticNaturalFunctionality
 ArithmeticFactTransport ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pair:=CertificateLabels.paired.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Lemma formed_ren Q P tags d C T b p X l g f:
 rename_formula f(Faithful.formed Q P tags d C T b p X l g)=
 Faithful.formed(rn f Q)(rn f P)(rn f tags)(rn f d)(rn f C)(rn f T)(rn f b)(rn f p)(rn f X)(rn f l)(rn f g).
Proof.
 unfold Faithful.formed;cbn[rename_formula];rewrite !fact_rename,TagPackets.formula_ren;cbn[map];
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename;reflexivity.
Qed.
Section App.
Variables (G:list formula)(e:nat->term)(tags c d C s T x l:term)(a t:nat->term).
Variable view:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t.
Variables D E ac bc A B cp cq i j r S J Y N W R V H L K:term.
Let v:=ApplicationBridge.registers a t D E ac bc A B cp cq i j r.
Let Q:=e 0. Let P:=e 1.
Context (dst:derives G(model W R(Succ W)))(small:derives G(TypingProgram.model S P(Succ Q)J))
 (six:derives G(TypingProgram.model V R(Succ W)H))(saved:derives G(CertificateLabels.model Y N))
 (labels:derives G(CertificateLabels.model L K))
 (qw:derives G(Le Q W))(sw:derives G(Le S W))(yw:derives G(Le Y W))
 (vfit:derives G(Le(PhysicalWrites.width W)V))(lfit:derives G(Le(PhysicalWrites.width W)L))
 (operator:derives G(ApplicationWrite.fn Y N S J v(t 10)))(operand:derives G(ApplicationWrite.arg Y N S J v(t 12)))
 (numbers:derives G(ApplicationWrite.grades Q P v)).
Variables M F U Z X:term.
Context (scopes:derives G(model M F(Succ M)))(bank:derives G(model U Z(Succ U)))
 (room:derives G(Le(ArithmeticTermTowerBounds.iterate StagePrices.raw M)W))
 (subject_scope:derives G(row M F Scope[a 2;x]))
 (product_scope:derives G(row M F Scope[a 2;TypingProgram.prod ac bc A B])).
Section Raised.
Context (raised:derives G(row U Z Shift[Zero;X;B])).
Theorem outside (raw:derives G(model Q P(Succ Q))):derives G(pair L K V H(a 2)D E(ApplicationWrite.proof v)x l X j).
Proof.
 pose(scope:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ (SelectedNode.full view))subject_scope).
 pose(args:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode M F(a 2)(t 9)(t 11)scopes scope).
 pose(parts:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.PiNode M F(a 2)_ B scopes product_scope).
 pose(cut:=Cut.full _ _ _ _ _ _ _ _ _ _ _ scopes bank dst room(and_right _ _ _ args)(and_right _ _ _ parts)raised).
 pose(written:=ApplicationWrite.from_cut G Q P S J Y N W R V H L K v(t 10)(t 12)X
  raw dst small six saved labels qw sw yw vfit lfit operator operand numbers cut).
 exact(ApplicationBridge.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(SelectedNode.full view)(SelectedNode.labels view)written).
Qed.

Theorem from_outside B0 O0 outside_type p mark g
 (raw:derives G(model Q P(Succ Q)))(shift_bank:derives G(model B0 O0(Succ B0)))
 (original:derives G(row B0 O0 Shift[Zero;outside_type;a 5]))
 (first:derives G(Faithful.formed Q P tags d C outside_type bc p X mark g)):
 derives G(And(Faithful.formed Q P tags d C T bc p X mark g)
  (pair L K V H(a 2)D E(ApplicationWrite.proof v)x l X g)).
Proof.
 pose(identity:=Cut.original G e tags c d C s T x l a t outside_type B0 O0 view raw shift_bank original).
 pose(selected:=Cut.formation G Q P tags d C outside_type T bc p X mark g identity first).
 pose(grade:=ArithmeticNaturalFunctionality.natural_unique G Q P bc j g raw
  (and_left _ _ _(and_right _ _ _ numbers))(and_left _ _ _(and_right _ _ _ first))).
 exact(and_intro _ _ _ selected(FormationWrite.at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)grade(outside raw))).
Qed.

Theorem from_root B0 O0 outside_type p hx mark g q hy ay A' mark' g'
 (models:derives G(PairLevel.resources e tags))(frame:derives G(RootBudget.frame e))
 (shift_bank:derives G(model B0 O0(Succ B0)))(original:derives G(row B0 O0 Shift[Zero;outside_type;a 5]))
 (left:derives G(Depth.tree(e 18)(e 19)p hx))(right:derives G(Depth.tree(e 18)(e 19)q hy))
 (lo:derives G(Le hx(e 8)))(hi:derives G(Le hy(e 8)))
 (first:derives G(Faithful.formed Q P tags d C outside_type bc p X mark g))
 (chosen:derives G(Faithful.formed Q P tags d C T ay q A' mark' g')):
 derives G(pair L K V H(a 2)D E(ApplicationWrite.proof v)x l A' g').
Proof.
 pose(env:=and_left _ _ _ models). pose(raw:=Resources.original _ _ env).
 pose(closure:=from_outside B0 O0 outside_type p mark g raw shift_bank original first).
 pose(selected:=and_left _ _ _ closure). pose(written:=and_right _ _ _ closure).
 pose(depth:=two_equal _ _ _ _ _ _ _ _ (fst(CaseContext.fields view))(eq_reflexivity _ _)
  (CaseContext.number _ _ _ _ _ (SelectedNode.premises view))).
 assert(span:derives G(Le(Conversion.index e(Add hx hy))(e 11)))by
  exact(PhaseDigit.comparison_fits _ _ _ _ _ _ _ _ _ _ _ _ _ (Add hx hy)frame(ArithmeticAdditionOrder.monotone _ _ _ _ _ lo hi)).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ (Resources.tower _ _ env)span);intros I f z m paid digit.
 rewrite Conversion.index_ren in digit.
 pose proof(m _ models)as md;rewrite PairLevel.resources_ren in md.
 pose proof(m _ span)as extent;cbn[rename_formula]in extent;rewrite Conversion.index_ren in extent.
 pose proof(m _ left)as hp;pose proof(m _ right)as hq;unfold Depth.tree in hp,hq;rewrite DepthView.row_ren in hp,hq.
 pose proof(m _ selected)as fm;pose proof(m _ chosen)as ch;rewrite formed_ren in fm,ch.
 pose proof(m _ depth)as n;rewrite fact_rename in n.
 pose proof(m _ written)as out;rewrite ApplicationWrite.paired_ren in out|-*.
 exact(FormationWrite.at_formation I(act f e)(rn f tags)(rn f hx)(rn f hy)z(rn f d)(rn f C)(rn f T)(rn f bc)(rn f ay)
  (rn f p)(rn f q)(rn f X)(rn f mark)(rn f A')(rn f mark')(rn f g)(rn f g')(rn f(a 2))(rn f L)(rn f K)(rn f V)(rn f H)
  (rn f D)(rn f E)(rn f(ApplicationWrite.proof v))(rn f x)(rn f l)md extent paid digit hp hq n fm ch out).
Qed.
End Raised.
Theorem from_provenance outside_type p hx mark g q hy ay A' mark' g'
 (models:derives G(PairLevel.resources e tags))(frame:derives G(RootBudget.frame e))
 (left:derives G(Depth.tree(e 18)(e 19)p hx))(right:derives G(Depth.tree(e 18)(e 19)q hy))
 (lo:derives G(Le hx(e 8)))(hi:derives G(Le hy(e 8)))
 (source:derives G(Cut.provenance Q P tags d C outside_type bc p X mark g U Z(a 5)B))
 (chosen:derives G(Faithful.formed Q P tags d C T ay q A' mark' g')):
 derives G(pair L K V H(a 2)D E(ApplicationWrite.proof v)x l A' g').
Proof.
 pose(rows:=and_right _ _ _ source).
 exact(from_root (and_right _ _ _ rows) U Z outside_type p hx mark g q hy ay A' mark' g' models frame bank
  (and_left _ _ _ rows)left right lo hi (and_left _ _ _ source)chosen).
Qed.
End App.
Print Assumptions from_outside.
Print Assumptions from_root.
Print Assumptions from_provenance.
