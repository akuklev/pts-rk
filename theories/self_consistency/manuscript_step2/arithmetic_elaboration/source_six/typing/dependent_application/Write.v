(** Install the parent at the exact classifier selected by the new
    family-application formation. The original and full substitutions
    are computed in independently supplied original checkers. *)
From Stdlib Require Import List.
From ManuscriptDependentApplication Require Source Action Family.
From ManuscriptSourceWrites Require ApplicationBridge ApplicationWrite.
From ManuscriptSourceTyping Require PhysicalWrites Faithful.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptUntaggedEquality Require StagePrices.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation ap:=(binary TApp).
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.

Section Parent.
Variables (G:list formula)(e:nat->term)(tags c d C s T x l:term)(a t:nat->term).
Variables D E ac bc A FF FF' cp cq i j r S J Y N W R V H L K:term.
Let v:=ApplicationBridge.registers a t D E ac bc A (Action.body FF') cp cq i j r.
Let Q:=e 0. Let P:=e 1.
Variables F F' hf C0 pf h base U0 Z M O U Z':term.
Let p:=Family.proof(Source.regs a t C0 F bc pf h).
Definition packet:=And(Faithful.formed Q P tags d C T bc p (ap FF(t 11))(ap hf(t 12)) j)
 (And(Depth.tree(e 18)(e 19)p h)
  (CertificateLabels.paired L K V H(a 2)D E(ApplicationWrite.proof v)x l(ap FF(t 11))j)).
Record receiver:=services{
 raw:derives G(model Q P(Succ Q)); dest:derives G(model W R(Succ W));
 old_six:derives G(TypingProgram.model S P(Succ Q)J); six:derives G(TypingProgram.model V R(Succ W)H);
 old_marks:derives G(CertificateLabels.model Y N); marks:derives G(CertificateLabels.model L K);
 rw:derives G(Le Q W); sw:derives G(Le S W); yw:derives G(Le Y W);
 six_room:derives G(Le(PhysicalWrites.width W)V); mark_room:derives G(Le(PhysicalWrites.width W)L);
 numbers:derives G(ApplicationWrite.grades Q P v);
 scopes:derives G(model M O(Succ M)); bank:derives G(model U Z'(Succ U));
 sub_room:derives G(Le(ArithmeticTermTowerBounds.iterate StagePrices.raw M)W);
 subject_scope:derives G(row M O Scope[a 2;x]);
 product_scope:derives G(row M O Scope[a 2;TypingProgram.prod ac bc A(Action.body FF')]);
 full_shift:derives G(row U Z' Shift[Zero;FF;FF'])
}.
Theorem from_children (view:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t)
 (src:Source.data G e tags c a t F F' FF hf C0 bc pf h base j U0 Z)
 (service:receiver)(operator:derives G(ApplicationWrite.fn Y N S J v(t 10)))
 (operand:derives G(ApplicationWrite.arg Y N S J v(t 12))):derives G packet.
Proof.
 destruct service as [md dst old_six six old_marks marks rw sw yw vf lf gr scopes bank room ss ps shift].
 pose(fm:=Source.formation G e tags c d C s T x l a t view F F' FF hf C0 bc pf h base j U0 Z src).
 pose(scope:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ (SelectedNode.full view))ss).
 pose(args:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode M O(a 2)(t 9)(t 11)scopes scope).
 pose(parts:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.PiNode M O(a 2)_ (Action.body FF') scopes ps).
 pose(cut:=Action.full _ _ _ _ _ _ _ _ _ _ _ scopes bank dst room(and_right _ _ _ args)(and_right _ _ _ parts)shift).
 pose(post:=ApplicationWrite.from_cut G Q P S J Y N W R V H L K v(t 10)(t 12)(ap FF(t 11))
  md dst old_six six old_marks marks rw sw yw vf lf operator operand gr cut).
 exact(and_intro _ _ _ (and_left _ _ _ fm)(and_intro _ _ _ (and_right _ _ _ fm)
   (ApplicationBridge.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.full view)(SelectedNode.labels view)post))).
Qed.
End Parent.
Print Assumptions from_children.
