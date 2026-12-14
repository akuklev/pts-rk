(** Cancel the selected original rule's own substitution. For the full
    wires construct the substitution in the six checker's raw receiver. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require ApplicationPair.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptUntaggedEquality Require ErasedCut StagePrices.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticShiftCancellation ArithmeticExistingRawSubstitution
 ArithmeticRawSubstitutionModelSyntax ArithmeticFactTransport ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation sh W R k t u:=(row W R Shift[k;t;u]).
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Theorem original G e tags c d C s T x l a t X B O
 (view:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t)
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(bank:derives G(model B O(Succ B)))
 (shift:derives G(sh B O Zero X(a 5))):derives G(Eq T X).
Proof.
 pose(F:=ApplicationPair.inspect _ _ _ _ (SelectedNode.premises view)).
 pose(cut:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F)))).
 destruct(CaseContext.fields view)as [_ [_ [_ result]]].
 exact(ArithmeticEquality.transitivity _ _ _ _ (symmetry _ _ _ result)
  (ArithmeticShiftCancellation.cross_model _ _ _ _ _ _ _ _ _ _ bank raw shift cut)).
Qed.
Theorem full G B O Q P W R n u A A' (scope_model:derives G(model B O(Succ B)))
 (bank:derives G(model Q P(Succ Q)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(ArithmeticTermTowerBounds.iterate StagePrices.raw B)W))
 (operand:derives G(row B O Scope[n;u]))(body:derives G(row B O Scope[Succ n;A']))
 (shift:derives G(sh Q P Zero A A')):derives G(row W R Substitute[Zero;u;A';A]).
Proof.
 pose(total:=ArithmeticExistingRawSubstitution.construct G B O W R n Zero u A' scope_model dst
  (transitive _ _ _ _ (ErasedCut.target_fits G B B(reflexive _ _))room)operand body(zero _ _)).
 eapply ex_elim;[exact total|].
 match goal with |-derives (?F::?Ctx) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);
  pose(written:=and_right _ _ _(here Ctx F))end.
 pose proof(m _ bank)as M;pose proof(m _ dst)as D;rewrite model_rename in M,D.
 pose proof(m _ shift)as H;rewrite fact_rename in H.
 pose(eq:=ArithmeticShiftCancellation.cross_model _ _ _ _ _ _ _ _ _ _ M D H written).
 unfold shift_formula;rewrite fact_rename.
 eapply ArithmeticFactTransport.transport;[|exact written].
 repeat split;first[exact eq|apply eq_reflexivity|exact tt].
Qed.
Theorem formation G Q R tags d C X T b p A h g
 (same:derives G(Eq T X))(F:derives G(Faithful.formed Q R tags d C X b p A h g)):
 derives G(Faithful.formed Q R tags d C T b p A h g).
Proof.
 apply and_intro;[|exact(and_right _ _ _ F)].
 exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
  (ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _
    (eq_reflexivity _ _)(eq_reflexivity _ _)(symmetry _ _ _ same)(eq_reflexivity _ _))(and_left _ _ _ F)).
Qed.
Print Assumptions original.
Print Assumptions full.

(** On a selected weakening the two shifts and the downstairs formation
    share the identical full wire. *)
Definition provenance Q P tags d C outside level p X mark grade U Z family body:=
 And(Faithful.formed Q P tags d C outside level p X mark grade)
 (And(row U Z Shift[Zero;outside;family])(row U Z Shift[Zero;X;body])).
