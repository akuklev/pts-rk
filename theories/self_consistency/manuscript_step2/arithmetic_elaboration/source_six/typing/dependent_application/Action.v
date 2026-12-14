(** B = (shift F) #0. Substituting any operand yields F applied to
    exactly that operand, in both original syntax and full tagged syntax. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require Newest.
From ManuscriptUntaggedEquality Require ErasedCut StagePrices.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticSubstitutionNodeView ArithmeticShiftCancellation
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors
 ArithmeticExistingRawSubstitution ArithmeticFactTransport ArithmeticCallCongruence ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation ap:=(binary TApp).
Definition body f:=ap f(unary TVar(nc 0)).
Lemma body_ren f g:rename_term g(body f)=body(rename_term g f).
Proof. unfold body;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Theorem value G B O W R f f' u y (bank:derives G(model B O(Succ B)))(raw:derives G(model W R(Succ W)))
 (shift:derives G(row B O Shift[Zero;f;f']))(cut:derives G(row W R Substitute[Zero;u;body f';y])):
 derives G(Eq y(ap f u)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticSubstitutionNodeView.node_view G AppNode W R Zero u f' _ y raw cut)].
 unfold ArithmeticQuantifierBlocks.raise;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G W A);pose(E:=here C A)end.
 pose proof(m _ raw)as M;pose proof(m _ bank)as S0;rewrite model_rename in M,S0.
 pose proof(m _ shift)as H;rewrite fact_rename in H.
 pose(link:=and_left _ _ _(and_right _ _ _ E)). pose(kids:=and_right _ _ _(and_right _ _ _ E)).
 pose(el:=ArithmeticShiftCancellation.cross_model _ _ _ _ _ _ _ _ _ _ S0 M H(and_left _ _ _ kids)).
 pose(er:=Newest.selected _ _ _ _ _ M(and_right _ _ _ kids)).
 eapply ArithmeticEquality.transitivity;[exact(and_left _ _ _ E)|]. apply ArithmeticBinaryConstructors.binary_equal;
 [exact el|exact(ArithmeticEquality.transitivity _ _ _ _ er(symmetry _ _ _ link))].
Qed.
Theorem full G M F U Z W R n u a a'
 (scopes:derives G(model M F(Succ M)))(bank:derives G(model U Z(Succ U)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(ArithmeticTermTowerBounds.iterate StagePrices.raw M)W))
 (arg:derives G(row M F Scope[n;u]))(family:derives G(row M F Scope[Succ n;body a']))
 (shift:derives G(row U Z Shift[Zero;a;a'])):
 derives G(row W R Substitute[Zero;u;body a';ap a u]).
Proof.
 pose(total:=ArithmeticExistingRawSubstitution.construct G M F W R n Zero u(body a')scopes dst
  (transitive _ _ _ _ (ErasedCut.target_fits G M M(reflexive _ _))room)arg family(zero _ _)).
 eapply ex_elim;[exact total|].
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(sub:=and_right _ _ _(here C A))end.
 pose proof(m _ bank)as H;pose proof(m _ dst)as D;rewrite model_rename in H,D.
 pose proof(m _ shift)as sh;rewrite fact_rename in sh.
 unfold shift_term in sub;rewrite body_ren in sub.
 pose(eq:=value _ _ _ _ _ _ _ _ _ H D sh sub).
 unfold shift_formula;rewrite fact_rename;cbn[map];rewrite body_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply ArithmeticFactTransport.transport;[|exact sub];repeat split;first[exact eq|apply eq_reflexivity|exact tt].
Qed.
Print Assumptions value.
Print Assumptions full.
