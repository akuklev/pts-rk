(** Reuse the formation stored in the actual parent query at a proper
    registered child with the same classifier. The grades are decoded
    from the query. The two physical depths may differ. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
  EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram
  ArithmeticDevelopedFiringOrigin ArithmeticDevelopedRegisteredChildren
  ArithmeticCallArguments ArithmeticFactTransport ArithmeticRankedLookupInterfaces ArithmeticSelectedStampWitness
  ArithmeticFusedSelectedQuery ArithmeticFusedSelectedIndexedLookup ArithmeticDevelopedIssuedSource
  ArithmeticDevelopedRegionalChildQuery ArithmeticDevelopedRegionalFiring ArithmeticDevelopedSourcePolicy
  ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticFusedSelectedSortHead
  ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedMarkedCallerReturn ArithmeticDevelopedSelectedClassifierSquare
  ArithmeticBinaryConstructors ArithmeticDevelopedSelectedQueryReturn ArithmeticDevelopedSelectedVariable ArithmeticTypedEnvironmentSyntax ArithmeticCheckerFacts ArithmeticDevelopedCertifiedShift ArithmeticOriginalApplicationOccurrences
  ArithmeticHereditaryNormalSetup ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyBetaEdge
  ArithmeticDevelopedPrefixSweep ArithmeticDevelopedQueryPath ArithmeticDevelopedIndexedOrigin
  ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyRequests
  ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedIndexedTable
  ArithmeticFusedSelectedQuerySource ArithmeticLiftedPassStorage ArithmeticRankedRedexProgram ArithmeticOffsetSubstitutionSetup.

Module ArithmeticDevelopedIssuedChild.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation app := (binary TApp).
Local Abbreviation pi := (binary TPi).
Local Abbreviation tag := ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation vertex := ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation family := ArithmeticDevelopedRegionalFiring.family.
Local Abbreviation key := (ArithmeticFusedOccurrenceCopyRequests.key
  (ArithmeticFusedOccurrenceCopyShiftQuery.motive family) true).

Local Abbreviation cap := ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation cell := ArithmeticFusedSelectedQuery.cell.
Local Abbreviation table := ArithmeticFusedSelectedIndexedTable.book.
Local Abbreviation store := ArithmeticFusedSelectedQuery.store.
Local Abbreviation reg := ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation form := ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation point := ArithmeticDevelopedFiringOrigin.point.
Local Ltac eqs := repeat first [split | apply eq_reflexivity | assumption | exact tt].

Lemma child_cell G X Z P w p z x l u m W g h A B ca i cb j book
 (addr:derives G(Eq(p 29)book))(width:derives G(Eq(p 30)(cap X w)))(booked:derives G(table X Z P w book))
 (child:derives G(reg X Z P w z x l u m W g h))(same:derives G(Eq W(pi A B)))
 (grades:derives G(form(obs X)(z 0)(z 1)A B ca i cb j)):
 derives G(cell p Zero(z 4)u m i j).
Proof.
 pose(signed:=and_left _ _ _ (and_right _ _ _ child)).
 pose(typed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ child))).
 pose(last:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child))).
 pose(p0:=store p book(cap X w)).
 pose(saved:=ArithmeticFusedSelectedIndexedLookup.at_node G X Z P w p0 (z 0)(z 1)(z 2)(z 3)(z 4)(z 5)x l u m A B ca i cb j booked eq_refl
  (and_left _ _ _ child) ltac:(eapply ArithmeticFactTransport.transport;[|exact signed];eqs)
  ltac:(eapply ArithmeticFactTransport.transport;[|exact typed];eqs) grades (and_left _ _ _ last)(and_right _ _ _ last)).
 exact(ArithmeticDevelopedIssuedSource.transferred G p0 (p 29)(p 30)Zero(z 4)u m i j(symmetry _ _ _ addr)(symmetry _ _ _ width)saved).
Qed.

Lemma point_grades G X Z P w p e i j z (o:derives G(point X Z P w p e i j z)):
 derives G(And(Eq i(z 13))(Eq j(z 15))).
Proof.
 pose(pair:=and_left _ _ _ (and_left _ _ _ o)).
 pose(arg:=ArithmeticCallArguments.argument G Context Context [Zero;z 4;z 8;z 9;i;j][Zero;z 4;z 8;z 9;z 13;z 15]).
 exact(and_intro _ _ _ (arg 4 pair)(arg 5 pair)).
Qed.

Section Right.
Context (G : list formula) (X : ArithmeticSelectedStampWitness.settings) (Z : term)
  (P : ArithmeticOffsetSubstitutionSetup.parameters) (w p : nat -> term) (e i j : term)
  (z : nat -> term) (book f x fee fl b orig old W g h m t l : term)
  (address : derives G (Eq (p 29) book))
  (width : derives G (Eq (p 30) (ArithmeticFusedSelectedQuerySource.cap X w)))
  (booked : derives G (ArithmeticFusedSelectedIndexedTable.book X Z P w book))
  (query : derives G (ArithmeticDevelopedFiringOrigin.point X Z P w p e i j z))
  (raw : derives G (Eq (z 8) (app f x))) (mark : derives G (Eq (z 9) (tag fee fl b)))
  (child : derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w z orig old x b W g h))
  (same : derives G (Eq W (pi (z 10) (z 11))))
  (walk : derives G (ArithmeticDevelopedQueryPath.path p (vertex (z 4) x b) (vertex m t l))).

Theorem source_at_right : derives G (ArithmeticDevelopedIndexedOrigin.source p i j (vertex m t l)).
Proof.
  pose (matrix := and_left _ _ _ query).
  pose (grades := and_right _ _ _ (and_right _ _ _ matrix)).
  pose (cell := child_cell G X Z P w p z orig old x b W g h
    (z 10) (z 11) (z 12) (z 13) (z 14) (z 15) book address width booked child same grades).
  pose (limits := and_left _ _ _ (and_right _ _ _ query)).
  pose (bounds := ArithmeticDevelopedPrefixSweep.right_bounds G p (z 4) f x fee fl b
    (pair (pair (and_left _ _ _ limits) (left_equality _ _ _ _ raw (and_left _ _ _ (and_right _ _ _ limits))))
      (left_equality _ _ _ _ mark (and_right _ _ _ (and_right _ _ _ limits))))).
  pose (pair0 := point_grades _ _ _ _ _ _ _ _ _ _ query).
  destruct bounds as [[bn bt] bm].
  eapply (ArithmeticDevelopedIndexedOrigin.pack G p i j (vertex m t l) (z 4) x b bn bt bm).
  apply and_intro; [|exact walk].
  eapply ArithmeticFactTransport.transport; [|exact cell].
  repeat first [split | apply eq_reflexivity | exact tt |
    apply symmetry; exact (and_left _ _ _ pair0) | apply symmetry; exact (and_right _ _ _ pair0)].
Qed.
Theorem at_right q (ready : derives G (ArithmeticLiftedPassStorage.ready p q))
  (neutral : derives G (Not (ArithmeticFusedOccurrenceCopyHead.shape true t))) :
  derives G (key p m t l i j).
Proof. exact (ArithmeticDevelopedRegionalChildQuery.from_source G p q m t l i j ready source_at_right neutral). Qed.
End Right.

Section Selected.
Context (G : list formula) (X : ArithmeticSelectedStampWitness.settings) (Z : term)
  (P : ArithmeticOffsetSubstitutionSetup.parameters) (w : nat -> term)
  (I U D V T oh th : term) (p q : nat -> term) (e i j : term) (z o : nat -> term)
  (fn orig f x fee fl b : term) (s r box : nat -> term)
  (grant : derives G (ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V T oh th))
  (address : derives G (Eq (p 29) I)) (width : derives G (Eq (p 30) (cap X w)))
  (query : derives G (point X Z P w p e i j z))
  (caller : derives G (ArithmeticOriginalApplicationOccurrences.origin X (z 0) (z 1) fn orig (pi (z 10) (z 11)) o))
  (raw : derives G (Eq (z 8) (app f x))) (mark : derives G (Eq (z 9) (tag fee fl b)))
  (child : derives G (reg X Z P w z orig (o 12) x b (o 0) (o 3) (o 13)))
  (ready : derives G (ArithmeticLiftedPassStorage.ready p q))
  (walk : derives G (ArithmeticDevelopedQueryPath.path p (vertex (z 4) x b) (vertex (s 1) (s 3) (s 5))))
  (neutral : derives G (Not (ArithmeticFusedOccurrenceCopyHead.shape true (s 3))))
  (chosen : derives G (ArithmeticFusedOccurrenceCopyChoice.picked box Zero (r 3))).
Local Notation answer := (ArithmeticFusedOccurrenceCopyBetaEdge.origins
  (ArithmeticFusedOccurrenceCopyShiftQuery.motive family) p box s r i j).

(** The signed caller's codomain is the weakening of its domain. *)
Theorem selected_at_caller (codomain : derives G (ArithmeticDevelopedCertifiedShift.witnessed Zero (o 0) (o 1))) :
  derives G answer.
Proof.
  assert (cfg : derives G (ArithmeticHereditaryNormalSetup.conditions (obs X))) by ea_project grant.
  assert (booked : derives G (table X Z P w I)) by ea_project grant.
  pose (same := ArithmeticDevelopedSelectedQueryReturn.original G X (z 0) (z 1) fn orig (pi (z 10) (z 11)) o
    cfg caller codomain).
  apply ArithmeticDevelopedRegionalChildQuery.selected_origins; [exact chosen|].
  eapply at_right; [exact address|exact width|exact booked|exact query|exact raw|exact mark|exact child|
    apply symmetry; exact same|exact walk|exact ready|exact neutral].
Qed.

(** The callee returns its bound variable at this very selection. Its
    typing under the caller's product suffices even for a reducing
    annotation and a different source depth or context. *)
Theorem at_typed_lambda K n E ann (machine : derives G (ArithmeticCheckerFacts.model (box 0) (box 1) (Succ (box 0))))
  (cfg : derives G (ArithmeticHereditaryNormalSetup.conditions K))
  (callee : derives G (ArithmeticTypedEnvironmentSyntax.typing K n E
    (binary TLam ann (r 3)) (pi (o 0) (o 1)))) : derives G answer.
Proof.
  apply selected_at_caller.
  exact (ArithmeticDevelopedSelectedVariable.at_lambda G box K n E ann (r 3) (o 0) (o 1) machine cfg chosen callee).
Qed.

Theorem at_signed_lambda n E ann label
  (machine : derives G (ArithmeticCheckerFacts.model (box 0) (box 1) (Succ (box 0))))
  (marked : derives G (ArithmeticFusedSelectedTypedMark.row X Z n E
    (binary TLam ann (r 3)) (pi (o 0) (o 1)) label)) : derives G answer.
Proof.
  eapply (at_typed_lambda (obs X) n E ann machine); [ea_project grant|].
  eapply ArithmeticDevelopedSelectedVariable.typing_at_mark; [ea_project grant|exact marked].
Qed.

(** A source callee can live at another depth. Its witnessed product
    weakening transfers the zero-variable classifier to this caller. *)
Theorem at_shifted_lambda n E ann label A B cutoff
  (machine : derives G (ArithmeticCheckerFacts.model (box 0) (box 1) (Succ (box 0))))
  (marked : derives G (ArithmeticFusedSelectedTypedMark.row X Z n E
    (binary TLam ann (r 3)) (pi A B) label))
  (shift : derives G (ArithmeticDevelopedCertifiedShift.witnessed cutoff (pi A B) (pi (o 0) (o 1)))) :
  derives G answer.
Proof.
  apply selected_at_caller.
  pose (K := obs X).
  assert (cfg : derives G (ArithmeticHereditaryNormalSetup.conditions K)) by ea_project grant.
  pose (typed := ArithmeticDevelopedSelectedVariable.typing_at_mark G X Z n E _ _ label ltac:(ea_project grant) marked).
  pose (inner := ArithmeticDevelopedSelectedVariable.at_lambda G box K n E ann (r 3) A B machine cfg chosen typed).
  pose (size := ArithmeticFusedSymbolicDeclarationRead.room K).
  eapply (ArithmeticSourceModelWitnesses.with_model G size).
  intros J ren R N H M more _ _ _ _ model. rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
  pose (K0 := obs (ArithmeticSelectedStampWitness.ren ren X)).
  pose (ambient := ArithmeticTypedModelSyntax.instance (rename_term ren size) R N H M).
  assert (cfg0 : derives J (ArithmeticHereditaryNormalSetup.conditions K0))
    by (pose proof (more _ cfg) as pf; rewrite ArithmeticHereditaryNormalSetup.conditions_rename in pf; exact pf).
  assert (space : derives J (ArithmeticFusedMarkedCallerReturn.covers ambient K0)).
  { unfold ArithmeticFusedMarkedCallerReturn.covers, ambient, size.
    rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren.
    apply and_intro; [apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]. }
  pose proof (more _ caller) as original. rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in original.
  pose (parts := and_left _ _ _ (and_right _ _ _ original)).
  assert (operand : derives J (ArithmeticTypedEnvironmentSyntax.typing K0 (rename_term ren (z 0))
    (rename_term ren (z 1)) (rename_term ren orig) (rename_term ren (o 0)))) by ea_project parts.
  pose (scope := ArithmeticFusedSelectedSortHead.classifier_scope J K0 ambient _ _ _ _ cfg0 model space operand).
  eapply (ArithmeticDevelopedSelectedClassifierSquare.at_product J (rename_term ren (z 0)) (rename_term ren cutoff)
    (rename_term ren A) (rename_term ren B) (rename_term ren (o 0)) (rename_term ren (o 1)) scope).
  - pose proof (more _ inner) as paid. rewrite ArithmeticDevelopedCertifiedShift.witness_ren in paid. exact paid.
  - pose proof (more _ shift) as paid.
    rewrite ArithmeticDevelopedCertifiedShift.witness_ren, !ArithmeticBinaryConstructors.binary_rename in paid. exact paid.
Qed.
End Selected.
End ArithmeticDevelopedIssuedChild.
Print Assumptions ArithmeticDevelopedIssuedChild.source_at_right.
Print Assumptions ArithmeticDevelopedIssuedChild.at_right.
Print Assumptions ArithmeticDevelopedIssuedChild.selected_at_caller.
Print Assumptions ArithmeticDevelopedIssuedChild.at_typed_lambda.
Print Assumptions ArithmeticDevelopedIssuedChild.at_signed_lambda.
Print Assumptions ArithmeticDevelopedIssuedChild.at_shifted_lambda.
