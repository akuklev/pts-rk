(** A closed raw Tree at an unformed token. The identity expansion cannot
    collect a formed domain for it at any outgoing observer width. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export Identity.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionConstructors ArithmeticNumericConstructors
 ArithmeticSerializationStructural ArithmeticSerializationAtoms ArithmeticSerializationBounds ArithmeticSerializationSyntax
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornSyntax ArithmeticHornProofs
 ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticQuantifierBlocks ArithmeticOriginalModelExistence ArithmeticFiniteSetActions
 ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHornProofs.ArithmeticHornProofs.
Local Abbreviation row V H:=(fact H(Succ V)).
Definition sort0:=unary TSort Zero.
Definition identity_body:=unary TVar Zero.
Definition operand:=binary TLam sort0 sort0.
Definition witness:=unary CAbstraction(atom CSort).
Definition bad:=pair_term Zero Zero.
Definition width:=Identity.price Zero.
Lemma no_domain G V R m H (md:derives G(ObservationProgram.model V R m H))
 (domain:derives G(row V H Context[Zero])):derives G Bot.
Proof. eapply Domain.split_domain;[exact md|exact domain| |].
 - intros J f mv eq;eapply imp_elim;[apply arithmetic,successor_nonzero|exact eq].
 - intros J f t ts mv eq _ _;exact(ArithmeticTreeDeductions.pair_small J t ts 0 ltac:(lia) eq).
Qed.
Lemma no_form G V R m H (md:derives G(ObservationProgram.model V R m H))
 (token:derives G(row V H Scope[bad])):derives G Bot.
Proof. eapply(ObservationCases.cases_for _ _ Domain.forms);[exact md|exact token|].
 cbn[branches];repeat split;unfold branch.
 - eapply (ArithmeticTreeDeductions.pair_small _ Zero Zero 0 ltac:(lia));apply symmetry.
   eapply(argument _ form_ground _ _ _ _ Scope[atom NZero][bad] 0);[reflexivity|apply here].
 - match goal with |-derives (?P::?C) _=>pose(mv:=Rows.under_block 2 G V P) end.
   pose proof(mv _ md) as m1;rewrite ArgumentSelection.model_rename in m1.
   apply(no_domain _ _ _ _ _ m1).
   eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0]);[split;[|exact tt]|].
   + eapply (ArithmeticPairDeductions.first _ (Var 0)(Var 1) Zero Zero).
     eapply(argument _ form_arrow _ _ _ _ Scope[pair_term(Var 0)(Var 1)][bad] 0);[reflexivity|apply here].
   + eapply(recursive_premise _ form_arrow R m H (Succ V)(invoke Scope[bad]) 0 Context[Var 0]);[cbn;lia|reflexivity|apply here].
Qed.
Local Ltac bound_ground G :=
 match goal with |-derives _ (Le ?t (iterate 500 Zero))=>
 eapply transitive;[exact(expression_bound t G (fun _=>Zero) Zero (fun _=>reflexive G Zero))|
 apply(height_monotone _ 500);vm_compute;lia] end.
Local Ltac pay G:=eapply (transitive _ _ (iterate 500 Zero) _);[bound_ground G|apply(increasing 500)].
Definition observation H:=observes width H Zero (atom GEmpty) operand bad witness.
Definition cut R:=row width R Substitute[Zero;operand;identity_body;operand].
Lemma original G R (raw:derives G(model width R(Succ width))):derives G(cut R).
Proof.
 assert(hz:derives G(row width R Natural[Zero;Zero])) by (apply ArithmeticNumericConstructors.zero;[exact raw|pay G]).
 assert(s:derives G(ArithmeticSerializationSyntax.certificate width R sort0)).
 { apply ArithmeticSerializationStructural.unary_certificate;[exact raw|pay G|].
   apply(ArithmeticSerializationAtoms.atom_certificate _ NZero);[exact raw|pay G]. }
 apply ArithmeticSubstitutionConstructors.selected;[exact raw| |exact hz|pay G].
 apply ArithmeticSerializationStructural.certificate_code;[exact raw|pay G|].
 apply ArithmeticSerializationStructural.binary_certificate;[exact raw|pay G|exact s|exact s].
Qed.
Lemma observed G R H (md:derives G(ObservationProgram.model width R(Succ width)H)):derives G(observation H).
Proof.
 apply(Rows.abstraction _ _ _ _ _ (iterate 500 Zero) md (reflexive G width)).
 - cbn[fits];repeat split;first[bound_ground G|exact tt].
 - apply (ObservationProgram.sort_observed _ _ _ _ _ _ _ md);pay G.
Qed.
Definition denied T K:=Not(expanded T K Zero (atom GEmpty) sort0 identity_body operand bad).
Theorem denied_at G R T K (raw:derives G(model width R(Succ width)))
 (md:derives G(ObservationProgram.model T R(Succ width)K)):derives G(denied T K).
Proof. apply imp_intro;eapply no_form;[apply under;exact md|].
 eapply Identity.necessary;[apply under;exact raw|apply under;exact md| |apply here].
 apply under;apply ArithmeticNumericConstructors.zero;[exact raw|pay G].
Qed.
Definition actual:=BEx (ArithmeticFiniteSetActions.capacity (Succ width))
 (And(model width (Var 0)(Succ width))
 (And(cut(Var 0))(BEx(ArithmeticFiniteSetActions.capacity (Succ width))
 (And(ObservationProgram.model width (Var 1)(Succ width)(Var 0))(And(observation(Var 0))(denied width (Var 0))))))).
Theorem counterexample:derives [] actual.
Proof. unfold actual;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(ArithmeticOriginalModelExistence.exists_model [] width (Succ width))].
 apply and_intro;[apply here|apply and_intro;[apply original,here|]].
 match goal with |-derives (?P::?C) _=>assert(r:derives(P::C)(model width(Var 0)(Succ width))) by apply here end.
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(ObservationProgram.build_table _ width (Var 0) (Succ width))].
 apply and_intro.
 - apply here.
 - apply and_intro.
   + apply(observed _ (Var 1));apply here.
   + eapply (denied_at _ (Var 1));[|apply here].
     match goal with |-derives (?P::?C) _=>pose proof(under_block 1 _ (ArithmeticFiniteSetActions.capacity (Succ width)) P _ r) as moved end.
     rewrite model_rename in moved;exact moved.
Qed.
Print Assumptions counterexample.
Print Assumptions denied_at.
