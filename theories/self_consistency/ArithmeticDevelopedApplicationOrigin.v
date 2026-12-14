(** A registered transition ending in an application has an application
    source. Bounded path induction reflects this all the way to the indexed copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTreeDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning
 ArithmeticFusedOccurrenceCopyHead ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage ArithmeticOffsetShiftProgram
 ArithmeticRankedOccurrenceInduction ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticFusedOccurrenceCopyOffsetEdge
 ArithmeticDevelopedQueryPath ArithmeticDevelopedPathInvariant ArithmeticFusedOccurrenceCopyTree ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedApplicationOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors EAProofTactics.TransportLift.
Local Abbreviation app:=(binary TApp). Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape false).
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Definition open_app G t X (h:derives G(head t))
 (go:forall J f A B,ext G J f->derives J(Eq(rn f t)(app A B))->derives J(rename_formula f X)):derives G X.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact h];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun k=>2+k)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition plan:ArithmeticRelativeArgumentPruning.plan Shift 3 TApp ArithmeticOffsetShiftProgram.program [ArithmeticOffsetShiftProgram.node_rule AppNode].
Proof. do 5(eapply ArithmeticRelativeArgumentPruning.discard;[reflexivity|reflexivity|cbn;lia|]);apply ArithmeticRelativeArgumentPruning.keep,ArithmeticRelativeArgumentPruning.done. Defined.
Lemma offset_at G W R U k d t A B (M:derives G(ArithmeticOffsetShiftProgram.model W R(Succ W)U(Succ W)))
 (H:derives G(ArithmeticOffsetShiftProgram.fact U(Succ W)k d t(app A B))):derives G(head t).
Proof.
 pose(rule:=ArithmeticOffsetShiftProgram.node_rule AppNode). pose(args:=[k;d;t;app A B]).
 assert(view:derives G(ArithmeticRelativeHornActions.program_at [rule] W R(Succ W)U(Succ W)(invoke Shift args))).
 {eapply ArithmeticRelativeArgumentPruning.prune;[apply plan|reflexivity|eapply ArithmeticRelativeHornCases.member_instance;[exact M|exact(and_left _ _ _ H)|exact(and_right _ _ _ H)]]. }
 eapply ArithmeticRelativeHornCases.run;[|exact view];split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry.
 exact(ArithmeticRelativeHornArguments.argument _ rule R(Succ W)U(Succ W)Shift[Var 0;Var 1;app(Var 2)(Var 3);app(Var 4)(Var 5)]args 2 eq_refl(here _ _)).
Qed.
Lemma offset G p k d t u (op:derives G(ArithmeticFusedOccurrenceCopyOffsetEdge.edge p k d t u))(h:derives G(head u)):derives G(head t).
Proof.
 eapply(open_app G u _ h);intros J f A B m eq;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply(ArithmeticDevelopedNormalSupply.fresh J(ren f p));intros K j R Z Y U T v b;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(m _ op)as old;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in old.
 pose(got:=ArithmeticFusedOccurrenceCopyOffsetEdge.read K(ren j(ren f p)) _ _ _ _ Y U
 (ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ b)
 (ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)
 ltac:(lift v old ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren)).
 pose proof(v _ eq)as out;cbn[rename_formula]in out;rewrite ArithmeticBinaryConstructors.binary_rename in out.
 eapply(offset_at _ _ Y U (rn j(rn f k))(rn j(rn f d)) _ (rn j A)(rn j B)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)).
 eapply ArithmeticFactTransport.transport;[|exact got];repeat first[split|exact tt|apply eq_reflexivity|exact out].
Qed.
Lemma swept G p n t l u a (M:derives G(ArithmeticLiftedPassConstructors.tables p))(op:derives G(ArithmeticLiftedPassConstructors.seen p n t l u a))(h:derives G(head u)):derives G(head t).
Proof.
 eapply(open_app G u _ h);intros J f A B m eq;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(m _ M)as mm;unfold ArithmeticLiftedPassConstructors.tables in mm;rewrite ArithmeticLiftedPassProgram.model_ren in mm.
 pose proof(m _ op)as rows;unfold ArithmeticLiftedPassConstructors.seen in rows;rewrite ArithmeticLiftedPassProgram.fact_ren in rows.
 assert(lit:derives J(ArithmeticLiftedPassConstructors.seen(ren f p)(rn f n)(rn f t)(rn f l)(app A B)(rn f a)))by(eapply ArithmeticFactTransport.transport;[|exact rows];repeat first[split|exact tt|apply eq_reflexivity|exact eq]).
 eapply(ArithmeticLiftedPassCases.invert J(ren f p) _ _ _ _ _ _ mm lit);intros K j mv k s en et el eu ea data.
 rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticBinaryConstructors.binary_rename in *.
 destruct k as [[]|[]|z|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eu];discriminate];
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et.
Qed.
Definition absent (_:nat->term)(_:term)(_:term)t (_ _ _:term):=Not(head t).
Definition predicate:=ArithmeticRankedOccurrenceInduction.Motive absent
 (fun p d n t l i j=>ltac:(apply bounded_imp;[apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_eq|apply bounded_bot]))
 (fun p q d n t l i j eq=>eq_refl)
 (fun p d n t l i j f=>ltac:(unfold absent,Not;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold absent,Not;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub;reflexivity)).
Lemma advance G p q (r:derives G(ArithmeticLiftedPassStorage.ready p q)):ArithmeticDevelopedPathInvariant.advances G predicate p Zero Zero.
Proof.
 intros J f s bit m bounds0 motion prior;apply imp_intro;eapply imp_elim;[apply under;exact prior|].
 destruct bit.
 - eapply offset;[apply under;eapply and_left;do 2 eapply and_right;exact motion|apply here].
 - eapply swept;[apply under;do 3 eapply and_right;lift m r ArithmeticLiftedPassStorage.ready_ren|apply under;eapply and_left;exact motion|apply here].
Qed.
Theorem reflect G p q n t l m u a (r:derives G(ArithmeticLiftedPassStorage.ready p q))(b:bounds G p n t l)(c:bounds G p m u a)
 (reach:derives G(ArithmeticDevelopedQueryPath.path p(code n t l)(code m u a)))(h:derives G(head u)):derives G(head t).
Proof.
 eapply or_elim;[apply(classical G(head t))|apply here|apply false_elim].
 match goal with |-derives (?H::?J) _=>pose(K:=H::J)end.
 assert(flow:ArithmeticDevelopedPathInvariant.stable K predicate p Zero Zero).
 { intros J f v;eapply(advance J(ren f p)(ren f q));pose(mv:=fun A(z:derives G A)=>v _ (under G (Not(head t)) A z));lift mv r ArithmeticLiftedPassStorage.ready_ren. }
 eapply imp_elim;[exact(ArithmeticDevelopedPathInvariant.along K predicate p Zero Zero n t l m u a
 ltac:(destruct b as [[bn bt] bl];repeat split;apply under;assumption)ltac:(destruct c as [[bn bt] bl];repeat split;apply under;assumption)
 (under _ _ _ reach)(here _ _)flow)|apply under;exact h].
Qed.
End ArithmeticDevelopedApplicationOrigin.
Print Assumptions ArithmeticDevelopedApplicationOrigin.reflect.
