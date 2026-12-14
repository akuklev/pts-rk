(** The literal substitution and stamp copy at a selected call use the
    retained variable and the very mark of its original argument row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticArgumentPruning ArithmeticStampCopyProgram
 ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopyChoice ArithmeticOccurrenceCopyDescent ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedVariableOperand ArithmeticDevelopedVariablePath ArithmeticDevelopedSelectedContractum ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedFiringAfterOffsets ArithmeticDevelopedOffsetContractum ArithmeticFusedOccurrenceCopyTree ArithmeticFusedSelectedQuerySource
 ArithmeticLiftedPassConstructors ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedVariableCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation atom:=ArithmeticFusedOccurrenceCopySpineTerminal.atom.
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation operand:=ArithmeticDevelopedFiringAfterOffsets.operand. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation pre:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation concrete:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation copied:=ArithmeticStampCopyProgram.copied.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition retained x mark t l:=Imp(atom x)(And(atom t)(Eq l mark)).
Lemma retained_ren x mark t l f:rename_formula f(retained x mark t l)=retained(rn f x)(rn f mark)(rn f t)(rn f l).
Proof. unfold retained;cbn[rename_formula];rewrite !ArithmeticFusedOccurrenceCopySpineTerminal.atom_ren;reflexivity. Qed.
Lemma at_copy G X Z w s f x C o ux br (check:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(machine:derives G(cm(box w)))
 (ori:derives G(orig X(s 0)(s 1)f x C o))(sel:derives G(pick(box w)(s 3)f))(arg:derives G(operand X Z w s x(o 0)(o 12)ux br)):
 derives G(retained x(o 12)ux br).
Proof.
 apply imp_intro;eapply(ArithmeticDevelopedVariablePath.open_var _ x x _ (here _ _)).
 intros K h c ext eq;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineTerminal.atom_ren.
 pose(m:=fun U(v:derives G U)=>ext _ (under _ _ _ v)).
 eapply(ArithmeticDevelopedVariableOperand.copy K(rx h X)(rr h(box w))(rn h(s 0))(rn h(s 1))(rn h f)(rn h x)(rn h C)(rr h o)
 (rn h(s 3))(rn h(s 5))(rn h(w 6))(rn h ux)(rn h br)c);
 [lift m check ArithmeticHereditaryNormalSetup.conditions_rename|lift m ori ArithmeticOriginalApplicationOccurrences.origin_ren|lift m machine ArithmeticOccurrenceCopyDescent.models_ren|
 lift m sel ArithmeticFusedOccurrenceCopyChoice.picked_ren|lift m (and_right _ _ _ arg) ArithmeticOccurrenceCopyDescent.move_ren|exact eq].
Qed.
Lemma after_offsets G p x label n ux br m t l (src:bounds G p n ux br)(dst:bounds G p m t l)
 (path:derives G(pre p(key n ux br)(key m t l)))(start:derives G(retained x label ux br)):derives G(retained x label t l).
Proof.
 apply imp_intro;pose(input:=imp_elim _ _ _ (under _ _ _ start)(here _ _)).
 pose(result:=ArithmeticDevelopedVariablePath.along (atom x::G) p n ux br m t l
 ltac:(destruct src as [[a b]c];repeat split;apply under;assumption)ltac:(destruct dst as [[a b]c];repeat split;apply under;assumption)
 (under _ _ _ path)(and_left _ _ _ input)).
 apply and_intro;[exact(and_left _ _ _ result)|eapply transitivity;[exact(and_right _ _ _ result)|exact(and_right _ _ _ input)]].
Qed.
Definition substitution (q:nat->term) x mark t b y a:=And(raw(q 2)(Succ(q 3))Substitute[Zero;x;t;y])(copied(q 4)(q 5)mark Zero t b a).
Theorem at_body G q n F L X B i y a s x label (tab:derives G(tables q))(original:derives G(retained x label X B))
 (actual:derives G(concrete(fields q X B i)F L n y a s)):derives G(Imp(atom x)
 (And(Eq(s 0)X)(And(Eq(s 1)label)(substitution q X label(s 3)(s 6)y a)))).
Proof.
 apply imp_intro;pose(old:=imp_elim _ _ _ (under _ _ _ original)(here _ _)).
 pose(run:=and_right _ _ _ (and_right _ _ _ actual)).
 pose(right:=ArithmeticDevelopedVariablePath.sweep _ q n X B(s 0)(s 1)(under _ _ _ tab)(and_left _ _ _ old)(under _ _ _ (and_left _ _ _ run))).
 pose(et:=and_left _ _ _ right). pose(el:=transitivity _ _ _ _ (and_right _ _ _ right)(and_right _ _ _ old)).
 apply and_intro;[exact et|apply and_intro;[exact el|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact(and_left _ _ _ (and_right _ _ _ run))];repeat first[split|apply eq_reflexivity|exact et|exact tt].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact(and_right _ _ _ (and_right _ _ _ run))];repeat first[split|apply eq_reflexivity|exact el|exact tt].
Qed.
End ArithmeticDevelopedVariableCall.
Print Assumptions ArithmeticDevelopedVariableCall.at_copy.
Print Assumptions ArithmeticDevelopedVariableCall.at_body.
