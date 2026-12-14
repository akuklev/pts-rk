(** Obtain the selected variable's paid beta at the actual offset
    application. Retain the physical paths of both operands. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedIndexedPosition ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource
 ArithmeticUniformStampObservers ArithmeticRankedRedexProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedFiringDecrease ArithmeticDevelopedTerminalContractum ArithmeticDevelopedPrefixSweep ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction
 ArithmeticDevelopedSelectedContractum ArithmeticFusedOccurrenceCopyTree ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetSpineBeta.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation chosen:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation lambda:=(ArithmeticFusedOccurrenceCopyHead.shape true). Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.contractum. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Theorem both_parent G X Z P w Q U D V T oh th N E b c n y f x C o uf l ux r p m F L q u a A
 (permission:derives G(grant X Z P w Q U D V T oh th))(here0:derives G(anchor X P w N E b c n y))(org:derives G(original X N E f x C o))
 (pick:derives G(chosen(box w)c f))(lam:derives G(lambda(w 5)))(eqT:derives G(Eq uf y))(eqL:derives G(Eq l(w 6)))(mp:derives G(models p))
 (src:bounds G p n(app uf ux)(tag(o 5)l r))(dst:bounds G p m F L)(pre:derives G(path p(key n(app uf ux)(tag(o 5)l r))(key m F L)))
 (qm:derives G(tables q))(edge:derives G(seen q m F L u a))
 (go:forall J z aF aX al ar,mv G J z->bounds J(ren z p)(rn z n)(rn z uf)(rn z l)->bounds J(ren z p)(rn z m)aF al->
 bounds J(ren z p)(rn z n)(rn z ux)(rn z r)->bounds J(ren z p)(rn z m)aX ar->
 derives J(path(ren z p)(key(rn z n)(rn z uf)(rn z l))(key(rn z m)aF al))->
 derives J(path(ren z p)(key(rn z n)(rn z ux)(rn z r))(key(rn z m)aX ar))->
 derives J(run(ren z q)(rn z m)aF aX al ar(rn z u)(rn z a)(rn z(o 3)))->derives J(rename_formula z A)):derives G A.
Proof.
 eapply(ArithmeticDevelopedPrefixSweep.both_children G p q n uf ux(o 5)l r m F L m u a A mp src dst pre edge).
 intros J z s ext start stop arg_start arg_stop left right full.
 eapply(go J z(s 0)(s 1)(s 3)(s 4)ext start stop arg_start arg_stop left right).
 eapply(ArithmeticDevelopedTerminalContractum.after_offsets J(rx z X)(rn z Z)(rp z P)(ren z w)(rn z Q)(rn z U)(rn z D)(rn z V)(rn z T)(rn z oh)(rn z th)
 (rn z N)(rn z E)(rn z b)(rn z c)(rn z n)(rn z y)(rn z f)(rn z x)(rn z C)(ren z o)(rn z uf)(rn z l)(ren z p)(rn z m)(s 0)(s 3)(s 1)(s 4)(s 2)(ren z q)(rn z m)(rn z u)(rn z a));
 [lift ext permission ArithmeticDevelopedFiringDecrease.facts_ren|lift ext here0 ArithmeticFusedSelectedIndexedPosition.anchor_ren|lift ext org ArithmeticOriginalApplicationOccurrences.origin_ren|
 lift ext pick ArithmeticFusedOccurrenceCopyChoice.picked_ren|lift ext lam ArithmeticFusedOccurrenceCopyHead.shape_ren|exact(ext _ eqT)|exact(ext _ eqL)|lift ext mp ArithmeticUniformStampObservers.models_ren|
 exact start|exact stop|exact left|unfold tables in qm|-*;lift ext qm ArithmeticLiftedPassProgram.model_ren|exact full].
Qed.
Theorem bounded_parent G X Z P w Q U D V T oh th N E b c n y f x C o uf l ux r p m F L q u a A
 (permission:derives G(grant X Z P w Q U D V T oh th))(here0:derives G(anchor X P w N E b c n y))(org:derives G(original X N E f x C o))
 (pick:derives G(chosen(box w)c f))(lam:derives G(lambda(w 5)))(eqT:derives G(Eq uf y))(eqL:derives G(Eq l(w 6)))(mp:derives G(models p))
 (src:bounds G p n(app uf ux)(tag(o 5)l r))(dst:bounds G p m F L)(pre:derives G(path p(key n(app uf ux)(tag(o 5)l r))(key m F L)))
 (qm:derives G(tables q))(edge:derives G(seen q m F L u a))
 (go:forall J z aF aX al ar,mv G J z->bounds J(ren z p)(rn z n)(rn z uf)(rn z l)->bounds J(ren z p)(rn z m)aF al->
 derives J(path(ren z p)(key(rn z n)(rn z uf)(rn z l))(key(rn z m)aF al))->
 derives J(path(ren z p)(key(rn z n)(rn z ux)(rn z r))(key(rn z m)aX ar))->
 derives J(run(ren z q)(rn z m)aF aX al ar(rn z u)(rn z a)(rn z(o 3)))->derives J(rename_formula z A)):derives G A.
Proof.
 eapply(both_parent G X Z P w Q U D V T oh th N E b c n y f x C o uf l ux r p m F L q u a A permission here0 org pick lam eqT eqL mp src dst pre qm edge).
 intros J z aF aX al ar ext start stop arg_start arg_stop;exact(go J z aF aX al ar ext start stop).
Qed.
Theorem at_parent G X Z P w Q U D V T oh th N E b c n y f x C o uf l ux r p m F L q u a A
 (permission:derives G(grant X Z P w Q U D V T oh th))(here0:derives G(anchor X P w N E b c n y))(org:derives G(original X N E f x C o))
 (pick:derives G(chosen(box w)c f))(lam:derives G(lambda(w 5)))(eqT:derives G(Eq uf y))(eqL:derives G(Eq l(w 6)))(mp:derives G(models p))
 (src:bounds G p n(app uf ux)(tag(o 5)l r))(dst:bounds G p m F L)(pre:derives G(path p(key n(app uf ux)(tag(o 5)l r))(key m F L)))
 (qm:derives G(tables q))(edge:derives G(seen q m F L u a))
 (go:forall J z aF aX al ar,mv G J z->derives J(path(ren z p)(key(rn z n)(rn z uf)(rn z l))(key(rn z m)aF al))->
 derives J(path(ren z p)(key(rn z n)(rn z ux)(rn z r))(key(rn z m)aX ar))->
 derives J(run(ren z q)(rn z m)aF aX al ar(rn z u)(rn z a)(rn z(o 3)))->derives J(rename_formula z A)):derives G A.
Proof.
 eapply(bounded_parent G X Z P w Q U D V T oh th N E b c n y f x C o uf l ux r p m F L q u a A permission here0 org pick lam eqT eqL mp src dst pre qm edge).
 intros J z aF aX al ar ext start stop left right paid;exact(go J z aF aX al ar ext left right paid).
Qed.
End ArithmeticDevelopedOffsetSpineBeta.
Print Assumptions ArithmeticDevelopedOffsetSpineBeta.at_parent.
