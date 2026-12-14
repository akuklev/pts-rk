(** At the registered depth a physical contraction must come from an
    original application. A direct copy of the zero-capped replacement
    cannot supply a contracting application, even if it is itself applied. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTreeDeductions ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
 ArithmeticFusedSymbolicZeroSweep ArithmeticFusedSymbolicZeroSweepNodes ArithmeticUniformSweepNormal ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticDevelopedRootOperand ArithmeticDevelopedRegisteredOperandCopy
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedSourcePolicy ArithmeticDevelopedPrefixedSpineFrame ArithmeticFusedSelectedQuerySource
 ArithmeticSelectedLambdaComparison ArithmeticSelectedStampWitness ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalFiringSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation rank:=ArithmeticRankedRedexCases.entry.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tabs:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Lemma zero G z n f x g l b cost flag q m A B result
 (mz:derives G(model z))(mq:derives G(tabs q))(row:derives G(rank z Zero n(app f x)(tag g l b)cost flag))
 (pass:derives G(seen q m f l(lam A B)result)):derives G Bot.
Proof.
 eapply(ArithmeticRankedRedexCases.invert G z Zero n(app f x)(tag g l b)cost flag Bot mz row).
 intros J j move k s ranges cap dep subj mark fee fl tests children;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 destruct k as [[]|[]|old];try solve[eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 destruct old.
 - eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply ArithmeticOrderDeductions.transitive;[|apply ArithmeticOrderDeductions.zero];eapply ArithmeticOrderDeductions.right_equality;[exact cap|].
   eapply ArithmeticOrderDeductions.transitive;[exact(and_left _ _ _ tests)|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tests)))].
 - pose(md:=ArithmeticRankedOccurrenceInduction.lift_model G z J j move mz).
   pose(fn:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj).
   rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren in mark.
   pose(lbl:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ mark)).
   pose(lhs:=fst children).
   assert(fixed:derives J(rank(rr j z)Zero(s 1)(rn j f)(rn j l)(s 6)Zero))by(eapply ArithmeticFactTransport.transport;[|exact lhs];eqs).
   pose proof(move _ mq)as table;unfold tabs in table;rewrite ArithmeticLiftedPassProgram.model_ren in table.
   pose proof(move _ pass)as actual;unfold seen in actual;rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticBinaryConstructors.binary_rename in actual.
   pose(stopped:=ArithmeticFusedSymbolicZeroSweep.fixed J(rr j z)(rr j q)(s 1)(rn j f)(rn j l)(s 6)Zero(rn j m)(lam(rn j A)(rn j B))(rn j result)md fixed table actual).
   pose(same:=symmetry _ _ _ (and_left _ _ _ stopped)).
   assert(bad:derives J(rank(rr j z)Zero(s 1)(lam(rn j A)(rn j B))(rn j l)(s 6)Zero))by(eapply ArithmeticFactTransport.transport;[|exact fixed];eqs).
   eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact(ArithmeticUniformSweepNormal.lambda_flag _ _ _ _ _ _ _ _ _ md bad)].
Qed.
Theorem at_depth G X Z P w I U D V C oh th (a:nat->term) t T l u b g h p n fn x fee left right q A B result
 (allow:derives G(grant X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (node:derives G(reg X Z P w a t l u b T g h))(prefix:track G p(a 4)u b n(app fn x)(tag fee left right))
 (table:derives G(tabs q))(fired:derives G(seen q n fn left(lam A B)result)):derives G(shape false t).
Proof.
 pose(iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ allow).
 destruct prefix as [[first last]past].
 pose(real:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p a t T l u b g h n(app fn x)(tag fee left right)
 (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ allow))))level node first last past).
 pose(cp:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ real))).
 pose(alts:=ArithmeticFusedOccurrenceCopyChoice.both_shapes G false(box w)(w 4)(w 5)(w 6)t l(app fn x)(tag fee left right)
 (ArithmeticDevelopedRegisteredOperandCopy.copies iv)cp(ArithmeticFusedOccurrenceCopyHead.shape_at G false _ fn x(eq_reflexivity _ _))).
 eapply or_elim;[exact alts|apply here|apply false_elim].
 match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(up:=fun B(h:derives G B)=>under K F _ h);
 pose(ids:=and_right _ _ _ (and_right _ _ _ (here K F)))end.
 pose(et:=symmetry _ _ _ (and_left _ _ _ ids));pose(el:=symmetry _ _ _ (and_right _ _ _ ids)).
 eapply(zero J(src X)(w 3)fn x fee left right(w 7)oh q n A B result).
 - exact(up _ (ArithmeticDevelopedRegisteredOperandCopy.price_model iv)).
 - exact(up _ table).
 - eapply ArithmeticFactTransport.transport;[|exact(up _ (ArithmeticDevelopedRegisteredOperandCopy.replacement iv))];eqs.
 - exact(up _ fired).
Qed.
End ArithmeticDevelopedPhysicalFiringSource.
Print Assumptions ArithmeticDevelopedPhysicalFiringSource.at_depth.
