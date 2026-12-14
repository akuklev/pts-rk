(** On every signed application between the selected variable and the
    original queried product, the original result grade stays below the
    operand's grade. A retained variable yields a neutral physical copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticSelectedLambdaComparison ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineLocate
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedApplication ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedCopiedSpineGrade ArithmeticDevelopedStampedBudget ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedLexicalSpineBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation md:=ArithmeticRankedRedexCases.model_at. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation lex:=ArithmeticSelectedStampProgram.selected. Local Abbreviation lm:=ArithmeticSelectedStampProgram.model. Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation ck:=ArithmeticHereditaryNormalSetup.conditions. Local Abbreviation table:=ArithmeticHereditaryNormalSetup.syntax_table. Local Abbreviation bound:=ArithmeticHereditaryNormalSetup.syntax_bound.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation cap:=ArithmeticFusedCopiedSpineGrade.carrier. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation grade:=ArithmeticFusedCopiedSpineGrade.result. Local Abbreviation app:=(binary TApp). Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Definition selected(e:nat->term)t l:=lex(e 22)(e 23)(e 1)(e 3)t l(e 20).
Definition predicate (e:nat->term)(_:term)t (_:term)l u (_:term):=Imp(selected e t l)(grade e l u).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive predicate
 (fun e d t T l u a=>ltac:(apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticFusedCopiedSpineGrade.result_bounded]))
 (fun e z d t T l u a same=>ltac:(unfold predicate,selected;rewrite !same,(ArithmeticFusedCopiedSpineGrade.ext e z l u same);reflexivity))
 (fun e d t T l u a f=>ltac:(unfold predicate,selected;cbn[rename_formula];rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticFusedCopiedSpineGrade.result_ren;reflexivity))
 (fun e d t T l u a f=>ltac:(unfold predicate,selected;cbn[subst_formula];rewrite ArithmeticSelectedStampProgram.selected_subst,ArithmeticFusedCopiedSpineGrade.result_sub;reflexivity)).
Lemma finish G X e f x T o uf ux bl br (fr:node G X e f x T o uf ux bl br)(status:derives G(Or(inert(cap e)uf)(Le(o 5)(e 20)))):
 derives G(grade e(label o)(app uf ux)).
Proof.
 eapply or_elim;[exact status|apply or_left|apply or_right,ArithmeticFusedCopiedSpineGrade.pack,here].
 eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;destruct fr as [_ _ _ _ _ _ joined];exact(ArithmeticFusedCopiedSpineGrade.covered _ e _ _ _ _ joined)|apply here].
Qed.
Lemma methods G X e (cx:derives G(ck(obs X)))(ranked:derives G(md(src X)))(selm:derives G(lm(e 23)(table(obs X))(Succ(bound(obs X)))(e 22)))(machine:derives G(cm(box e))):
 ArithmeticFusedOccurrenceCopySpineFold.methods G motive X e.
Proof.
 constructor.
 all:intros J g z Y mv ez ey f x T o uf ux bl br fr;subst Y;intros head previous;apply imp_intro.
 all:match goal with |-derives (?H::?K) _=>pose(K0:=H::K);pose(m:=fun B(v:derives G B)=>under J H _ (mv _ v));pose(fr0:=ArithmeticFusedOccurrenceCopySpineFold.weaken J H _ z f x T o uf ux bl br fr);
 pose(fn_inputs:=ArithmeticDevelopedStampedBudget.caller K0 _ _ _ _ _ _ o (ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr0));
 assert(sm:derives K0(lm(z 23)(table(obs(ArithmeticSelectedStampWitness.ren g X)))(Succ(bound(obs(ArithmeticSelectedStampWitness.ren g X))))(z 22)))by(rewrite(ez 22),(ez 23);lift m selm ArithmeticSelectedStampProgram.model_rename);
 pose(child:=and_left _ _ _ (ArithmeticSelectedStampViews.application K0(z 23)(z 22)(bound(obs(ArithmeticSelectedStampWitness.ren g X)))(table(obs(ArithmeticSelectedStampWitness.ren g X)))(z 1)(z 3)f x(o 10)(o 12)(o 5)(z 20)sm(here _ _)));
 assert(model:derives K0(md(src(ArithmeticSelectedStampWitness.ren g X))))by(unfold md in ranked|-*;lift m ranked ArithmeticRankedRedexProgram.model_rename)end.
 - eapply(finish _ _ _ _ _ _ _ _ _ _ _ fr0);eapply or_elim;[apply under;exact previous|apply or_left|apply or_right].
   + eapply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|apply under;exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ (ArithmeticFusedOccurrenceCopySpineFrame.left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr0))].
   + assert(raw0:derives K0(raw(bound(obs(ArithmeticSelectedStampWitness.ren g X)))(table(obs(ArithmeticSelectedStampWitness.ren g X)))(Succ(bound(obs(ArithmeticSelectedStampWitness.ren g X))))))by(eapply ArithmeticHereditaryNormalSetup.original_model;lift m cx ArithmeticHereditaryNormalSetup.conditions_rename).
     assert(cb0:derives K0(raw(z 6)(z 7)(Succ(z 6))))by(rewrite(ez 6),(ez 7);pose(h:=and_left _ _ _ machine);lift m h ArithmeticCheckerFacts.model_rename).
     eapply right_equality;[|apply under;exact(and_left _ _ _ fn_inputs)].
     eapply(ArithmeticDevelopedStampedBudget.selected _ (src(ArithmeticSelectedStampWitness.ren g X))(box z)(z 23)(z 22)_ _ (z 1)(z 3)f(o 10)(o 9)(o 11)(z 20));
     [apply under;exact model|apply under;exact(and_right _ _ _ fn_inputs)|apply under;exact raw0|apply under;exact sm|apply under;exact cb0|apply under;exact child|eapply and_left;apply here].
 - eapply(finish _ _ _ _ _ _ _ _ _ _ _ fr0);eapply or_elim;[exact(imp_elim _ _ _ (under _ _ _ previous)child)|apply or_left,here|apply or_right].
   eapply transitive;[apply under;exact(and_left _ _ _ fn_inputs)|].
   eapply(ArithmeticDevelopedStampedBudget.app_label _ (src(ArithmeticSelectedStampWitness.ren g X))Zero(z 1)f(o 10)(o 9)(o 11)(z 20));
   [apply under;exact model|apply under;exact(and_right _ _ _ fn_inputs)|apply under,under;exact head|apply here].
Qed.
Theorem through G X e t T l u a (cx:derives G(ck(obs X)))(ranked:derives G(md(src X)))(selm:derives G(lm(e 23)(table(obs X))(Succ(bound(obs X)))(e 22)))
 (ct:derives G(chart X(e 0)))(machine:derives G(cm(box e)))(head:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(old:derives G(row X(e 0)(e 1)(e 2)t T l))
 (copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a))(sel0:derives G(selected e t l)):derives G(grade e l u).
Proof. exact(imp_elim _ _ _ (ArithmeticFusedOccurrenceCopySpineFold.through_checked G motive X e t T l u a cx ct machine(methods G X e cx ranked selm machine)head old copy)sel0). Qed.
End ArithmeticDevelopedLexicalSpineBudget.
Print Assumptions ArithmeticDevelopedLexicalSpineBudget.through.
