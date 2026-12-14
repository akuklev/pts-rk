(** A lexical selection fixes the grade of a selected variable in its
    signed function row. Every original application pays its result from
    its function grade. A proper operator's stamp exposes the same grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedGradeFunctionality ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage
 ArithmeticHereditaryNormalSetup ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedCopiedSpineGrade ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedApplicationOrigin
 ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopyChoice ArithmeticSelectedLambdaComparison ArithmeticOriginalApplicationOccurrences ArithmeticRankStampWitness
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedStampedBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation md:=ArithmeticRankedRedexCases.model_at. Local Abbreviation mark:=ArithmeticRankedRedexCases.entry. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation price:=ArithmeticFusedCopiedSpineGrade.price. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation app:=(binary TApp).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation raw:=ArithmeticCheckerFacts.model. Local Abbreviation tag:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation lex:=ArithmeticSelectedStampProgram.selected. Local Abbreviation lm:=ArithmeticSelectedStampProgram.model. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Lemma caller G X n D f x T o (source:derives G(orig X n D f x T o)):
 derives G(And(Le(o 5)(o 9))(mark(src X)Zero n f(o 10)(o 9)(o 11))).
Proof.
 pose(m:=and_right _ _ _ (and_right _ _ _ source)). pose(c:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ m))).
 apply and_intro;[field(and_left _ _ _ m)|exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ c)))].
Qed.
Lemma selected G p cb V Z W R n k f l g h a (pm:derives G(md p))(row:derives G(mark p Zero n f l g h))(raw0:derives G(raw W R(Succ W)))
 (m:derives G(lm V R(Succ W)Z))(copy_raw:derives G(raw(cb 0)(cb 1)(Succ(cb 0))))(marked:derives G(lex Z V n k f l a))(chosen:derives G(picked cb k f)):derives G(Eq g a).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true cb k f Zero Zero Zero);[exact chosen|].
 intros K z v mv _ site;pose(P:=rr z p). pose(t:=and_left _ _ _ site). pose(num:=and_right _ _ _ site).
 pose proof(mv _ marked)as sl;rewrite ArithmeticSelectedStampProgram.selected_rename in sl.
 pose proof(mv _ row)as known;unfold mark in known;rewrite ArithmeticRankedRedexProgram.fact_rename in known.
 pose proof(mv _ m)as lm0;rewrite ArithmeticSelectedStampProgram.model_rename in lm0.
 pose proof(mv _ raw0)as rm0;rewrite ArithmeticCheckerFacts.model_rename in rm0.
 pose proof(mv _ copy_raw)as cm0;rewrite ArithmeticCheckerFacts.model_rename in cm0.
 pose(name:=v 0). assert(selection:derives K(lex(rn z Z)(rn z V)(rn z n)(rn z k)(unary TVar name)(rn z l)(rn z a)))by(eapply ArithmeticFactTransport.transport;[|exact sl];repeat first[split|exact tt|apply eq_reflexivity|exact t]).
 pose(eq:=ArithmeticSelectedStampViews.variable_across K(rn z V)(rn z Z)(rn z W)(rn z R)(rn z(cb 0))(rn z(cb 1))(rn z n)(rn z k)name(rn z l)(rn z a)rm0 cm0 lm0 selection num).
 pose(s:=fun j=>nth j[Zero;rn z n;name;rn z l]Zero).
 eapply transitivity;[apply symmetry;exact(ArithmeticRankedGradeFunctionality.against K P Zero(rn z n)(rn z f)(rn z l)(rn z g)(rn z h)(ArithmeticRankedRedexProgram.Leaf true)s
 (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv pm)known(symmetry _ _ _ t)(eq_reflexivity _ _))|exact eq].
Qed.
Lemma app_label G p d n t l g h a (pm:derives G(md p))(row:derives G(mark p d n t l g h))(head:derives G(shape false t))(fund:derives G(price l a)):derives G(Le g a).
Proof.
 eapply(ArithmeticDevelopedApplicationOrigin.open_app G t _ head);intros K f fn arg m eq;pose(P:=rr f p).
 pose proof(m _ row)as old;unfold mark in old;rewrite ArithmeticRankedRedexProgram.fact_rename in old.
 assert(lit:derives K(mark P(rn f d)(rn f n)(app fn arg)(rn f l)(rn f g)(rn f h)))by(eapply ArithmeticFactTransport.transport;[|exact old];repeat first[split|exact tt|apply eq_reflexivity|exact eq]).
 eapply(ArithmeticRankedRedexCases.invert K P _ _ _ _ _ _ _ (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ m pm)lit).
 intros J z v k s bound ed en et el eg eh test children;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct k as [[]|[]|b];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose(o:=fun k=>match k with 5=>s 10|10=>s 4|_=>s 5 end).
 pose proof(m _ fund)as f1;rewrite ArithmeticFusedCopiedSpineGrade.price_ren in f1;pose proof(v _ f1)as f2;rewrite ArithmeticFusedCopiedSpineGrade.price_ren in f2.
 eapply left_equality;[exact eg|exact(ArithmeticFusedCopiedSpineGrade.read J _ o _ (symmetry _ _ _ el)f2)].
Qed.
End ArithmeticDevelopedStampedBudget.
Print Assumptions ArithmeticDevelopedStampedBudget.selected.
Print Assumptions ArithmeticDevelopedStampedBudget.app_label.
