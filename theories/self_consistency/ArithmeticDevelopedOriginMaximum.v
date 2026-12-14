(** The rank of the signed source of a changing firing is exactly the
    maximum prescribed by its two original classifier queries. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallArguments ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticRankedRedexCases
 ArithmeticRankedRedexProgram ArithmeticRankedGradeFunctionality ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedCallerProductTyping ArithmeticMaximumFunctionality ArithmeticFusedSelectedQuery ArithmeticFusedSelectedIndexedQuery
 ArithmeticFusedSelectedQueryTable ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedApplicationOrigin ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedSourceChecks ArithmeticDevelopedFiringApplication ArithmeticDevelopedFiringOrigin ArithmeticDevelopedPathInvariant ArithmeticUniformStampObservers
 ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOriginMaximum.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation entry:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation condition:=ArithmeticHereditaryNormalSetup.conditions.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation maximum X i j g:=(ArithmeticCheckerFacts.fact(ArithmeticHereditaryNormalSetup.syntax_table(obs X))(Succ(ArithmeticHereditaryNormalSetup.syntax_bound(obs X))) Maximum [Succ i;j;g]).
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point. Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Lemma at_node G X n D f x L R o l i j ca cb g h (ck:derives G(condition(obs X)))(md:derives G(model(src X)))
 (old:derives G(original X n D f x(pi L R)o))(names:derives G(grades(obs X)n D L R ca i cb j))
 (tag:derives G(Eq l(ArithmeticFusedSelectedApplication.label o)))(stored:derives G(entry(src X)Zero n(app f x)l g h)):derives G(maximum X i j g).
Proof.
 pose(parts:=and_left _ _ _ (and_right _ _ _ old));pose(marked:=and_right _ _ _ (and_right _ _ _ old)).
 pose(pay:=and_left _ _ _ (and_right _ _ _ marked)). pose(rank0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ pay))).
 assert(same:derives G(entry(src X)Zero n(app f x)(ArithmeticFusedSelectedApplication.label o)g h))by(eapply ArithmeticFactTransport.transport;[|exact stored];eqs).
 pose(value:=ArithmeticRankedGradeFunctionality.unique G(src X)(src X)Zero n Zero n(app f x)(ArithmeticFusedSelectedApplication.label o)(o 5)Zero g h md md rank0 same).
 assert(typ:derives G(sorted(obs X)n D(pi L R)(o 4)(o 5)))by(apply and_intro;field parts).
 pose(law:=ArithmeticFusedCallerProductTyping.maximum G(obs X)(obs X)n D L R ca i cb j(o 4)(o 5)ck ck ltac:(field parts)typ names).
 eapply ArithmeticFactTransport.transport;[|exact law];eqs.
Qed.
Lemma signed_app G X Z n D t L R l ca i cb j g h (ck:derives G(condition(obs X)))(md:derives G(model(src X)))(table:derives G(chart X Z))
 (row:derives G(signed X Z n D t(pi L R)l))(active:derives G(shape false t))(names:derives G(grades(obs X)n D L R ca i cb j))
 (stored:derives G(entry(src X)Zero n t l g h)):derives G(maximum X i j g).
Proof.
 eapply(ArithmeticDevelopedApplicationOrigin.open_app G t _ active);intros K f fn arg mv lit;rewrite ArithmeticCheckerFacts.fact_rename.
 pose(Y:=rx f X). pose proof(mv _ row)as rr;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in rr.
 assert(rr0:derives K(signed Y(rn f Z)(rn f n)(rn f D)(app fn arg)(pi(rn f L)(rn f R))(rn f l)))by(eapply ArithmeticFactTransport.transport;[|exact rr];eqs).
 assert(gs:derives K(grades(obs Y)(rn f n)(rn f D)(rn f L)(rn f R)(rn f ca)(rn f i)(rn f cb)(rn f j)))by(lift mv names ArithmeticRankedLookupInterfaces.grades_ren).
 pose proof(mv _ stored)as ro;unfold entry in ro;rewrite ArithmeticRankedRedexProgram.fact_rename in ro.
 assert(ro0:derives K(entry(src Y)Zero(rn f n)(app fn arg)(rn f l)(rn f g)(rn f h)))by(eapply ArithmeticFactTransport.transport;[|exact ro];eqs).
 eapply(ArithmeticFusedSelectedTypedMarkView.application K Y(rn f Z)(rn f n)(rn f D)fn arg(pi(rn f L)(rn f R))(rn f l)_ ltac:(lift mv table ArithmeticFusedSelectedTypedMarkTable.model_ren)rr0).
 intros J k o more tag orig left right;rewrite ArithmeticCheckerFacts.fact_rename;rewrite ArithmeticBinaryConstructors.binary_rename in orig.
 assert(ck0:derives K(condition(obs Y)))by(lift mv ck ArithmeticHereditaryNormalSetup.conditions_rename).
 assert(md0:derives K(model(src Y)))by(unfold model in md|-*;lift mv md ArithmeticRankedRedexProgram.model_rename).
 eapply(at_node J(rx k Y)_ _ _ _ _ _ o _ _ _ (rn k(rn f ca))(rn k(rn f cb)) _ (rn k(rn f h)));
 [lift more ck0 ArithmeticHereditaryNormalSetup.conditions_rename|unfold model in md0|-*;lift more md0 ArithmeticRankedRedexProgram.model_rename|exact orig|lift more gs ArithmeticRankedLookupInterfaces.grades_ren|exact tag|].
 pose proof(more _ ro0)as z;unfold entry in z;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
Qed.
Theorem at_return G X Z P w Q U D V T oh th p q s n t l u a i j
 (allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(code n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:ArithmeticDevelopedPathInvariant.bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u)):derives G(maximum X i j(s 16)).
Proof.
 pose(active:=ArithmeticDevelopedFiringApplication.source G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(matrix:=and_left _ _ _ hit). pose(data:=and_left _ _ _ (and_right _ _ _ matrix)). pose(grade:=and_right _ _ _ (and_right _ _ _ matrix)).
 assert(tables:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field allow).
 pose(max0:=signed_app G X Z(s 0)(s 1)(s 6)(s 10)(s 11)(s 7)(s 12)(s 13)(s 14)(s 15)(s 16)(s 17)
 ltac:(field allow)(and_left _ _ _ tables)ltac:(field allow)(and_left _ _ _ (and_right _ _ _ data))active grade ltac:(field(and_right _ _ _ data))).
 pose(key:=and_left _ _ _ matrix). pose(fields:=ArithmeticCallArguments.argument G Context Context[Zero;s 4;s 8;s 9;i;j][Zero;s 4;s 8;s 9;s 13;s 15]).
 eapply ArithmeticFactTransport.transport;[|exact max0];repeat first[split|exact tt|apply eq_reflexivity|apply successor;apply symmetry;exact(fields 4 key)|apply symmetry;exact(fields 5 key)].
Qed.
End ArithmeticDevelopedOriginMaximum.
Print Assumptions ArithmeticDevelopedOriginMaximum.at_return.
