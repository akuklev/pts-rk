(** Recover the selected lambda's original dependent codomain and the
    typed body at the same mark and exact two grades as the caller read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepChain
 ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedRigidReturn ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedSelectedTypedMark ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticRankStampWitness ArithmeticRankedLookupInterfaces
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedEnvironmentSyntax ArithmeticFusedPathDeclarationNestedLambda ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSelectedBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation row:=ArithmeticRankedRedexCases.entry.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side. Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation width:=ArithmeticFusedSelectedTypedMark.width.
Local Ltac transfer:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Lemma observed_prices G q m w n u l A t g i0 al bl j0 h i j (mw:derives G(rank w))(mq:derives G(rank q))(old:derives G(read q m u l i j))
 (term0:derives G(Eq u(lam A t)))(stamp:derives G(Eq l(bind g i0 al bl)))(body:derives G(row w Zero(Succ n)t bl j0 h)):
 derives G(And(Eq i i0)(Eq j j0)).
Proof.
 pose(v:=fun k=>nth k[A;t;g;al;bl;Zero;h]Zero).
 assert(current:derives G(side(w 0)(w 1)n u l i0 j0 v 0))by(repeat first[exact term0|exact stamp|exact body|apply and_intro]).
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true q u l m i j);[exact old|].
 intros K f s ext fit seen.
 pose proof(ext _ current)as c;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in c.
 pose(model0:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext mw).
 pose(other:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext mq).
 exact(ArithmeticFusedOccurrenceCopySweepChain.same_entry K(ren f q)(ren f w)(rn f m)(rn f n)(rn f u)(rn f l)(rn f i)(rn f j)(rn f i0)(rn f j0)s 0(ren f v)0 other model0 seen c).
Qed.
Lemma prices G w n u l A t g i0 al bl j0 h i j (mw:derives G(rank w))(old:derives G(read w n u l i j))
 (term0:derives G(Eq u(lam A t)))(stamp:derives G(Eq l(bind g i0 al bl)))(body:derives G(row w Zero(Succ n)t bl j0 h)):
 derives G(And(Eq i i0)(Eq j j0)).
Proof. exact(observed_prices G w n w n u l A t g i0 al bl j0 h i j mw mw old term0 stamp body). Qed.

Definition data X Z n D u T l i j (s:nat->term):=And(Eq u(lam(s 0)(s 1)))(And(Eq T(pi(s 0)(s 4)))
 (And(Eq l(bind(s 6)i(s 7)(s 8)))(And(grades(obs X)n D(s 0)(s 4)(s 3)i(s 9)j)
 (And(ty(obs X)(Succ n)(xt D(s 0))(s 1)(s 4))(And(node X Z(Succ n)(xt D(s 0))(s 1)(s 4)(s 8))
 (row(src X)Zero(Succ n)(s 1)(s 8)j(s 11))))))).
Lemma shape_of_read G q m u l i j (r:derives G(read q m u l i j)):derives G(shape u).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true q u l m i j);[exact r|].
 intros K f s more fits fields;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;eapply and_left;exact fields.
Qed.

Theorem from_observer G q m X Z n D u T l i j B (table:derives G(chart X Z))(ranked:derives G(rank(src X)))(at0:derives G(node X Z n D u T l))
 (other:derives G(rank q))(rd:derives G(read q m u l i j))
 (go:forall K f s,mv G K f->(forall k,k<19->derives K(Le(s k)(width(rx f X))))->
 derives K(data(rx f X)(rn f Z)(rn f n)(rn f D)(rn f u)(rn f T)(rn f l)(rn f i)(rn f j)s)->derives K(rename_formula f B)):derives G B.
Proof.
 pose(literal:=shape_of_read G q m u l i j rd).
 eapply(ArithmeticFusedSelectedTypedMarkView.invert_bounded G X Z n D u T l B table at0).
 intros K f rule s ext fit en ed et eT el hdr kids.
 pose proof(ext _ literal)as hd;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in hd.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply imp_elim;[|exact hd];first[solve[eapply(ArithmeticDevelopedRigidReturn.not_lambda K TSort);[discriminate|exact et]]|solve[eapply(ArithmeticDevelopedRigidReturn.not_lambda K TVar);[discriminate|exact et]]|solve[eapply(ArithmeticDevelopedRigidReturn.not_lambda K TPi);[discriminate|exact et]]|solve[eapply(ArithmeticDevelopedRigidReturn.not_lambda K TApp);[discriminate|exact et]]]].
 pose(Y:=rx f X). pose(basic:=and_left _ _ _ hdr). pose(cal:=and_right _ _ _ hdr).
 pose(product:=transitivity _ _ _ _ eT(and_left _ _ _ cal)).
 assert(ctx:derives K(Eq(xt(rn f D)(s 0))(xt(s 18)(s 0))))by(apply ArithmeticBinaryConstructors.binary_equal;[exact ed|apply eq_reflexivity]).
 pose(depth:=successor _ _ _ en).
 assert(body:derives K(row(src Y)Zero(Succ(rn f n))(s 1)(s 8)(s 10)(s 11))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ cal))];transfer. }
 pose proof(ext _ rd)as rd1;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in rd1.
 pose(mw:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext ranked).
 pose(mq:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext other).
 pose(eq:=observed_prices K(ren f q)(rn f m)(src Y)(rn f n)(rn f u)(rn f l)(s 0)(s 1)(s 6)(s 5)(s 7)(s 8)(s 10)(s 11)(rn f i)(rn f j)mw mq rd1 et el body).
 pose(ei:=and_left _ _ _ eq). pose(ej:=and_right _ _ _ eq).
 eapply(go K f s ext fit);unfold data;apply and_intro;[exact et|apply and_intro;[exact product|apply and_intro;[|apply and_intro;[|apply and_intro;[|apply and_intro]]]]].
 - eapply transitivity;[exact el|];unfold bind;apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply symmetry;exact ei]|apply eq_reflexivity].
 - pose(ann:=ArithmeticFusedPathDeclarationNestedLambda.sorted_at K(obs Y)(s 17)(s 18)(rn f n)(rn f D)(s 0)(s 3)(s 5)(symmetry _ _ _ en)(symmetry _ _ _ ed)(and_left _ _ _ (and_right _ _ _ basic))).
   pose(cod:=ArithmeticFusedPathDeclarationNestedLambda.sorted_at K(obs Y)(Succ(s 17))(xt(s 18)(s 0))(Succ(rn f n))(xt(rn f D)(s 0))(s 4)(s 9)(s 10)(symmetry _ _ _ depth)(symmetry _ _ _ ctx)(and_left _ _ _ (and_right _ _ _ cal))).
   apply and_intro;apply and_intro;[exact(and_left _ _ _ ann)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ ann)];transfer|
   exact(and_left _ _ _ cod)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cod)];transfer].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ basic))];transfer.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];transfer.
 - eapply ArithmeticFactTransport.transport;[|exact body];transfer.
Qed.
Theorem from_read G X Z n D u T l i j B (table:derives G(chart X Z))(ranked:derives G(rank(src X)))(at0:derives G(node X Z n D u T l))
 (literal:derives G(shape u))(rd:derives G(read(src X)n u l i j))
 (go:forall K f s,mv G K f->(forall k,k<19->derives K(Le(s k)(width(rx f X))))->
 derives K(data(rx f X)(rn f Z)(rn f n)(rn f D)(rn f u)(rn f T)(rn f l)(rn f i)(rn f j)s)->derives K(rename_formula f B)):derives G B.
Proof. exact(from_observer G(src X)n X Z n D u T l i j B table ranked at0 ranked rd go). Qed.
End ArithmeticDevelopedSelectedBody.
Print Assumptions ArithmeticDevelopedSelectedBody.from_read.
Print Assumptions ArithmeticDevelopedSelectedBody.from_observer.
