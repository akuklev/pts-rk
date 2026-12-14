(** A sweep of the application of a zero-cap selected lambda uses its
    literal body and body stamp. Its substitution uses the swept argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticWorkerBodyParallelProgram ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedOccurrenceInduction ArithmeticFactTransport ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases
 ArithmeticFusedSymbolicZeroSweep ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticOccurrenceRouteAlternatives ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSelectedBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyInterface.language. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation md:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation row:=ArithmeticRankedRedexCases.entry. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation obs:=ArithmeticLiftedPassCases.observations.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation app:=(ArithmeticCheckerProgram.binary TApp). Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Ltac distinct E:=solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Lemma price G p n A B g a l b i j (read:derives G(rd p n(lam A B)(bind g a l b)i j)):derives G(Eq a i).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch lang G true p(lam A B)(bind g a l b)n i j);[exact read|].
 intros K f s ext bound side.
 pose proof(and_left _ _ _ (and_right _ _ _ side))as stamp.
 change(derives K(Eq(rn f(bind g a l b))(bind(s 2)(rn f i)(s 3)(s 4))))in stamp.
 unfold bind in stamp;rewrite !ArithmeticCallSyntax.pair_rename in stamp.
 eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.first;exact stamp.
Qed.
Theorem fire G p q depth n f x l b k u a g h i j X
 (pm:derives G(md p))(zero:derives G(row p Zero depth f l g h))(read:derives G(rd p depth f l i j))
 (qm:derives G(tables q))(edge:derives G(seen q n(app f x)(tag k l b)u a))
 (go:forall K z s,mv G K z->(forall c,c<ArithmeticLiftedPassProgram.arity beta->derives K(Le(s c)(rn z(q 0))))->
 derives K(Eq(s 0)(rn z n))->derives K(Eq(s 1)(rn z f))->derives K(Eq(s 2)(rn z x))->
 derives K(Eq(s 3)(rn z l))->derives K(Eq(s 4)(rn z b))->derives K(Eq(s 5)(rn z k))->
 derives K(Eq(s 12)(rn z u))->derives K(Eq(s 13)(rn z a))->derives K(obs(rr z q)beta s)->
 derives K(Eq(lam(s 7)(s 11))(rn z f))->derives K(Eq(bind(s 14)(s 15)(s 16)(s 17))(rn z l))->
 derives K(Eq(s 15)(rn z i))->derives K(rd(rr z p)(rn z depth)(lam(s 7)(s 11))(bind(s 14)(s 15)(s 16)(s 17))(rn z i)(rn z j))->
 derives K(rename_formula z X)):derives G X.
Proof.
 eapply(ArithmeticLiftedPassCases.invert_bounded G q n(app f x)(tag k l b)u a X qm edge).
 intros K z ext kind s bd en et el eu ea data.
 rewrite ArithmeticBinaryConstructors.binary_rename in et. unfold tag in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 destruct kind as [[]|[]|rigid|];try solve[distinct et].
 all:pose(first:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et);
 pose(label:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ el));
 pose proof(ext _ zero)as zr;unfold row in zr;rewrite ArithmeticRankedRedexProgram.fact_rename in zr;
 assert(zero0:derives K(row(rr z p)Zero(rn z depth)(s 1)(s 3)(rn z g)(rn z h)))by
 (eapply ArithmeticFactTransport.transport;[|exact zr];repeat first[split|apply eq_reflexivity|apply symmetry;exact first|apply symmetry;exact label|exact tt]);
 pose proof(ext _ qm)as tab;unfold tables in tab;rewrite ArithmeticLiftedPassProgram.model_ren in tab;
 pose(fixed:=ArithmeticFusedSymbolicZeroSweep.fixed K(rr z p)(rr z q)(rn z depth)(s 1)(s 3)(rn z g)(rn z h)(s 0)_ _
 (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext pm)zero0 tab(and_left _ _ _ data));
 pose(E:=transitivity _ _ _ _ (and_left _ _ _ fixed)first);pose(L:=transitivity _ _ _ _ (and_right _ _ _ fixed)label);
 pose proof(ext _ read)as prior;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in prior.
 - eapply(ArithmeticOccurrenceRouteAlternatives.open_branch lang K true(rr z p)(rn z f)(rn z l)(rn z depth)(rn z i)(rn z j));[exact prior|].
   intros J w v next _ side. pose proof(next _ E)as e;cbn[rename_formula]in e.
   pose(hd:=and_left _ _ _ side).
   destruct rigid;cbn[ArithmeticLiftedPassProgram.function ArithmeticWorkerBodyParallelProgram.rigid]in e;
   first[rewrite ArithmeticBinaryConstructors.binary_rename in e|rewrite ArithmeticArgumentPruning.unary_rename in e];
   pose(bad:=transitivity _ _ _ _ e hd);distinct bad.
 - pose(at0:=ArithmeticFusedOccurrenceCopyInterfaceUse.point K(rr z p)(rn z depth)(rn z f)(rn z l)(lam(s 7)(s 11))(bind(s 14)(s 15)(s 16)(s 17))(rn z i)(rn z j)E L prior).
   eapply(go K z s ext bd en first);[eapply ArithmeticBinaryConstructors.binary_second;exact et|exact label|
   do 2 eapply ArithmeticPairDeductions.second;exact el|eapply ArithmeticPairDeductions.first;exact el|exact eu|exact ea|exact data|exact E|exact L|
   eapply price;exact at0|exact at0].
Qed.
End ArithmeticDevelopedSelectedBeta.
Print Assumptions ArithmeticDevelopedSelectedBeta.fire.
