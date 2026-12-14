(** Use the original caller clock at the copied domain and under the dependent binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedOperandClock ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationSortRanks
 ArithmeticProductEndpointTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFusedSymbolicTargetWindow ArithmeticTypedSourceTransfer
 ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticNormalizedFacts ArithmeticGuardedPlateauDescent
 ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicReachedSort.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerProductClock ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticGreedyClassifierGrades.
Module ArithmeticDevelopedCallerComponentGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation prior:=ArithmeticFusedOperandQuery.prior. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation tickrow:=ArithmeticFusedOperandStamp.row.
Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.

(** The parent application already has both component occurrences at its
    predecessor. They suffice to read the operator classifier in the target. *)
Lemma at_components G Q K N F T R budget v r prev n k C D u U B a av b bv
 ur xl dl A xr dr H
 (res:sup G Q K N F T R budget v r)(prior:derives G(tickrow Q K N F v r prev))
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le prev(ord Q)))
 (dom:derives G(obs Q N prev(Succ n)C U(srt a)))(cod:derives G(obs Q N prev(Succ(Succ n))(xt C U)B(srt b)))
 (nv:derives G(num Q a av))(nw:derives G(num Q b bv))
 (sh:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]))
 (left:derives G(row K n k u U xl dl A))(right:derives G(row K(Succ n)(Succ k)ur B xr dr H)):
 derives G(grades(dst F T R)n D A H a av b bv).
Proof.
 pose(M:=dst F T R).
 pose(inc0:=ArithmeticFusedPathDeclarationProductRanks.incl res).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))).
 pose(da:=ArithmeticFusedOperandStamp.sorted_at G Q K N F T R budget v r prev U n k C D u a xl dl A res prior geo fit dom left).
 pose(dn:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u U xl dl A mk mm
 (ArithmeticFusedPathDeclarationProductRanks.ksize res)(ArithmeticFusedPathDeclarationProductRanks.paid res)left).
 pose(gu:=and_left _ _ _ (and_left _ _ _ dom)). pose(gb:=and_left _ _ _ (and_left _ _ _ cod)).
 pose(code0:=transitive _ _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res))(increasing 1150 G v)).
 pose(cc:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 gb)code0).
 assert(price:derives G(ArithmeticWorkerBodyLabelledLambda.sorted M n D A a av)).
 { apply and_intro;[exact da|eapply ArithmeticTypedSourceTransfer.numeric;[exact inc0|assumption]]. }
 pose(kids:=ArithmeticFusedOperandScene.extend G Q K N F T R budget v r n k C D u U A xl dl ur(srt a)a av res geo cc gu left sh dn price).
 apply and_intro;[exact price|apply and_intro].
 - exact(ArithmeticFusedOperandStamp.sorted_at G Q K N F T R budget v r prev B(Succ n)(Succ k)(xt C U)(xt D A)ur b xr dr H res prior kids fit cod right).
 - eapply ArithmeticTypedSourceTransfer.numeric;[exact inc0|assumption].
Qed.

Theorem at_rows G Q K N F T R budget v r prev n k C D u U B X a av b bv c cv
 ur xl dl A xr dr H
 (res:sup G Q K N F T R budget v r)(prior:derives G(tickrow Q K N F v r prev))
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le prev(ord Q)))
 (source:derives G(src Q N prev(Succ n)C U B X a av b bv c cv))
 (sh:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]))
 (left:derives G(row K n k u U xl dl A))(right:derives G(row K(Succ n)(Succ k)ur B xr dr H)):
 derives G(grades(dst F T R)n D A H a av b bv).
Proof.
 eapply(at_components G Q K N F T R budget v r prev n k C D u U B a av b bv ur xl dl A xr dr H res prior geo fit);[| |field source|field source|exact sh|exact left|exact right].
 all:apply ArithmeticFusedPathDeclarationApplicationSource.together;field source.
Qed.

Definition earlier Q K N F v r tick:=ArithmeticInductionSyntax.before(ArithmeticFusedOperandStamp.property Q K N F v r)tick.
Lemma earlier_ren Q K N F v r tick f:rename_formula f(earlier Q K N F v r tick)=
 earlier(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f tick).
Proof.
 unfold earlier;rewrite ArithmeticInductionSyntax.before_rename;f_equal.
 unfold ArithmeticFusedOperandStamp.property;rewrite ArithmeticFusedOperandStamp.row_ren,!parameters_shift,ArithmeticTypingOffsetParameters.parameters_shift,ArithmeticFusedOperandQuery.shift.
 apply ArithmeticFusedOperandStamp.row_ext;intros i _;apply ArithmeticFusedOperandQuery.shift.
Qed.

Definition answer G Q M tick n C D U B A H grade Z:=forall J f prev a i b j c cv oldsort,mv G J f->
 derives J(Eq(rn f tick)(Succ(Succ prev)))->derives J(Eq(rn f grade)cv)->
 derives J(src(rename_parameters f Q)(rename_parameters f Q)prev(Succ(rn f n))(rn f C)(rn f U)(rn f B)(srt oldsort)a i b j c cv)->
 derives J(grades(rename_parameters f M)(rn f n)(rn f D)(rn f A)(rn f H)a i b j)->derives J(rename_formula f Z).

Lemma at_tick G Q K F T R budget v r tick n k C D u fn x classifier U B code grade
 ur xl dl A xr dr H Z
 (res:sup G Q K Q F T R budget v r)(past:derives G(earlier Q K Q F v r tick))
 (fit:derives G(Le tick(ord Q)))(app0:derives G(obs Q Q tick(Succ n)C(binary TApp fn x)classifier))
 (shape:derives G(Eq classifier(pi U B)))(price:derives G(ArithmeticWorkerBodyLabelledLambda.sorted Q(Succ n)C classifier code grade))
 (geo:derives G(scene Q F v r n k C D u))(sh:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]))
 (left:derives G(row K n k u U xl dl A))(right:derives G(row K(Succ n)(Succ k)ur B xr dr H))
 (go:answer G Q(dst F T R)tick n C D U B A H grade Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedCallerProductClock.at_clock G Q tick(Succ n)C fn x classifier U B code grade Z
 (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))fit app0 shape price).
 intros J f prev a i b j c cv oldsort ext ages total fields0.
 pose(Q1:=rename_parameters f Q);pose(K1:=rename_parameters f K);pose(F1:=Oren f F).
 pose(rr0:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ ext res).
 pose proof(ext _ past)as earlier0;rewrite earlier_ren in earlier0.
 assert(strict:derives J(Le(Succ prev)(rn f tick)))by(eapply right_equality;[apply symmetry;exact ages|apply ArithmeticOrderDeductions.successor_right,reflexive]).
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ earlier0 strict)as before0;rewrite ArithmeticFusedOperandStamp.inst_row in before0.
 assert(lim:derives J(Le prev(ord Q1)))by(eapply ArithmeticCallBounds.forget_successor;eapply transitive;[exact strict|exact(ext _ fit)]).
 apply(go J f prev a i b j c cv oldsort ext ages total fields0).
 eapply(at_rows J Q1 K1 Q1 F1(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)prev(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f U)(rn f B)(srt oldsort)a i b j c cv
 (rn f ur)(rn f xl)(rn f dl)(rn f A)(rn f xr)(rn f dr)(rn f H)rr0 before0).
 - lift ext geo ArithmeticFusedOperandScene.scene_ren.
 - exact lim.
 - exact fields0.
 - lift ext sh fact_rename.
 - lift ext left ArithmeticCapturedBinderRows.row_ren.
 - lift ext right ArithmeticCapturedBinderRows.row_ren.
Qed.

End ArithmeticDevelopedCallerComponentGrades.
Print Assumptions ArithmeticDevelopedCallerComponentGrades.at_rows.
Print Assumptions ArithmeticDevelopedCallerComponentGrades.at_tick.
