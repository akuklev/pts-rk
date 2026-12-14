(** The strict return induction consumes two reads. Obtain them at the
    actual raw substitutions from their clocked source bookings, then query
    the induction in its original pair of finite checkers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram
 ArithmeticCapturedBinderRows ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticFusedReturnGradeInduction ArithmeticFusedSortGradeInduction
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSortRanks ArithmeticTypingRowDescent ArithmeticTypingOffsetParameters ArithmeticFusedReturnLeaves ArithmeticFusedExposedCalleeRow ArithmeticFusedMarkedCallee ArithmeticFusedCalleeProductRead ArithmeticFusedZeroHead ArithmeticBinaryConstructors
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda ArithmeticFusedZeroSelection
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments
 ArithmeticLocalAssignments ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticTypedSourceParallelContractum
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyPolicy ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticDevelopedBookedChart ArithmeticParallelPassBounds ArithmeticDevelopedCompactPackage ArithmeticDevelopedPhysicalOperandSource
 ArithmeticDevelopedRegisteredRead ArithmeticDevelopedQueryInclusion ArithmeticFusedSelectedOperandLookup ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedIndexedRead ArithmeticFusedSelectedIndexedEndpoint ArithmeticDevelopedParentCallee ArithmeticPrefixRules ArithmeticFactTransport ArithmeticTermTowerBounds ArithmeticLiftedPassConstructors ArithmeticDevelopedSelectedContractum ArithmeticFusedSymbolicClassifierAdvance ArithmeticTypedSourceApplicationReadback ArithmeticReadbackWitness
 ArithmeticDevelopedPhysicalOperandTransport ArithmeticDevelopedPhysicalOperandWorker ArithmeticNeutralClassifierReadback ArithmeticArgumentPruning.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticDevelopedPhysicalOperandPredecessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior. Local Abbreviation sorts:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation sb:=ArithmeticFusedCalleeProductRead.bounds.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation booked:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation ctrl:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation physical:=ArithmeticDevelopedPhysicalOperandWorker.source_row.
Local Abbreviation prices:=ArithmeticDevelopedPhysicalOperandWorker.prices. Local Abbreviation paid:=ArithmeticDevelopedPhysicalOperandTransport.receipt.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation readable:=ArithmeticTypedSourceApplicationReadback.readable.

(** Both witnesses occur in the ReadN fact. The raw substitution value x
    is fixed before either the elapsed time or the endpoint is known. *)
Definition observed K n z t x:=ArithmeticBoundedQuantifierBlocks.exists_block 2(normal_bound K)
 (row(up_parameters 2 K)(up 2 n)Zero(up 2 z)(up 2 t)(up 2 x)(Var 1)(Var 0)).
Lemma observed_ren K n z t x f:rename_formula f(observed K n z t x)=observed(rename_parameters f K)(rn f n)(rn f z)(rn f t)(rn f x).
Proof. unfold observed;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticCapturedBinderRows.row_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub K n z t x h y f:subst_formula f(row K n Zero z t x h y)=
 row(subst_parameters f K)(subst_term f n)Zero(subst_term f z)(subst_term f t)(subst_term f x)(subst_term f h)(subst_term f y).
Proof. unfold row;cbn[subst_formula];rewrite fact_subst,ArithmeticTypedSourcePackets.read_subst;reflexivity. Qed.
Lemma pack G K n z t x h y (r:derives G(row K n Zero z t x h y)):derives G(observed K n z t x).
Proof. unfold observed;eapply(ArithmeticWitnessAssignments.witnesses G 2 _ _ (fun j=>match j with 0=>y|_=>h end)).
 - intros [|j] fit;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ r))|
   exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2(and_right _ _ _ r))].
 - rewrite row_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact r.
Qed.
Theorem at_clock G K R P e mid len v pass p cap n z t x mark grade flag
 (q:=ctrl(dst v)pass)(start:derives G(booked p q cap n x mark grade flag))(tree:derives G(good R p n x mark))
 (window:ArithmeticProjectedSweepWindow.paid G e mid len v)(tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (nn:derives G(Le n(src mid)))(raw:ArithmeticProjectedRawInput.value G(src mid)n Zero z t x)(deadline:derives G(Le cap len))
 (perm:derives G(ArithmeticUniformSweepSite.allowed P p q))(alg:ArithmeticUniformSweepProvenance.rules(clocked R P))
 (mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K)):derives G(observed K n z t x).
Proof. eapply(ArithmeticDevelopedPhysicalOperandSource.from_booking G K R P e mid len v pass p cap n x mark grade flag Zero z t _
 start tree window tables nn raw deadline perm alg mk fund).
 intros J f h y m r;rewrite observed_ren;eapply pack;exact r. Qed.

Lemma open_one G K n z t x Z (r:derives G(observed K n z t x))(go:forall J f h y,mv G J f->
 derives J(row(rename_parameters f K)(rn f n)Zero(rn f z)(rn f t)(rn f x)h y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun j=>2+j)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
Lemma both G K n z t C x u Z (b:derives G(observed K n z t x))(c:derives G(observed K n z C u))
 (go:forall J f h y d V,mv G J f->derives J(row(rename_parameters f K)(rn f n)Zero(rn f z)(rn f t)(rn f x)h y)->
 derives J(row(rename_parameters f K)(rn f n)Zero(rn f z)(rn f C)(rn f u)d V)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(open_one G K n z t x Z b);intros J f h y m b0.
 eapply(open_one J(rename_parameters f K)(rn f n)(rn f z)(rn f C)(rn f u)_ ltac:(lift m c observed_ren)).
 intros L g d V last c0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(last _ b0)as b1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in b1.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in c0.
 exact(go L _ (rn g h)(rn g y)d V(ArithmeticSourceStageSelection.compose _ _ _ _ _ m last)b1 c0).
Qed.
Lemma copy G K M n z t x h y (up0:derives G(inc K M))(r:derives G(row K n Zero z t x h y)):derives G(row M n Zero z t x h y).
Proof. apply and_intro;[eapply ArithmeticTypedSourceTransfer.numeric;[exact up0|exact(and_left _ _ _ r)]|
 eapply ArithmeticTypedSourceTransfer.auxiliary;[exact up0|exact(and_right _ _ _ r)]]. Qed.

(** Use the independently observed sort of the returned classifier.
    Its code and grade may differ syntactically from the original ones.
    The strict sort predecessor identifies them; the proper predecessor
    then types the subject at that exact classifier. *)
Lemma lower_from_reads G K M b parent n D A t C z ca i cb j x h y u d V a k
 (mm:derives G(conditions M))(up0:derives G(inc K M))(space:derives G(ArithmeticFusedExposedCalleeRow.space b M))
 (limits:sb G b[n;D;z;A;j])(rk:derives G(Le(normal_bound K)b))
 (formation:derives G(formed M n D A t C ca i cb j))(ep:derives G(typed M n D z A))
 (seen:derives G(sorted M n D V a k))(sort_prior:ArithmeticDevelopedLowerSortReturn.witness G M parent)
 (strict:derives G(Le(Succ i)parent))(br:derives G(row K n Zero z t x h y))(cr:derives G(row K n Zero z C u d V)):
 derives G(lower M(slots n D z A C y V ca i cb j)t x h u d).
Proof.
 pose(s:=slots n D z A C y V ca i cb j).
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A C mm(and_left _ _ _ formation)).
 pose(bf:=and_right _ _ _ formation). pose(gr:=and_left _ _ _ bf). pose(body:=and_right _ _ _ bf).
 pose(dom:=and_left _ _ _ gr). pose(cod:=and_right _ _ _ gr).
 pose(br1:=copy G K M n z t x h y up0 br). pose(cr1:=copy G K M n z C u d V up0 cr).
 assert(entry:derives G(ArithmeticFusedMarkedCallee.inputs M s t x h u d)).
 { apply and_intro;[apply and_intro;[exact ep|apply and_intro;[apply and_intro;[exact(and_left _ _ _ dom)|exact(and_left _ _ _ norms)]|exact(and_right _ _ _ dom)]]|
   apply and_intro;[exact body|apply and_intro;[apply and_intro;[exact(and_left _ _ _ cod)|exact(and_right _ _ _ norms)]|
   apply and_intro;[exact(and_right _ _ _ cod)|apply and_intro;[exact br1|exact cr1]]]]]. }
 pose(coeff:=fun x0 h0 z0 (r:derives G(ArithmeticTypedSourcePackets.read K n x0 h0 z0))=>
   transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 r)rk).
 assert(fit:sb G b[s 0;s 1;s 2;s 3;s 5;s 6;s 10]).
 { intros [|[|[|[|[|[|[|idx]]]]]]];cbn[nth];[exact(limits 0)|exact(limits 1)|exact(limits 2)|exact(limits 3)|
   exact(coeff x h y(and_right _ _ _ br))|exact(coeff u d V(and_right _ _ _ cr))|exact(limits 4)|destruct idx;apply zero]. }
 exact(ArithmeticFusedExposedCalleeRow.from_sorted_using G M b s t x h u d a k parent mm space fit entry seen sort_prior strict).
Qed.

Theorem from_rows_using G K M N b parent n D A t C z ca i cb j x h y u d V a k
 (mm:derives G(conditions M))(up0:derives G(inc K M))(space:derives G(ArithmeticFusedExposedCalleeRow.space b M))
 (limits:sb G b[n;D;z;A;j])(rk:derives G(Le(normal_bound K)b))
 (formation:derives G(formed M n D A t C ca i cb j))(ep:derives G(typed M n D z A))
 (seen:derives G(sorted M n D V a k))(sort_prior:ArithmeticDevelopedLowerSortReturn.witness G M parent)(proper:derives G(prior M N parent))
 (strict:derives G(Le(Succ i)parent))(br:derives G(row K n Zero z t x h y))(cr:derives G(row K n Zero z C u d V)):
 derives G(And(lower M(slots n D z A C y V ca i cb j)t x h u d)(ty N n D y V)).
Proof.
 pose(typedrow:=lower_from_reads G K M b parent n D A t C z ca i cb j x h y u d V a k mm up0 space limits rk formation ep seen sort_prior strict br cr).
 exact(and_intro _ _ _ typedrow(ArithmeticFusedReturnGradeInduction.lower G M N parent (slots n D z A C y V ca i cb j) t x h u d proper strict typedrow)).
Qed.
Theorem from_rows G K M N b parent n D A t C z ca i cb j x h y u d V a k
 (mm:derives G(conditions M))(up0:derives G(inc K M))(space:derives G(ArithmeticFusedExposedCalleeRow.space b M))
 (limits:sb G b[n;D;z;A;j])(rk:derives G(Le(normal_bound K)b))
 (formation:derives G(formed M n D A t C ca i cb j))(ep:derives G(typed M n D z A))
 (seen:derives G(sorted M n D V a k))(sort_prior:derives G(sorts M parent))(proper:derives G(prior M N parent))
 (strict:derives G(Le(Succ i)parent))(br:derives G(row K n Zero z t x h y))(cr:derives G(row K n Zero z C u d V)):
 derives G(And(lower M(slots n D z A C y V ca i cb j)t x h u d)(ty N n D y V)).
Proof. eapply(from_rows_using G K M N b parent n D A t C z ca i cb j x h y u d V a k);first[exact(ArithmeticDevelopedLowerSortReturn.BySort sort_prior)|assumption]. Qed.

Definition accountable G K M N Dst v n D phys z A t C y0 V0 ca i cb j x u Z:=
 forall J f h y d V,mv G J f->
 derives J(row(rename_parameters f K)(rn f n)Zero(rn f z)(rn f t)(rn f x)h y)->
 derives J(row(rename_parameters f K)(rn f n)Zero(rn f z)(rn f C)(rn f u)d V)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f phys)(rn f t)(rn f y0)y)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f phys)(rn f C)(rn f V0)V)->
 (forall a k,derives J(sorted(rename_parameters f M)(rn f n)(rn f D)V a k)->
 derives J(And(lower(rename_parameters f N)(slots(rn f n)(rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f t)(rn f x)h(rn f u)d)
              (ty(rename_parameters f N)(rn f n)(rn f D)y V)))->derives J(rename_formula f Z).

Theorem at_sources_using G K M N P Dst W R S T v b bound parent n D phys z A t C y0 V0 ca i cb j x u Z
 (mm:derives G(conditions M))(km:derives G(inc K M))(mn:derives G(inc M N))(space:derives G(ArithmeticFusedExposedCalleeRow.space bound M))
 (limits:sb G bound[n;D;z;A;j])(rk:derives G(Le(normal_bound K)bound))(formation:derives G(formed M n D A t C ca i cb j))(ep:derives G(typed M n D z A))
 (sort_prior:ArithmeticDevelopedLowerSortReturn.witness G M parent)(proper:derives G(prior M N parent))(strict:derives G(Le(Succ i)parent))
 (cash:derives G(prices P K Dst v b))(body:derives G(physical P W R b n phys t y0 z))(cod:derives G(physical P S T b n phys C V0 z))
 (scb:derives G(observed K n z t x))(scc:derives G(observed K n z C u))
 (go:accountable G K M N Dst v n D phys z A t C y0 V0 ca i cb j x u Z):derives G Z.
Proof.
 eapply(both G K n z t C x u Z scb scc);intros J f h y d V m br cr.
 pose(K1:=rename_parameters f K);pose(M1:=rename_parameters f M);pose(N1:=rename_parameters f N).
 apply(go J f h y d V m br cr).
 - eapply(ArithmeticDevelopedPhysicalOperandWorker.pull J(rename_parameters f P)K1(rename_parameters f Dst)(rn f W)(rn f R)
   (rn f v)(rn f b)(rn f n)(rn f phys)(rn f t)(rn f y0)(rn f z)y ltac:(lift m cash ArithmeticDevelopedPhysicalOperandWorker.prices_ren)
   ltac:(lift m body ArithmeticDevelopedPhysicalOperandWorker.source_row_ren)).
   eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ br)|exact(and_right _ _ _ br)].
 - eapply(ArithmeticDevelopedPhysicalOperandWorker.pull J(rename_parameters f P)K1(rename_parameters f Dst)(rn f S)(rn f T)
   (rn f v)(rn f b)(rn f n)(rn f phys)(rn f C)(rn f V0)(rn f z)V ltac:(lift m cash ArithmeticDevelopedPhysicalOperandWorker.prices_ren)
   ltac:(lift m cod ArithmeticDevelopedPhysicalOperandWorker.source_row_ren)).
   eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ cr)|exact(and_right _ _ _ cr)].
 - intros a k seen.
   pose proof(m _ formation)as cf;unfold formed,ArithmeticFusedRetainedCalleeFormation.certified in cf;
   cbn[rename_formula]in cf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren in cf.
   assert(sizes:sb J(rn f bound)[rn f n;rn f D;rn f z;rn f A;rn f j]).
   {intros [|[|[|[|[|l]]]]];[exact(m _ (limits 0))|exact(m _ (limits 1))|exact(m _ (limits 2))|exact(m _ (limits 3))|exact(m _ (limits 4))|destruct l;apply zero]. }
   pose(answer:=from_rows_using J K1 M1 N1(rn f bound)(rn f parent)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f z)
    (rn f ca)(rn f i)(rn f cb)(rn f j)(rn f x)h y(rn f u)d V a k ltac:(lift m mm conditions_rename)
    ltac:(lift m km ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m space ArithmeticFusedExposedCalleeRow.space_ren)
    sizes(m _ rk)cf ltac:(lift m ep ArithmeticFusedCompactVariableOrigin.typed_ren)seen (ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m sort_prior)
    ltac:(lift m proper ArithmeticFusedReturnGradeInduction.prior_ren)(m _ strict)br cr).
   apply and_intro;[eapply ArithmeticFusedReturnLeaves.promote;[lift m mn ArithmeticTypedSourceTransfer.includes_rename|exact(and_left _ _ _ answer)]|exact(and_right _ _ _ answer)].
Qed.
Theorem at_sources G K M N P Dst W R S T v b bound parent n D phys z A t C y0 V0 ca i cb j x u Z
 (mm:derives G(conditions M))(km:derives G(inc K M))(mn:derives G(inc M N))(space:derives G(ArithmeticFusedExposedCalleeRow.space bound M))
 (limits:sb G bound[n;D;z;A;j])(rk:derives G(Le(normal_bound K)bound))(formation:derives G(formed M n D A t C ca i cb j))(ep:derives G(typed M n D z A))
 (sort_prior:derives G(sorts M parent))(proper:derives G(prior M N parent))(strict:derives G(Le(Succ i)parent))
 (cash:derives G(prices P K Dst v b))(body:derives G(physical P W R b n phys t y0 z))(cod:derives G(physical P S T b n phys C V0 z))
 (scb:derives G(observed K n z t x))(scc:derives G(observed K n z C u))
 (go:accountable G K M N Dst v n D phys z A t C y0 V0 ca i cb j x u Z):derives G Z.
Proof. eapply(at_sources_using G K M N P Dst W R S T v b bound parent n D phys z A t C y0 V0 ca i cb j x u Z);first[exact(ArithmeticDevelopedLowerSortReturn.BySort sort_prior)|assumption]. Qed.
Theorem at_sources_from_return G K M N P Dst W R S T v b bound parent n D phys z A t C y0 V0 ca i cb j x u Z
 (mm:derives G(conditions M))(km:derives G(inc K M))(mn:derives G(inc M N))(space:derives G(ArithmeticFusedExposedCalleeRow.space bound M))
 (limits:sb G bound[n;D;z;A;j])(rk:derives G(Le(normal_bound K)bound))(formation:derives G(formed M n D A t C ca i cb j))(ep:derives G(typed M n D z A))
 (proper:derives G(prior M N parent))(strict:derives G(Le(Succ i)parent))
 (cash:derives G(prices P K Dst v b))(body:derives G(physical P W R b n phys t y0 z))(cod:derives G(physical P S T b n phys C V0 z))
 (scb:derives G(observed K n z t x))(scc:derives G(observed K n z C u))
 (go:accountable G K M N Dst v n D phys z A t C y0 V0 ca i cb j x u Z):derives G Z.
Proof. eapply(at_sources_using G K M N P Dst W R S T v b bound parent n D phys z A t C y0 V0 ca i cb j x u Z);first[exact(ArithmeticDevelopedLowerSortReturn.ByReturn N mn proper)|assumption]. Qed.

(** A paid source booking specifies the chart, the copied source tree and
    the raw substitution. It mentions neither a ReadN witness nor its
    endpoint. The two sources may have distinct clocks and pass tables. *)
Local Abbreviation policy:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation located:=ArithmeticFusedSelectedIndexedEndpoint.located.
Local Abbreviation rules R:=(ArithmeticDevelopedIndexedRead.rules_at true(located Zero Zero Zero)R).
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Inductive booking G K n z t x : Type :=
| Booking R P e mid len v pass p cap mark grade flag
 (start:derives G(booked p(ctrl(dst v)pass)cap n x mark grade flag))(tree:derives G(good R p n x mark))
 (window:ArithmeticProjectedSweepWindow.paid G e mid len v)(tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (nn:derives G(Le n(src mid)))(raw:ArithmeticProjectedRawInput.value G(src mid)n Zero z t x)(deadline:derives G(Le cap len))
 (perm:derives G(ArithmeticUniformSweepSite.allowed P p(ctrl(dst v)pass)))(alg:ArithmeticUniformSweepProvenance.rules(clocked R P))
 (mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
| Registered R (included:ArithmeticDevelopedQueryInclusion.included policy R) Q F T A v r p q root s D C old c d e mid len peak pass
 (base:basis G Q F T A(wide v)v r p q root s D C)(depth:derives G(Eq(r 0)(root 0)))(size0:derives G(bounds Q(src mid)))
 (classified:derives G(ty Q(Succ(s 0))(s 1)old t))(formation:derives G(ty(target F T A)(Succ(s 0))(s 1)t(unary TSort c)))
 (credit:derives G(Le(r 8)d))(scope:ArithmeticProjectedRawInput.scoped G(s 0)(s 3))(raw:ArithmeticProjectedRawInput.value G(src mid)(s 0)(s 2)(s 3)t x)
 (window:ArithmeticProjectedSweepWindow.paid G e mid len peak)(tables:derives G(ArithmeticParallelPassBounds.ready(dst peak)pass))
 (nn:derives G(Le(s 0)(src mid)))(deadline:derives G(Le d len))(alg:rules R)(mk:derives G(conditions K))
 (fund:derives G(ArithmeticDevelopedCompactPackage.funded peak K))
 (depth0:derives G(Eq(s 0)n))(cut0:derives G(Eq(s 2)Zero))(replacement:derives G(Eq(s 3)z)).
Lemma receive G K n z t x (ticket:booking G K n z t x):derives G(observed K n z t x).
Proof.
 destruct ticket.
 - eapply at_clock;eassumption.
 - eapply(ArithmeticDevelopedRegisteredRead.at_source R included G Q F T A v r p q root s D C old t c d e mid len peak pass x K _
    base depth size0 classified formation credit scope raw window tables nn deadline alg mk fund).
   intros J f h y m rd;rewrite observed_ren;eapply(pack J(rename_parameters f K)(rn f n)(rn f z)(rn f t)(rn f x)h y).
   apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rd)| |exact(and_right _ _ _ rd)];
    repeat first[split|exact tt|apply eq_reflexivity|exact(m _ depth0)|exact(m _ cut0)|exact(m _ replacement)].
Qed.

(** The predecessor index belongs to the actual returned classifier.
    The same declaration identifies the two expressions whose substitutions
    must receive separate source bookings. *)
Theorem at_returned G M N s t x h u k A body Z
 (mm:derives G(conditions M))(old:derives G(lower M s t x h u k))(type0:derives G(ty M(s 0)(s 1)(s 5)(s 6)))
 (shape:derives G(Eq(s 5)(binary TLam A body)))(proper:derives G(prior M N(s 10)))
 (go:forall J f C ca i cb j,mv G J f->derives J(Eq(rn f(s 6))(binary TPi(rn f A)C))->
 derives J(Le(Succ i)(rn f(s 10)))->derives J(Le j(rn f(s 10)))->
 derives J(formed(rename_parameters f M)(rn f(s 0))(rn f(s 1))(rn f A)(rn f body)C ca i cb j)->
 derives J(ArithmeticFusedReturnGradeInduction.line(rename_parameters f M)(rename_parameters f N)i)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(ep:=ArithmeticDevelopedParentCallee.endpoint G M s t x h u k old type0).
 eapply(ArithmeticDevelopedParentCallee.declaration G M(s 0)(s 1)(s 5)(s 6)(s 9)(s 10)A body Z mm ep shape).
 intros J f C ca i cb j m actual grades fields.
 pose(strict:=and_left _ _ _ grades).
 apply(go J f C ca i cb j m actual strict(and_right _ _ _ grades)).
 - apply and_intro;[|exact fields].
   pose(nf0:=and_right _ _ _ (and_left _ _ _ (and_right _ _ _ ep))).
   eapply ArithmeticFactTransport.transport;[|lift m nf0 ArithmeticHereditaryNormalSyntax.normal_rename].
   repeat first[split|exact tt|apply eq_reflexivity|exact actual].
 - pose proof(m _ proper)as ih;rewrite ArithmeticFusedReturnGradeInduction.prior_ren in ih.
   pose proof(ArithmeticPrefixRules.use_row J _ (rn f(s 10))i ih strict)as h0;rewrite ArithmeticFusedReturnGradeInduction.prop_inst in h0;exact h0.
Qed.
Theorem physical_reads G B K M P Dst q v b X n D a tag idx F l out label s k u x h z A C total value ca i cb j rawBody rawType Z
 (mb:derives G(conditions B))(mm:derives G(conditions M))
 (formed0:derives G(formed M n D A(s 3)C ca i cb j))
 (bridge:derives G(inc M P))
 (tab:derives G(ArithmeticLiftedPassConstructors.tables q))(mr:derives G(model(q 3)(q 2)(Succ(q 3))))
 (scope:ArithmeticProjectedRawInput.scoped G n a)
 (actual:derives G(ArithmeticDevelopedSelectedContractum.run(ArithmeticDevelopedSelectedContractum.fields q a tag idx)F l n out label s))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G n C(s 0)total value)
 (book:derives G(row B n k u x a h z))(endpoint:derives G(typed M n D z A))
 (source_size:derives G(Le(normal_bound B)X))(run_size:derives G(Le(q 3)X))
 (bs:derives G(Le(it 164 X)(syntax_bound P)))(bn:derives G(Le(it 164 X)(normal_bound P)))
 (cash:derives G(prices P K Dst v b))(nb:derives G(Le(Succ n)b))(tb:derives G(Le(s 3)b))(cbound:derives G(Le C b))
 (clock1:booking G K n z(s 3)rawBody)(clock2:booking G K n z C rawType)
 (go:forall J f h1 y d V,mv G J f->
  derives J(row(rename_parameters f K)(rn f n)Zero(rn f z)(rn f(s 3))(rn f rawBody)h1 y)->
  derives J(row(rename_parameters f K)(rn f n)Zero(rn f z)(rn f C)(rn f rawType)d V)->
  derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f(s 0))(rn f(s 3))(rn f out)y)->
  derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f(s 0))(rn f C)(rn f value)V)->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(residual:derives G(readable P n(s 0)z)).
 { eapply(ArithmeticDevelopedPhysicalOperandTransport.swept_endpoint G B P M q n a tag idx F l out label s k u x h z D A X _
     mb ltac:(field cash) tab mr scope actual book endpoint source_size run_size bs bn).
   intros J f e m small tz rd;rewrite ArithmeticTypedSourceApplicationReadback.readable_rename;eapply ArithmeticReadbackWitness.introduce;exact rd. }
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A C mm(and_left _ _ _ formed0)).
 pose(body:=and_right _ _ _ (and_right _ _ _ formed0)).
 pose(transfer:=fun k t(d:derives G(nf M k t))=>ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Normal [k;t] bridge d).
 assert(left:derives G(physical P(q 3)(q 2)b n(s 0)(s 3)out z)).
 { unfold physical;apply and_intro;[exact nb|apply and_intro;[exact tb|apply and_intro;[exact(transfer _ _ (and_right _ _ _ body))|
   apply and_intro;[exact mr|apply and_intro;[field actual|exact residual]]]]]. }
 destruct advanced as [W R model0 sub0 region entries relation checked modelled edge sc0 sc1].
 assert(right:derives G(physical P W R b n(s 0)C value z)).
 { unfold physical;apply and_intro;[exact nb|apply and_intro;[exact cbound|apply and_intro;[exact(transfer _ _ (and_right _ _ _ norms))|
   apply and_intro;[exact model0|apply and_intro;[exact sub0|exact residual]]]]]. }

 eapply(both G K n z(s 3)C rawBody rawType Z(receive _ _ _ _ _ _ clock1)(receive _ _ _ _ _ _ clock2)).
 intros J f h1 y d V m br cr;apply(go J f h1 y d V m br cr).
 - eapply(ArithmeticDevelopedPhysicalOperandWorker.pull J(rename_parameters f P)(rename_parameters f K)(rename_parameters f Dst)(rn f(q 3))(rn f(q 2))
   (rn f v)(rn f b)(rn f n)(rn f(s 0))(rn f(s 3))(rn f out)(rn f z)y ltac:(lift m cash ArithmeticDevelopedPhysicalOperandWorker.prices_ren)
   ltac:(lift m left ArithmeticDevelopedPhysicalOperandWorker.source_row_ren)).
   eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ br)|exact(and_right _ _ _ br)].
 - eapply(ArithmeticDevelopedPhysicalOperandWorker.pull J(rename_parameters f P)(rename_parameters f K)(rename_parameters f Dst)(rn f W)(rn f R)
   (rn f v)(rn f b)(rn f n)(rn f(s 0))(rn f C)(rn f value)(rn f z)V ltac:(lift m cash ArithmeticDevelopedPhysicalOperandWorker.prices_ren)
   ltac:(lift m right ArithmeticDevelopedPhysicalOperandWorker.source_row_ren)).
   eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ cr)|exact(and_right _ _ _ cr)].
Qed.

Local Abbreviation resources:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.

(** The earlier typing stamp already contains the original classifier at
    its source sort. Query that occurrence using the independently booked
    classifier read. This supplies the missing formation in the finite
    source checker, before the proper predecessor is instantiated. *)
Theorem at_stamp G Q K F T R budget w r tick N parent n E D z A t C ca i cb j x h y u d V
 (M:=target F T R)(res:resources G Q K M F T R budget w r)(prev:derives G(stamp Q K M F w r tick))
 (where0:derives G(scene Q F w r n Zero E D z))(fit:derives G(Le tick(ord Q)))(old:derives G(occ Q tick(Succ n)E C(srt cb)))
 (formation:derives G(formed M n D A t C ca i cb j))(ep:derives G(typed M n D z A))(mn:derives G(inc M N))
 (proper:derives G(prior M N parent))(strict:derives G(Le(Succ i)parent))
 (br:derives G(row K n Zero z t x h y))(cr:derives G(row K n Zero z C u d V)):
 derives G(And(lower N(slots n D z A C y V ca i cb j)t x h u d)(ty N n D y V)).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(ks:=ArithmeticFusedPathDeclarationProductRanks.ksize res). pose(radius:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A C mm(and_left _ _ _ formation)).
 pose(ready:=ArithmeticFusedPathDeclarationApplicationSource.together G Q M tick(Succ n)E C(srt cb)old(and_right _ _ _ norms)).
 pose(cv:=ArithmeticFusedOperandStamp.sorted_at G Q K M F T R budget w r tick C n Zero E D z cb u d V res prev where0 fit ready cr).
 pose(ny:=ArithmeticFusedPathDeclarationSortRanks.normal G K M w n Zero z t x h y mk mm ks radius br).
 pose(nv:=ArithmeticFusedPathDeclarationSortRanks.normal G K M w n Zero z C u d V mk mm ks radius cr).
 assert(km:derives G(inc K M)).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mm)|apply and_intro]].
   - eapply transitive;[exact(and_left _ _ _ ks)|eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 1150 3413);lia|exact(and_left _ _ _ radius)]].
   - eapply transitive;[exact(and_right _ _ _ ks)|eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 1150 3413);lia|exact(and_right _ _ _ radius)]]. }
 pose(bf:=and_right _ _ _ formation). pose(gr:=and_left _ _ _ bf). pose(dom:=and_left _ _ _ gr). pose(cod:=and_right _ _ _ gr).
 pose(s:=slots n D z A C y V ca i cb j).
 assert(lr:derives G(lower M s t x h u d)).
 { unfold lower;do 9 (apply and_intro;[shelve|]);shelve. Unshelve.
   + exact ep.
   + apply and_intro;[exact(and_left _ _ _ dom)|exact(and_left _ _ _ norms)].
   + exact(and_right _ _ _ bf).
   + apply and_intro;[exact(and_left _ _ _ cod)|exact(and_right _ _ _ norms)].
   + exact(and_intro _ _ _ cv nv).
   + exact ny. + exact(and_right _ _ _ dom). + exact(and_right _ _ _ cod).
   + exact(copy G K M n z t x h y km br). + exact(copy G K M n z C u d V km cr). }
 apply and_intro;[exact(ArithmeticFusedReturnLeaves.promote G M N s t x h u d mn lr)|
 exact(ArithmeticFusedReturnGradeInduction.lower G M N parent s t x h u d proper strict lr)].
Qed.
Theorem at_booked G B Q K F0 T0 R0 budget w r tick N P Dst q v b X parent E n D a tag idx F l out label s k u x h z A C total value ca i cb j rawBody rawType Z
 (M:=target F0 T0 R0)(mb:derives G(conditions B))(res:resources G Q K M F0 T0 R0 budget w r)
 (prev:derives G(stamp Q K M F0 w r tick))(site:derives G(scene Q F0 w r n Zero E D z))(fit:derives G(Le tick(ord Q)))
 (old:derives G(occ Q tick(Succ n)E C(srt cb)))
 (formed0:derives G(formed M n D A(s 3)C ca i cb j))
 (mn:derives G(inc M N))(bridge:derives G(inc M P))(proper:derives G(prior M N parent))(strict:derives G(Le(Succ i)parent))
 (tab:derives G(ArithmeticLiftedPassConstructors.tables q))(mr:derives G(model(q 3)(q 2)(Succ(q 3))))
 (scope:ArithmeticProjectedRawInput.scoped G n a)
 (actual:derives G(ArithmeticDevelopedSelectedContractum.run(ArithmeticDevelopedSelectedContractum.fields q a tag idx)F l n out label s))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G n C(s 0)total value)
 (book:derives G(row B n k u x a h z))(endpoint:derives G(typed M n D z A))
 (source_size:derives G(Le(normal_bound B)X))(run_size:derives G(Le(q 3)X))
 (bs:derives G(Le(it 164 X)(syntax_bound P)))(bn:derives G(Le(it 164 X)(normal_bound P)))
 (cash:derives G(prices P K Dst v b))(nb:derives G(Le(Succ n)b))(tb:derives G(Le(s 3)b))(cbound:derives G(Le C b))
 (clock1:booking G K n z(s 3)rawBody)(clock2:booking G K n z C rawType)
 (go:forall J f h1 y d V,mv G J f->
 derives J(lower(rename_parameters f N)(slots(rn f n)(rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f(s 3))(rn f rawBody)h1(rn f rawType)d)->
 derives J(ty(rename_parameters f N)(rn f n)(rn f D)y V)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f(s 0))(rn f(s 3))(rn f out)y)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f(s 0))(rn f C)(rn f value)V)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(physical_reads G B K M P Dst q v b X n D a tag idx F l out label s k u x h z A C total value ca i cb j rawBody rawType Z
   mb(ArithmeticFusedPathDeclarationProductRanks.normal res)formed0 bridge tab mr scope actual advanced book endpoint source_size run_size bs bn cash nb tb cbound clock1 clock2).
 intros J f h1 y d V m br cr subj cls.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res).
 pose proof(m _ formed0)as cf;unfold formed,ArithmeticFusedRetainedCalleeFormation.certified in cf;
 cbn[rename_formula]in cf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren in cf.
 pose proof(m _ old)as src0;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticArgumentPruning.unary_rename in src0.
 pose(done0:=at_stamp J(rename_parameters f Q)(rename_parameters f K)(ArithmeticTypingOffsetParameters.rename_parameters f F0)(rn f T0)(rn f R0)
 (rn f budget)(rn f w)(fun k=>rn f(r k))(rn f tick)(rename_parameters f N)(rn f parent)(rn f n)(rn f E)(rn f D)(rn f z)(rn f A)(rn f(s 3))(rn f C)
 (rn f ca)(rn f i)(rn f cb)(rn f j)(rn f rawBody)h1 y(rn f rawType)d V cfg ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)
 ltac:(lift m site ArithmeticFusedOperandScene.scene_ren)(m _ fit)src0 cf ltac:(lift m endpoint ArithmeticFusedCompactVariableOrigin.typed_ren)
 ltac:(lift m mn ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m proper ArithmeticFusedReturnGradeInduction.prior_ren)(m _ strict)br cr).
 exact(go J f h1 y d V m(and_left _ _ _ done0)(and_right _ _ _ done0)subj cls).
Qed.
End ArithmeticDevelopedPhysicalOperandPredecessor.
Print Assumptions ArithmeticDevelopedPhysicalOperandPredecessor.at_clock.
Print Assumptions ArithmeticDevelopedPhysicalOperandPredecessor.from_rows.
Print Assumptions ArithmeticDevelopedPhysicalOperandPredecessor.at_sources.
Print Assumptions ArithmeticDevelopedPhysicalOperandPredecessor.at_returned.
Print Assumptions ArithmeticDevelopedPhysicalOperandPredecessor.at_booked.
Print Assumptions ArithmeticDevelopedPhysicalOperandPredecessor.physical_reads.
Print Assumptions ArithmeticDevelopedPhysicalOperandPredecessor.at_stamp.
Print Assumptions ArithmeticDevelopedPhysicalOperandPredecessor.at_sources_from_return.
