(** Obtain the operator, operand and product reads from the original source
    window and apply the strict-grade return in the chosen destination. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedWindowTypeRead ArithmeticFusedSelectedFiringSource ArithmeticFusedProperFiringReturn ArithmeticFusedReturnGradeInduction ArithmeticCapturedPairedBinders
 ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticBinaryConstructors
 ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticFusedPathDeclarationAllocation ArithmeticFusedHiddenSweepWindow ArithmeticSourceLocations
 ArithmeticSourceTypedEndpoint ArithmeticTypedSourceTransfer ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent ArithmeticFusedSymbolicOffsetRoot ArithmeticTermTowerBounds.
Module ArithmeticFusedProperWindowReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation normalizes:=ArithmeticFusedSelectedFiringSource.normalizes.
Local Abbreviation some_row:=ArithmeticFusedWindowTypeRead.result. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation loc:=ArithmeticFusedOperandScene.scene.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Opaque iterate.

Lemma children G K n fr ar Z (func:derives G(normalizes K n fr))(arg:derives G(normalizes K n ar))
 (go:forall J f df fn da an,mv G J f->derives J(read(rename_parameters f K)(rn f n)(rn f fr)df fn)->derives J(read(rename_parameters f K)(rn f n)(rn f ar)da an)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticFusedSelectedFiringSource.use;[exact func|]. intros J f df fn m rf.
 eapply ArithmeticFusedSelectedFiringSource.use;[lift m arg ArithmeticFusedSelectedFiringSource.normalizes_ren|].
 intros L g da an more ra;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ rf)as op;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in op.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in ra.
 exact(go L _ (rn g df)(rn g fn)da an(join _ _ _ _ _ m more)op ra).
Qed.
Lemma product G K n k u U V Z (mk:derives G(conditions K))(p:derives G(some_row K n k u(pi U V)))
 (go:forall J g x h y l,mv G J g->derives J(row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(pi(rn g U)(rn g V))x h y)->
 derives J(fields(rename_parameters g K)false(rn g n)(rn g k)(rn g u)(rn g U)(rn g V)x h y l)->derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply ArithmeticFusedWindowTypeRead.use;[exact p|]. intros J f x h y m pr;rewrite ArithmeticBinaryConstructors.binary_rename in pr.
 eapply(ArithmeticCapturedPairedBinders.one J(rename_parameters f K)false(rn f n)(rn f k)(rn f u)(pi(rn f U)(rn f V))(rn f U)(rn f V)x h y _ ltac:(lift m mk conditions_rename)(eq_reflexivity _ _)pr).
 intros L g l more ps;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ pr)as pr1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in pr1.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in ps.
 exact(go L _ (rn g x)(rn g h)(rn g y)l(join _ _ _ _ _ m more)pr1 ps).
Qed.
Lemma supplied G Q K N F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y
 (M:=dst F T R)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(place:derives G(loc Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))(norm:derives G(nf M(Succ n)(app f a)))
 (rf:derives G(raw K k u f fr))(ra:derives G(raw K k u a ar))(cls:derives G(row K n k u X z d A))(app0:derives G(read K n(app fr ar)h y))
 (into:derives G(inc M N))(ih:derives G(prior M N(r 8)))(ro:derives G(normalizes K n fr))(ra0:derives G(normalizes K n ar))(rp:derives G(some_row K n k u(pi U V))):derives G(typed N n D y A cb).
Proof.
 eapply(children G K n fr ar _ ro ra0);intros J g df fn da an m op arg.
 pose proof(m _ rp)as prod;rewrite ArithmeticFusedWindowTypeRead.result_ren,ArithmeticBinaryConstructors.binary_rename in prod.
 eapply(product J(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g U)(rn g V)_ ltac:(lift m (ArithmeticFusedPathDeclarationProductRanks.compact rs) conditions_rename)prod).
 intros L e xp dp P l more pr ps;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticSourceTypedEndpoint.typed_ren.
 pose(ge:=fun i=>e(g i)). pose(both:=join _ _ _ _ _ m more).
 pose proof(more _ op)as op1;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in op1.
 pose proof(more _ arg)as arg1;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in arg1.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in pr,ps.
 eapply(ArithmeticFusedProperFiringReturn.at_reads L(rename_parameters ge Q)(rename_parameters ge K)(rename_parameters ge N)(ArithmeticTypingOffsetParameters.rename_parameters ge F)(rn ge T)(rn ge R)(rn ge budget)(rn ge v)(rr ge r)
 (rn ge j)(rn ge n)(rn ge k)(rn ge C)(rn ge D)(rn ge u)(rn ge f)(rn ge a)(rn ge X)(rn ge U)(rn ge V)(rn ge ca)(rn ge av)(rn ge cb)(rn ge bv)(rn ge s)(rn ge hs)(rn ge b)
 (rn ge fr)(rn e df)(rn e fn)(rn ge ar)(rn e da)(rn e an)xp dp P l(rn ge z)(rn ge d)(rn ge A)(rn ge h)(rn ge y));
 [exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ both rs)|lift both prev ArithmeticFusedOperandStamp.row_ren|lift both place ArithmeticFusedOperandScene.scene_ren|exact(both _ fit)|
 lift both src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren| |apply and_intro;[lift both rf fact_rename|exact op1]|apply and_intro;[lift both ra fact_rename|exact arg1]|
 exact pr|exact ps|lift both cls ArithmeticCapturedBinderRows.row_ren| |lift both into ArithmeticTypedSourceTransfer.includes_rename|lift both ih ArithmeticFusedReturnGradeInduction.prior_ren].
 - pose proof(both _ norm)as nt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nt;exact nt.
 - pose proof(both _ app0)as rd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in rd;exact rd.
Qed.

Theorem at_window G e mid stop grade v q K N F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y
 (Q:=at_model mid)(M:=dst F T R)(rs:res G Q K M F T R(wide v)v r)(prev:derives G(stamp Q K M F v r j))(place:derives G(loc Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))(norm:derives G(nf M(Succ n)(app f a)))
 (rf:derives G(raw K k u f fr))(ra:derives G(raw K k u a ar))(cls:derives G(row K n k u X z d A))(app0:derives G(read K n(app fr ar)h y))
 (into:derives G(inc M N))(ih:derives G(prior M N(r 8)))(w:win G e mid stop grade v q)(seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (operator:ArithmeticFusedSelectedFiringSource.evidence G Q grade n f fr)(operand:ArithmeticFusedSelectedFiringSource.evidence G Q grade n a ar)
 (hidden:ArithmeticFusedWindowTypeRead.evidence G Q grade n k u(pi U V)):derives G(typed N n D y A cb).
Proof.
 pose(fo:=and_left _ _ _ (and_left _ _ _ src)). pose(ao:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src))).
 eapply(supplied G Q K N F T R(wide v)v r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y rs prev place fit src norm rf ra cls app0 into ih).
 - exact(ArithmeticFusedSelectedFiringSource.operand G e mid stop grade v q K F T R r n k C D u f(pi U V)fr w rs place seed(and_left _ _ _ fo)(and_right _ _ _ fo)rf bs bn operator).
 - exact(ArithmeticFusedSelectedFiringSource.operand G e mid stop grade v q K F T R r n k C D u a U ar w rs place seed(and_left _ _ _ ao)(and_right _ _ _ ao)ra bs bn operand).
 - exact(ArithmeticFusedWindowTypeRead.classifier G e mid stop grade v q K F T R(wide v)r n k C D u f(pi U V)w rs place seed(and_left _ _ _ fo)bs bn hidden).
Qed.
End ArithmeticFusedProperWindowReturn.
Print Assumptions ArithmeticFusedProperWindowReturn.at_window.
