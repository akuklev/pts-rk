(** A selected-variable firing uses the declaration at the original offset.
    Its product and its operator have compact identity reads. At parent
    grade two the callee's strict domain grade pays for the return. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticSourceTypedEndpoint
 ArithmeticFusedStampedBetaEndpoint ArithmeticFusedReturnGradeInduction ArithmeticFusedStampedDirectReads ArithmeticFusedHiddenSweepWindow ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks
 ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingRowDescent ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticCapturedInnerReadCases ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFusedOuterCompareRows ArithmeticCapturedBetaEndpoint
 ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticQuoteOutputSyntax ArithmeticSourceLocations ArithmeticParallelPassObservation
 ArithmeticGuardedCapturedOne ArithmeticFusedResidentDirectBeta ArithmeticTypingOffsetParameters ArithmeticDiscreteOrder.
Module ArithmeticFusedSelectedFiringEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation quote K n t:=(ArithmeticQuoteOutputSyntax.certificate true(normal_bound K)(normal_table K)n t).
Local Abbreviation raw K k u f fr:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;f;fr]).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation fixed:=ArithmeticFusedStampedDirectReads.fixed.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation reserve:=ArithmeticGuardedCapturedOne.reserve.
Local Abbreviation window:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation two:=(Succ(Succ Zero)).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac comp h:=rewrite ?ArithmeticCapturedBetaEndpoint.model_comp,?rename_term_comp in h.
Local Opaque iterate.

Definition opened G K n k u f fr U V Z:=forall J g fh p dp l,mv G J g->
 derives J(row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g f)(rn g fr)fh(rn g fr))->
 derives J(row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(pi(rn g U)(rn g V))p dp p)->
 derives J(fields(rename_parameters g K)false(rn g n)(rn g k)(rn g u)(rn g U)(rn g V)p dp p l)->derives J(rename_formula g Z).

Lemma components G K n k u f fr fh U V p dp Z (mk:derives G(conditions K))(op:derives G(row K n k u f fr fh fr))
 (product:derives G(row K n k u(pi U V)p dp p))(go:opened G K n k u f fr U V Z):derives G Z.
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G K false n k u(pi U V)U V p dp p Z mk(eq_reflexivity _ _)product).
 intros J g l m kids;eapply(go J g(rn g fh)(rn g p)(rn g dp)l m);
 [lift m op ArithmeticCapturedBinderRows.row_ren| |exact kids].
 pose proof(m _ product)as pr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in pr;exact pr.
Qed.

Lemma classify G K n k u f fr fh U V Z (mk:derives G(conditions K))(op:derives G(row K n k u f fr fh fr))
 (product:derives G(fixed K n k u(pi U V)))(go:opened G K n k u f fr U V Z):derives G Z.
Proof.
 eapply(ArithmeticFusedStampedDirectReads.use _ _ _ _ _ _ _ product);intros J g p dp m pr.
 rewrite ArithmeticBinaryConstructors.binary_rename in pr.
 eapply(components J(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g f)(rn g fr)(rn g fh)(rn g U)(rn g V)p dp _
 ltac:(lift m mk conditions_rename)ltac:(lift m op ArithmeticCapturedBinderRows.row_ren)pr).
 intros L h d xp de l more op1 pr1 kids;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 comp op1;comp pr1;comp kids;exact(go L _ d xp de l(join _ _ _ _ _ m more)op1 pr1 kids).
Qed.

Lemma open_reads G K n k u f fr U V Z (mk:derives G(conditions K))(sub:derives G(raw K k u f fr))
 (same:derives G(Eq u fr))(operator:derives G(quote K n u))(product:derives G(fixed K n k u(pi U V)))
 (go:opened G K n k u f fr U V Z):derives G Z.
Proof.
 eapply(ArithmeticFusedOuterCompareRows.open_quote G K n u Z operator);intros J g m d rd.
 pose(eq0:=m _ same).
 assert(lit:derives J(read(rename_parameters g K)(rn g n)(rn g fr)d(rn g fr)))by
 (eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 pose proof(m _ product)as pr;rewrite ArithmeticFusedStampedDirectReads.fixed_ren,ArithmeticBinaryConstructors.binary_rename in pr.
 eapply(classify J(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g f)(rn g fr)d(rn g U)(rn g V)_
 ltac:(lift m mk conditions_rename)ltac:(apply and_intro;[lift m sub fact_rename|exact lit])pr).
 intros L h dh xp de l more op1 pr1 kids;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 comp op1;comp pr1;comp kids;exact(go L _ dh xp de l(join _ _ _ _ _ m more)op1 pr1 kids).
Qed.

Definition descent G M N i:Type:=(derives G(Le i two)+derives G(ArithmeticFusedReturnGradeInduction.prior M N i))%type.
Lemma pay_later G M N av i J g (m:mv G J g)(how:descent G M N i)(strict:derives G(Le(Succ av)i)):
 ArithmeticFusedStampedBetaEndpoint.payment J(rename_parameters g M)(rename_parameters g N)(rn g av).
Proof.
 destruct how as [small|past].
 - left;exact(m _ (ArithmeticDiscreteOrder.reflects _ _ _ (transitive _ _ _ _ strict small))).
 - right;exists(rn g i);split;[lift m past ArithmeticFusedReturnGradeInduction.prior_ren|exact(m _ strict)].
Qed.

Theorem at_firing_by G e mid stop grade v q K N F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar ah an z d A h y w
 (Q:=at_model mid)(M:=dst F T R)(sw:window G e mid stop grade v q)(rs:res G Q K M F T R(wide v)v r)
 (prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(norm:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (sub:derives G(raw K k u f fr))(arg:derives G(row K n k u a ar ah an))(cls:derives G(row K n k u X z d A))(edge:derives G(beta K n fr ar h y w))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (mn:derives G(conditions N))(pr:derives G(reserve N v))(credit:descent G M N(r 8)):derives G(typed N n D y A cb).
Proof.
 pose(old:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(decl:=ArithmeticFusedStampedDirectReads.declaration G Q K F T R(wide v)v r j n k C D u f a X U V ca av cb bv s hs b fr ar h y w rs geo fit norm src sub edge).
 pose(strict:=and_left _ _ _ (and_left _ _ _ decl)).
 pose(quote0:=ArithmeticFusedStampedDirectReads.selected_quote G e mid stop grade v q K F T R(wide v)r n k C D u f(pi U V) sw rs geo seed old bs bn).
 pose(form:=ArithmeticFusedStampedDirectReads.selected_product G e mid stop grade v q K F T R(wide v)r n k C D u f(pi U V) sw rs geo seed old
 (and_left _ _ _ (and_right _ _ _ decl))bs bn).
 eapply(open_reads G K n k u f fr U V _ (ArithmeticFusedPathDeclarationProductRanks.compact rs)sub(and_right _ _ _ (and_right _ _ _ decl))quote0 form).
 intros J g fh p dp l m op product kids;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)as next;rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in next.
 eapply(ArithmeticFusedStampedBetaEndpoint.at_firing_by J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(Oren g F)(rn g T)(rn g R)(rn g v)(rr g r)(rn g j)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g a)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g s)(rn g hs)(rn g b)
 (rn g fr)fh(rn g fr)(rn g ar)(rn g ah)(rn g an)p dp p l(rn g z)(rn g d)(rn g A)(rn g h)(rn g y)(rr g w)next);
 [lift m prev ArithmeticFusedOperandStamp.row_ren|lift m geo ArithmeticFusedOperandScene.scene_ren|exact(m _ fit)|lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren|
 exact op|lift m arg ArithmeticCapturedBinderRows.row_ren|exact product|exact kids|lift m cls ArithmeticCapturedBinderRows.row_ren|lift m edge ArithmeticFusedResidentDirectBeta.beta_ren|
 lift m mn conditions_rename|lift m pr ArithmeticGuardedCapturedOne.reserve_ren|exact(pay_later _ M N av(r 8) _ _ m credit strict)].
Qed.
Theorem at_firing G e mid stop grade v q K N F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar ah an z d A h y w
 (Q:=at_model mid)(M:=dst F T R)(sw:window G e mid stop grade v q)(rs:res G Q K M F T R(wide v)v r)
 (prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(norm:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (sub:derives G(raw K k u f fr))(arg:derives G(row K n k u a ar ah an))(cls:derives G(row K n k u X z d A))(edge:derives G(beta K n fr ar h y w))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (mn:derives G(conditions N))(pr:derives G(reserve N v))(rank:derives G(Le(r 8)two)):derives G(typed N n D y A cb).
Proof.
 exact(at_firing_by G e mid stop grade v q K N F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar ah an z d A h y w sw rs prev geo fit seed norm src sub arg cls edge bs bn mn pr(inl rank)).
Qed.
End ArithmeticFusedSelectedFiringEndpoint.
Print Assumptions ArithmeticFusedSelectedFiringEndpoint.at_firing.
Print Assumptions ArithmeticFusedSelectedFiringEndpoint.at_firing_by.
