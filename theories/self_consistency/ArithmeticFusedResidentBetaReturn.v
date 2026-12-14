(** Select the body classifier from the physical beta and the original
    declaration. The compact checker records the raw dependent substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedResidentSelectedGrades ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticProjectedBinderOffsets
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin ArithmeticFusedSortGradeInduction ArithmeticRankedLookupInterfaces ArithmeticRankStampNodes
 ArithmeticTypedSourceTransfer ArithmeticTypingOffsetSetup ArithmeticCapturedBetaEndpoint ArithmeticFusedFutureTypedBinder ArithmeticSourceStageSelection ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticParallelPassObservation
 ArithmeticSourceModelWitnesses ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCapturedSelectedHead ArithmeticFusedPathDeclarationVariableRank
 ArithmeticFusedReadFiringGrades ArithmeticFusedBinderOperatorOrigin ArithmeticCapturedInnerReadCases ArithmeticFusedPathDeclarationApplicationSource ArithmeticJointBetaInputs
 ArithmeticTypingRowDescent ArithmeticTypingOffsetParameters ArithmeticSelectedDeclarationTransport ArithmeticTypedProductGrades ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticFusedResidentBetaCallee ArithmeticFusedBinderSelectedGrades.
From PTSrk.SelfConsistency Require Import ArithmeticFusedResidentBetaFiring ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticFusedPathDeclarationGap ArithmeticTypingOffsetOrigin ArithmeticFusedZeroHead ArithmeticDevelopedNormalDigit
 ArithmeticFusedOperandNeutralChildren ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationSortRanks.
From PTSrk.SelfConsistency Require Import ArithmeticFusedResidentBetaOperand ArithmeticFusedResidentClassifierRead ArithmeticFusedHiddenSweepWindow
 ArithmeticSourceLocations ArithmeticSelectedStampWitness ArithmeticTypedSourcePackets ArithmeticGroundHornSyntax ArithmeticTermTowerBounds.
Module ArithmeticFusedResidentBetaReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation get Q C k X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;X]).
Local Abbreviation raw Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation kids:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation sh K u ur:=(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]).
Definition facts K M n k D u U V an ann b ca av cb bv ur B:=
 And(sh K u ur)(And(raw K k u U ann)(And(raw K(Succ k)ur V B)(And(cert M n D ann b B ca av cb bv)(typed M n D an ann)))).
Definition result K M v n k D u U V an ann b ca av cb bv:=
 ArithmeticBoundedQuantifierBlocks.exists_block 2(syntax_bound K)(And(Le(Var 1)(up 2 v))(facts(up_parameters 2 K)(up_parameters 2 M)(up 2 n)(up 2 k)(up 2 D)(up 2 u)
 (up 2 U)(up 2 V)(up 2 an)(up 2 ann)(up 2 b)(up 2 ca)(up 2 av)(up 2 cb)(up 2 bv)(Var 0)(Var 1))).
Lemma facts_ren K M n k D u U V an ann b ca av cb bv ur B g:rename_formula g(facts K M n k D u U V an ann b ca av cb bv ur B)=
 facts(rename_parameters g K)(rename_parameters g M)(rn g n)(rn g k)(rn g D)(rn g u)(rn g U)(rn g V)(rn g an)(rn g ann)(rn g b)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g ur)(rn g B).
Proof. unfold facts,cert;cbn[rename_formula];rewrite !fact_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticFusedRetainedCalleeFormation.body_ren,ArithmeticFusedCompactVariableOrigin.typed_ren;reflexivity. Qed.
Lemma result_ren K M v n k D u U V an ann b ca av cb bv g:rename_formula g(result K M v n k D u U V an ann b ca av cb bv)=
 result(rename_parameters g K)(rename_parameters g M)(rn g v)(rn g n)(rn g k)(rn g D)(rn g u)(rn g U)(rn g V)(rn g an)(rn g ann)(rn g b)(rn g ca)(rn g av)(rn g cb)(rn g bv).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn[rename_formula];rewrite facts_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G K M v n k D u U V an ann b ca av cb bv ur B (cap:derives G(Le B v))(f:derives G(facts K M n k D u U V an ann b ca av cb bv ur B)):
 derives G(result K M v n k D u U V an ann b ca av cb bv).
Proof.
 unfold result;eapply(ArithmeticWitnessAssignments.witnesses G 2 _ _ (fun i=>match i with 0=>ur|_=>B end)).
 - intros [|[|i]] lt0;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Shift[Zero;u;ur]2(and_left _ _ _ f))|
   apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Substitute[Succ k;ur;V;B]3(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ f))))|lia].
 - unfold facts;cbn[subst_formula];rewrite !fact_subst,ArithmeticFusedSortGradeInduction.cert_sub,ArithmeticFusedSortGradeInduction.typed_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up.
   cbn[map subst_term];unfold up_parameters,rename_parameters;cbn[map_parameters syntax_table syntax_bound];fold(up 2(syntax_table K))(up 2(syntax_bound K));rewrite !ArithmeticLocalAssignments.assign_up;apply and_intro;[exact cap|exact f].
Qed.
Lemma use G K M v n k D u U V an ann b ca av cb bv X (r:derives G(result K M v n k D u U V an ann b ca av cb bv))
 (go:forall J g ur B,mv G J g->derives J(Le B(rn g v))->derives J(facts(rename_parameters g K)(rename_parameters g M)(rn g n)(rn g k)(rn g D)(rn g u)(rn g U)(rn g V)(rn g an)(rn g ann)(rn g b)(rn g ca)(rn g av)(rn g cb)(rn g bv)ur B)->derives J(rename_formula g X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>2+i)(Var 0)(Var 1));[apply ArithmeticSourceModelWitnesses.under_block|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source.
Local Ltac budget m b:=let t:=fresh in pose proof(m _ b)as t;cbn[rename_formula]in t;rewrite iterate_rename in t;exact t.

Lemma pair G Q K F T R budget v r j n k C D u Z f a X U V ca av cb bv tr hc ha ann body ar ah an dp l (M:=dst F T R)
 (rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (pt:derives G(point Q F r n k C D u Z))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann body)))(arg:derives G(row K n k u a ar ah an))
 (zb:derives G(Le Z v))(product:derives G(row K n k u(pi U V)Z dp Z))(parts:derives G(kids K false n k u U V Z dp Z l)):
 derives G(result K M v n k D u U V an ann body ca av cb bv).
Proof.
 pose(out:=ArithmeticFusedResidentBetaOperand.at_point G Q K F T R budget v r j n k C D u Z f a X U V ca av cb bv tr hc ha ann body ar ah an Z dp Z l rs prev loc fit pt src lk hit arg product parts).
 pose(shape:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ parts))(and_left _ _ _ out)).
 pose(dom:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ shape).
 pose(tail:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))).
 apply pack with(ur:=l 0)(B:=l 2).
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply(ArithmeticBinaryConstructors.second_bound G TPi(l 1)(l 2))|
   exact(left_equality _ _ _ _ (and_left _ _ _ parts)zb)].
 - apply and_intro;[exact(and_left _ _ _ tail)|apply and_intro].
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ tail)))];eqs.
   + apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tail)))|exact(and_right _ _ _ out)].
Qed.

Lemma product G Q K F T R budget v r j n k C D u Z f a X U V ca av cb bv tr hc ha ann body ar ah an dp (M:=dst F T R)
 (rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (pt:derives G(point Q F r n k C D u Z))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann body)))(arg:derives G(row K n k u a ar ah an))(zb:derives G(Le Z v))(rd:derives G(row K n k u(pi U V)Z dp Z)):
 derives G(result K M v n k D u U V an ann body ca av cb bv).
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G K false n k u(pi U V)U V Z dp Z _ (ArithmeticFusedPathDeclarationProductRanks.compact rs)(eq_reflexivity _ _)rd).
 intros J g l m pieces;rewrite result_ren.
 pose proof(m _ lk)as lookup;rewrite fact_rename in lookup;cbn[map]in lookup;rewrite ArithmeticBinaryConstructors.binary_rename in lookup.
 pose proof(m _ hit)as value;cbn[rename_formula]in value;rewrite ArithmeticBinaryConstructors.binary_rename in value.
 pose proof(m _ rd)as read0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in read0.
 exact(pair J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)(rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g Z)
 (rn g f)(rn g a)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g ann)(rn g body)(rn g ar)(rn g ah)(rn g an)(rn g dp)l
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)
 (m _ fit)ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)lookup value ltac:(lift m arg ArithmeticCapturedBinderRows.row_ren)(m _ zb)read0 pieces).
Qed.

Lemma at_point G e mid stop grade v q K F T R budget r j n k C D u Z f a X U V ca av cb bv tr hc ha ann body ar ah an (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (pt:derives G(point Q F r n k C D u Z))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann body)))(arg:derives G(row K n k u a ar ah an))(seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K))):
 derives G(result K M v n k D u U V an ann body ca av cb bv).
Proof.
 pose(fn:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(zb:=and_right _ _ _ (ArithmeticFusedResidentClassifierRead.raw_value G e mid stop grade v q K F T R budget r n k C D u Z f(pi U V)w rs loc pt seed fn lk(transitive _ _ _ _ (increasing 1077 G v)bs))).
 eapply(ArithmeticFusedResidentClassifierRead.at_point G e mid stop grade v q K F T R budget r n k C D u Z f(pi U V)_ w rs loc pt seed fn lk bs bn).
 intros J g d m rd;rewrite result_ren. rewrite ArithmeticBinaryConstructors.binary_rename in rd.
 pose proof(m _ lk)as lookup;rewrite fact_rename in lookup;cbn[map]in lookup;rewrite ArithmeticBinaryConstructors.binary_rename in lookup.
 pose proof(m _ hit)as value;cbn[rename_formula]in value;rewrite ArithmeticBinaryConstructors.binary_rename in value.
 exact(product J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)(rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g Z)
 (rn g f)(rn g a)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g ann)(rn g body)(rn g ar)(rn g ah)(rn g an)d
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)
 (m _ fit)ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)lookup value ltac:(lift m arg ArithmeticCapturedBinderRows.row_ren)(m _ zb)rd).
Qed.
Lemma lookup G e mid stop grade v q K F T R budget r j n k C D u f a X U V ca av cb bv tr hc ha ann body ar ah an (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))(lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann body)))
 (arg:derives G(row K n k u a ar ah an))(seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K))):derives G(result K M v n k D u U V an ann body ca av cb bv).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g Z m pt;rewrite result_ren.
 pose proof(m _ lk)as lk0;rewrite fact_rename in lk0;cbn[map]in lk0;rewrite ArithmeticBinaryConstructors.binary_rename in lk0.
 pose proof(m _ hit)as val;cbn[rename_formula]in val;rewrite ArithmeticBinaryConstructors.binary_rename in val.
 exact(at_point J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)
 (rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)Z(rn g f)(rn g a)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)
 (rn g ann)(rn g body)(rn g ar)(rn g ah)(rn g an)(ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m w)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)
 (m _ fit)pt ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)lk0 val ltac:(lift m arg ArithmeticCapturedBinderRows.row_ren)
 ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(budget m bs)ltac:(budget m bn)).
Qed.

Theorem at_firing G e mid stop grade v q K F T R budget r j n k C D u f a X U V ca av cb bv tr hc ha fr ar h y w arscript an (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (sub:derives G(raw M k u f fr))(edge:derives G(beta M n fr ar h y w))(arg:derives G(row K n k u a ar arscript an))(seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K))):
 derives G(And(bounds av bv(r 8))(result K M v n k D u U V an(w 2)(w 3)ca av cb bv)).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(choice:=ArithmeticFusedBinderOperatorOrigin.at_copy G Q K M F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr fr rs loc fit normal src sub(reflexive G fr)).
 apply and_intro;[exact(and_left _ _ _ (ArithmeticFusedReadFiringGrades.converted G M fr n fr ar h y w ArithmeticCapturedInnerReadCases.Beta _ mm choice ltac:(discriminate)edge))|].
 eapply(ArithmeticFusedResidentBetaFiring.origin G Q K M F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr ar h y w _ rs loc fit normal src sub edge).
 intros J g m lk hit;rewrite result_ren.
 exact(lookup J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)
 (rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g a)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)
 (rn g(w 2))(rn g(w 3))(rn g ar)(rn g arscript)(rn g an)(ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)
 (m _ fit)ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)lk hit ltac:(lift m arg ArithmeticCapturedBinderRows.row_ren)
 ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(budget m bs)ltac:(budget m bn)).
Qed.
End ArithmeticFusedResidentBetaReturn.
Print Assumptions ArithmeticFusedResidentBetaReturn.at_firing.
