From Stdlib Require Import Lists.List.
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
Module ArithmeticFusedResidentBetaOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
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
Definition prepared M n D P arg ann body B ca av cb bv:=And(Eq P(pi ann B))(And(cert M n D ann body B ca av cb bv)(typed M n D arg ann)).
Lemma prepared_ren M n D P arg ann body B ca av cb bv g:rename_formula g(prepared M n D P arg ann body B ca av cb bv)=
 prepared(rename_parameters g M)(rn g n)(rn g D)(rn g P)(rn g arg)(rn g ann)(rn g body)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv).
Proof. unfold prepared,cert;cbn[rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren,ArithmeticFusedCompactVariableOrigin.typed_ren;reflexivity. Qed.

Lemma raw_classifier G Q K N F T R budget v r n k C D u Z X P (rs:res G Q K N F T R budget v r)
 (loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u Z))(lk:derives G(get Q C k X))(copied:derives G(raw K k u X P)):
 derives G(Eq Z P).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(maps:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ loc))).
 pose(last:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ maps))lk).
 pose(fit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ cfg
 (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;k;X]1 lk)))).
 apply symmetry;exact(ArithmeticFusedPathDeclarationGap.cancel G F(r 0)k(r 3)Z X(syntax_bound K)(syntax_table K)u P mf
 (original_model _ _ (ArithmeticFusedPathDeclarationProductRanks.compact rs))fit(ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ cfg)
 (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ pt)))last copied).
Qed.

Lemma at_point G Q K F T R budget v r j n k C D u Z f a X U V ca av cb bv tr hc ha ann body ar ah an xp dp P l (M:=dst F T R)
 (rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (pt:derives G(point Q F r n k C D u Z))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann body)))
 (arg:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))(parts:derives G(kids K false n k u U V xp dp P l)):
 derives G(prepared M n D P an ann body(l 2)ca av cb bv).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
 pose(zp:=raw_classifier G Q K M F T R budget v r n k C D u Z(pi U V)xp rs loc pt lk(and_left _ _ _ product)).
 pose(shape:=transitivity _ _ _ _ zp(and_left _ _ _ parts)).
 pose(gr:=ArithmeticFusedBinderSelectedGrades.application_grades G Q M j(Succ n)C f a X U V ca av cb bv tr hc ha src).
 pose(fn:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(formation:=ArithmeticFusedResidentBetaCallee.identify G Q K M F T R budget v r n k C D u Z f U V(l 1)(l 2)ann body ca av cb bv rs loc pt fn lk shape hit gr).
 pose(ea:=and_left _ _ _ formation). pose(c:=and_right _ _ _ formation).
 pose(sh:=ArithmeticBinaryConstructors.binary_equal G TPi(l 1)(l 2)ann(l 2)ea(eq_reflexivity _ _)).
 pose(xshape:=transitivity _ _ _ _ (and_left _ _ _ parts)sh). pose(back:=symmetry _ _ _ xshape).
 assert(np:derives G(nf M n xp))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ c)];eqs).
 pose(pend:=ArithmeticDevelopedNormalDigit.identity _ _ _ _ _ _ _ mm mk np(and_right _ _ _ product)).
 apply and_intro;[exact(transitivity _ _ _ _ (symmetry _ _ _ pend)xshape)|apply and_intro;[exact c|]].
 pose(dom:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))))).
 pose(na:=and_left _ _ _ (ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n ann(l 2)mm(and_left _ _ _ c))).
 pose(eback:=symmetry _ _ _ ea).
 assert(nraw:derives G(nf M n(l 1)))by(eapply ArithmeticFactTransport.transport;[|exact na];eqs).
 pose(done0:=ArithmeticDevelopedNormalDigit.identity _ _ _ _ _ _ _ mm mk nraw(and_right _ _ _ dom)).
 pose(end0:=transitivity _ _ _ _ (symmetry _ _ _ done0)ea).
 assert(rd:derives G(row K n k u U(l 1)(l 3)ann)).
 {apply and_intro;[exact(and_left _ _ _ dom)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ dom)];eqs]. }
 apply and_intro.
 - eapply(ArithmeticFusedOperandNeutralChildren.operand G Q K M F T R budget v r j n k C D u a U ar ah an(l 1)(l 3)ann ca av rs prev loc fit
   (and_left _ _ _ (and_right _ _ _ src))arg rd(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ c)))).
 - exact(ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u a ar ah an mk mm(ArithmeticFusedPathDeclarationProductRanks.ksize rs)(ArithmeticFusedPathDeclarationProductRanks.paid rs)arg).
Qed.
Lemma at_lookup G Q K F T R budget v r j n k C D u f a X U V ca av cb bv tr hc ha ann body ar ah an xp dp P l (M:=dst F T R)
 (rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))(lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann body)))
 (arg:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))(parts:derives G(kids K false n k u U V xp dp P l)):
 derives G(prepared M n D P an ann body(l 2)ca av cb bv).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g Z m pt;rewrite prepared_ren.
 pose proof(m _ lk)as lookup;rewrite fact_rename in lookup;cbn[map]in lookup;rewrite ArithmeticBinaryConstructors.binary_rename in lookup.
 pose proof(m _ hit)as value;cbn[rename_formula]in value;rewrite ArithmeticBinaryConstructors.binary_rename in value.
 pose proof(m _ product)as rd;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in rd.
 exact(at_point J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)(rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)Z
 (rn g f)(rn g a)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g ann)(rn g body)(rn g ar)(rn g ah)(rn g an)(rn g xp)(rn g dp)(rn g P)(rr g l)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)
 (m _ fit)pt ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)lookup value ltac:(lift m arg ArithmeticCapturedBinderRows.row_ren)rd ltac:(lift m parts ArithmeticCapturedPairedBinders.fields_ren)).
Qed.
Theorem at_firing G Q K F T R budget v r j n k C D u f a X U V ca av cb bv tr hc ha ar ah an xp dp P l fr h y w (M:=dst F T R)
 (rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (sub:derives G(raw M k u f fr))(edge:derives G(beta M n fr ar h y w))
 (arg:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))(parts:derives G(kids K false n k u U V xp dp P l)):
 derives G(And(bounds av bv(r 8))(prepared M n D P an(w 2)(w 3)(l 2)ca av cb bv)).
Proof.
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs))).
 pose(choice:=ArithmeticFusedBinderOperatorOrigin.at_copy G Q K M F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr fr rs loc fit normal src sub(reflexive G fr)).
 apply and_intro;[exact(and_left _ _ _ (ArithmeticFusedReadFiringGrades.converted G M fr n fr ar h y w ArithmeticCapturedInnerReadCases.Beta _ mm choice ltac:(discriminate)edge))|].
 eapply(ArithmeticFusedResidentBetaFiring.origin G Q K M F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr ar h y w _ rs loc fit normal src sub edge).
 intros J g m lk hit;rewrite prepared_ren.
 pose proof(m _ product)as rd;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in rd.
 exact(at_lookup J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)(rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)
 (rn g f)(rn g a)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g(w 2))(rn g(w 3))(rn g ar)(rn g ah)(rn g an)(rn g xp)(rn g dp)(rn g P)(rr g l)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)
 (m _ fit)ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)lk hit ltac:(lift m arg ArithmeticCapturedBinderRows.row_ren)rd ltac:(lift m parts ArithmeticCapturedPairedBinders.fields_ren)).
Qed.
End ArithmeticFusedResidentBetaOperand.
Print Assumptions ArithmeticFusedResidentBetaOperand.at_firing.
