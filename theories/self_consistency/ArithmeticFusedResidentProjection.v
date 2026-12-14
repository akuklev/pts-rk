(** A selected-variable body returns the actual operand. Its shifted
    classifier and the physical classifier receipt determine the original
    argument's literal sort, so the strict source predecessor can type it. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticFactTransport
 ArithmeticTypedHeadCases ArithmeticScopeConstructors ArithmeticRankedSubstitutionVariable ArithmeticOperationLeaves ArithmeticTreeDeductions
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionBeta ArithmeticSubstitutionNodeView
 ArithmeticNeutralClassifierReadback ArithmeticSelectedVariableClassifier ArithmeticShiftCancellation ArithmeticNormalReadIdentity
 ArithmeticFusedZeroHead ArithmeticFusedRetainedCalleeFormation ArithmeticCapturedInnerReadCases ArithmeticCapturedBinderRows
 ArithmeticFusedResidentStamp ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticGuardedPlateauDescent ArithmeticTypingRowDescent ArithmeticTermTowerBounds
 ArithmeticSubstitutionVariableValues ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticFusedResidentSortReturn ArithmeticFusedHiddenSweepWindow ArithmeticSourceLocations.
Module ArithmeticFusedResidentProjection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation raw M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation num M name i:=(fact(syntax_table M)(Succ(syntax_bound M))Natural[name;i]).
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation site:=ArithmeticFusedOperandScene.scene.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation stamp:=ArithmeticFusedResidentStamp.row.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma sort_origin G Q K n C U T k A b c (mq:derives G(conditions Q))(mk:derives G(conditions K))(typed:derives G(ty Q n C U T))
 (op:derives G(raw K k(lam A b)U(srt c))):derives G(Eq U(srt c)).
Proof.
 eapply(ArithmeticTypedHeadCases.cases G Q n C U T _ mq typed).
 - intros J g isvar code m shape.
   pose proof(m _ op)as r;rewrite fact_rename in r;cbn[map]in r;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in r.
   pose(mm:=original_model _ _ ltac:(lift m mk conditions_rename):derives J(model(rn g(syntax_bound K))(rn g(syntax_table K))(Succ(rn g(syntax_bound K))))).
   assert(sub:derives J(raw(rename_parameters g K)(rn g k)(lam(rn g A)(rn g b))(unary(ArithmeticScopeConstructors.leaf_tag isvar)code)(srt(rn g c))))
   by(eapply ArithmeticFactTransport.transport;[|exact r];eqs).
   destruct isvar.
   + apply false_elim;eapply(ArithmeticRankedSubstitutionVariable.view J _ _ _ _ _ _ Bot mm sub).
     * intros H f name more bad;rewrite ArithmeticArgumentPruning.unary_rename in bad;eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
     * intros H f more number bad;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in bad;eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
   + cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
     exact(transitivity _ _ _ _ shape(symmetry _ _ _ (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ mm sub))).
 - intros J g kind a b1 m shape;apply false_elim.
   pose proof(m _ op)as r;rewrite fact_rename in r;cbn[map]in r;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in r.
   assert(sub:derives J(raw(rename_parameters g K)(rn g k)(lam(rn g A)(rn g b))(binary(ArithmeticBinaryConstructors.tag kind)a b1)(srt(rn g c))))
   by(eapply ArithmeticFactTransport.transport;[|exact r];eqs).
   eapply(ArithmeticSuperdevelopmentSubstitutionBeta.open_node J kind _ _ _ _ a b1 _ Bot(original_model _ _ ltac:(lift m mk conditions_rename))sub).
   intros H f more a1 b2 ur parts;pose proof(and_left _ _ _ parts)as bad;rewrite ArithmeticArgumentPruning.unary_rename in bad.
   destruct kind. all:eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
Qed.

Lemma annotation G M n D ar ann body B ca av cb bv c name (mm:derives G(conditions M))(cal:derives G(cert M n D ann body B ca av cb bv))
 (classifier:derives G(receipt M n ar B(srt c)))(shape:derives G(Eq body(var name)))(number:derives G(num M name Zero)):
 derives G(Eq ann(srt c)).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cal))).
 assert(vty:derives G(ty M(Succ n)(xt D ann)(var name)B))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 pose(shift:=ArithmeticSelectedVariableClassifier.variable_shift G M n D ann name B mm number vty).
 pose(normal:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.PiNode n ann B mm(and_left _ _ _ cal)).
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact classifier|];intros J g x h m sub rd.
 pose(m1:=rename_parameters g M). pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions m1)).
 pose(e:=ArithmeticShiftCancellation.cancel J _ _ Zero(rn g ar)(rn g ann)(rn g B)x(original_model _ _ mm1)ltac:(lift m shift fact_rename)sub).
 rewrite ArithmeticArgumentPruning.unary_rename in rd.
 assert(r0:derives J(read m1(rn g n)(rn g ann)h(srt(rn g c))))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 exact(ArithmeticNormalReadIdentity.readback_identity J true _ _ _ _ _ _ _ _ (normal_model _ _ mm1)ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)r0).
Qed.

Lemma reclassify G Q M j n C a U X (old:derives G(obs Q M j n C a U))(eq0:derives G(Eq U X)):derives G(obs Q M j n C a X).
Proof.
 apply and_intro;[apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ old))];eqs|exact(and_right _ _ _ (and_left _ _ _ old))]|].
 pose(key:=ArithmeticFactTransport.call_equal G (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[n;C;a;U][n;C;a;X]ltac:(eqs)).
 exact(ArithmeticGuardedPlateauDescent.recurred _ _ _ _ _ key(and_right _ _ _ old)).
Qed.

Theorem at_source G Q K F T R budget v r j n k C D u a U c fr ar h y w name (M:=dst F T R)
 (rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q M j(Succ n)C a U))(source:derives G(Eq U(srt c)))(arg:derives G(raw M k u a ar))(edge:derives G(beta M n fr ar h y w))
 (shape:derives G(Eq(w 3)(var name)))(number:derives G(num M name Zero))(script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):
 derives G(ty M n D y(srt c)).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 assert(raw0:derives G(raw M Zero ar(var name)(w 4)))by
  (eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))))];eqs).
 pose(eq0:=ArithmeticSubstitutionVariableValues.selected_value G _ _ Zero ar name(w 4)(original_model _ _ mm)number raw0).
 assert(rd:derives G(read M n ar(w 1)y))by
  (eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))))];eqs).
 eapply(ArithmeticFusedResidentStamp.sorted_at G Q K F T R budget v r j n k C D u a c ar(w 1)y rs prev).
 apply and_intro;[exact loc|apply and_intro;[exact fit|apply and_intro;[exact(reclassify _ _ _ _ _ _ _ _ _ old source)|]]].
 apply and_intro;[apply and_intro;assumption|apply and_intro;[|exact value]].
 eapply transitive;[eapply ArithmeticCallBounds.forget_successor;exact(and_left _ _ _ (and_right _ _ _ edge))|exact script].
Qed.
Local Abbreviation matched:=ArithmeticFusedResidentSortReturn.matched.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation app:=(binary TApp).
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source.

Lemma domain G Q K M n C D k u U T ar ann b ca av cb bv c name v
 (mq:derives G(conditions Q))(mk:derives G(conditions K))(mm:derives G(conditions M))(original:derives G(ty Q(Succ n)C U T))
 (data0:derives G(matched K M v n D k u U ar ann b ca av cb bv c))(shape:derives G(Eq b(var name)))(number:derives G(num M name Zero)):
 derives G(Eq U(srt c)).
Proof.
 assert(ann0:derives G(Eq ann(srt c))).
 { eapply ArithmeticFusedResidentSortReturn.use;[exact(and_right _ _ _ (and_right _ _ _ data0))|].
   intros J g B m cal rd;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
   pose proof(m _ shape)as vb;cbn[rename_formula]in vb;rewrite ArithmeticArgumentPruning.unary_rename in vb.
   exact(annotation J(rename_parameters g M)(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g b)B(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g c)(rn g name)
    ltac:(lift m mm conditions_rename)cal rd vb ltac:(lift m number fact_rename)). }
 eapply(sort_origin G Q K(Succ n)C U T k ann b c mq mk original).
 pose(head:=and_left _ _ _ data0).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ data0))];eqs.
Qed.

Theorem at_firing G e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w name
 (Q:=ArithmeticSourceLocations.at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q M F v r j))
 (loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))(seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (fnraw:derives G(raw M k u f fr))(argraw:derives G(raw M k u a ar))(edge:derives G(beta M n fr ar h y w))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))
 (shape:derives G(Eq(w 3)(var name)))(number:derives G(num M name Zero))(script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):
 derives G(ty M n D y(srt c)).
Proof.
 pose(data0:=ArithmeticFusedResidentSortReturn.at_firing G e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w
 window rs loc fit seed normal src fnraw argraw edge bs).
 pose(orig:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ src)))).
 pose(eq0:=domain G Q K M n C D k u U(srt ca)ar(w 2)(w 3)ca av cb bv c name v(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs))
 (ArithmeticFusedPathDeclarationProductRanks.compact rs)(ArithmeticFusedPathDeclarationProductRanks.normal rs)orig(and_right _ _ _ data0)shape number).
 exact(at_source G Q K F T R budget v r j n k C D u a U c fr ar h y w name rs prev loc fit(and_left _ _ _ (and_right _ _ _ src))eq0 argraw edge shape number script value).
Qed.
End ArithmeticFusedResidentProjection.
Print Assumptions ArithmeticFusedResidentProjection.at_firing.
