(** Recover the entire signed application occurrence in the compact checker.
    The original operator typing determines the hidden product. Its two
    sorts and the raw dependent substitution agree across the two models,
    while each checker keeps its own readback certificates. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticNormalizedProgram ArithmeticNormalizedApplicationOrigin ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticTypingFunctionality ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticSubstitutionCrossModel ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroHead ArithmeticSourceModelWitnesses
 ArithmeticFusedBinderSelectedGrades ArithmeticWorkerBodyLabelledLambda ArithmeticFusedReturnedProductHead ArithmeticFusedFixedHeadRead
 ArithmeticFusedCalleeReturnedScripts ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticCallCongruence ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSourceSubstitutionReadbackPrice.
Module ArithmeticFusedCompactSpineOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation sub M y B raw:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;y;B;raw]).
Local Abbreviation fields:=ArithmeticNormalizedApplicationOrigin.parts. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Ltac every h := ea_project h.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Lemma agree G Q M n D f y C U V a i b j raw h k U1 V1 a1 i1 b1 j1 raw1 h1 k1
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(inc0:derives G(inc Q M))
 (local0:derives G(fields Q n D f y C U1 V1 a1 i1 b1 j1 raw1 h1 k1))
 (signed:derives G(fields M n D f y C U V a i b j raw h k)):
 derives G(fields Q n D f y C U V a i b j raw h1 k1).
Proof.
 pose(move:=ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing).
 pose(op:=move _ inc0(and_left _ _ _ local0)).
 pose(e:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mm)(normal_model _ _ mm)op(and_left _ _ _ signed)).
 pose(eU:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ e).
 pose(eV:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ e).
 pose(ed:=ArithmeticBinaryConstructors.binary_equal G GExtend D U1 D U(eq_reflexivity _ _)eU).
 assert(dom0:derives G(ty Q n D U1(srt a1)))by every local0.
 assert(cod0:derives G(ty Q(Succ n)(xt D U1)V1(srt b1)))by every local0.
 assert(dom:derives G(ty Q n D U(srt a1)))by(eapply ArithmeticFactTransport.transport;[|exact dom0];eqs).
 assert(cod:derives G(ty Q(Succ n)(xt D U)V(srt b1)))by(eapply ArithmeticFactTransport.transport;[|exact cod0];eqs).
 assert(same:forall l E t c m c' m',derives G(ty Q l E t(srt c))->derives G(num Q c m)->
   derives G(ty M l E t(srt c'))->derives G(num M c' m')->derives G(And(Eq c c')(Eq m m'))).
 { intros l E t c g c' g' ht nm ht' nm'. eapply ArithmeticFusedBinderSelectedGrades.same;[exact mm|apply and_intro|apply and_intro];
   first[exact(move _ inc0 ht)|exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc0 nm)|assumption]. }
 pose(first:=same n D U a1 i1 a i dom ltac:(every local0)ltac:(every signed)ltac:(every signed)).
 pose(second:=same(Succ n)(xt D U)V b1 j1 b j cod ltac:(every local0)ltac:(every signed)ltac:(every signed)).
 pose(ea:=and_left _ _ _ first). pose(ei:=and_right _ _ _ first).
 pose(eb:=and_left _ _ _ second). pose(ej:=and_right _ _ _ second).
 assert(sa:derives G(Eq(srt a1)(srt a)))by(apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact ea]).
 assert(sb:derives G(Eq(srt b1)(srt b)))by(apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eb]).
 assert(rs0:derives G(sub Q y V1 raw1))by every local0.
 assert(rs:derives G(sub Q y V raw1))by(eapply ArithmeticFactTransport.transport;[|exact rs0];eqs).
 pose(er:=ArithmeticSubstitutionCrossModel.unique G(syntax_bound Q)(syntax_table Q)(syntax_bound M)(syntax_table M)Zero y V raw1 raw
   (original_model _ _ mq)(original_model _ _ mm)rs ltac:(every signed)).
 assert(arg:derives G(ty Q n D y U1))by every local0.
 assert(res:derives G(ty Q n D C(srt b1)))by every local0.
 assert(rd:derives G(read Q n raw1 h1 C))by every local0.
 assert(na:derives G(num Q a1 i1))by every local0.
 assert(nb:derives G(num Q b1 j1))by every local0.
 unfold fields,ArithmeticNormalizedApplicationOrigin.parts.
 do 10 (apply and_intro;[shelve|]);shelve. Unshelve.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ local0)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact arg];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact dom];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact cod];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact res];eqs.
 - every local0.
 - every local0.
 - eapply ArithmeticFactTransport.transport;[|exact rs];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact rd];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact na];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact nb];eqs.
Qed.

Theorem from_parent G Q M n D f y C U V a i b j raw h k X
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(inc0:derives G(inc Q M))
 (parent:derives G(typed Q n D(app f y)C))(signed:derives G(fields M n D f y C U V a i b j raw h k))
 (go:forall J g d s,mv G J g->derives J(fields(rename_parameters g Q)(rn g n)(rn g D)(rn g f)(rn g y)(rn g C)
    (rn g U)(rn g V)(rn g a)(rn g i)(rn g b)(rn g j)(rn g raw)d s)->derives J(rename_formula g X)):derives G X.
Proof.
 pose(kids:=ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.AppNode n f y mq(and_right _ _ _ parent)).
 eapply(ArithmeticNormalizedApplicationOrigin.observe G Q n D f y C X mq(and_left _ _ _ parent)(and_right _ _ _ kids)).
 intros J g U1 V1 ca av cb bv z d s m fs. apply(go J g d s m).
 eapply agree;[lift m mq conditions_rename|lift m mm conditions_rename|lift m inc0 ArithmeticTypedSourceTransfer.includes_rename|exact fs|
 lift m signed ArithmeticNormalizedApplicationOrigin.parts_ren].
Qed.
Local Abbreviation packet:=ArithmeticFusedCalleeReturnedScripts.packet.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation path:=ArithmeticHeadPathProgram.fact. Local Abbreviation std:=ArithmeticStandardProgram.fact.

Definition heads G Q M n D f y A B ca av cb bv raw h L U X:=forall J g d k W N P Z R T H S0
  left right count i j,mv G J g->
  derives J(fields(rename_parameters g Q)(rn g n)(rn g D)(rn g f)(rn g y)(pi(rn g L)(rn g U))
    (rn g A)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g raw)d k)->
  derives J(chain W N P Z R T H S0)->derives J(Le(Add count(Add i j))d)->
  derives J(path P H(rn g n)(rn g raw)count(pi left right))->
  derives J(std Z S0(rn g n)left i(rn g L))->derives J(std Z S0(Succ(rn g n))right j(rn g U))->
  derives J(packet(rename_parameters g Q)(rn g n)left right(rn g L)(rn g U)count d)->
  derives J(packet(rename_parameters g M)(rn g n)left right(rn g L)(rn g U)count(rn g h))->derives J(rename_formula g X).

Theorem signed_head G Q X n D f y L U o goal
 (mq:derives G(conditions Q))(mm:derives G(conditions(obs X)))(incl:derives G(inc Q(obs X)))
 (parent:derives G(typed Q n D(app f y)(pi L U)))(origin:derives G(ArithmeticOriginalApplicationOccurrences.origin X n D f y(pi L U)o))
 (use:heads G Q(obs X)n D f y(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 6)(o 7)L U goal):derives G goal.
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ origin)).
 assert(large:derives G(read(obs X)n(o 6)(o 7)(pi L U)))by every old.
 eapply(from_parent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ goal mq mm incl parent old).
 intros J g d k move small.
 rewrite ArithmeticBinaryConstructors.binary_rename in small.
 assert(rd:derives J(read(rename_parameters g Q)(rn g n)(rn g(o 6))d(pi(rn g L)(rn g U))))by every small.
 eapply(ArithmeticFusedReturnedProductHead.from_read J(rename_parameters g Q)(rn g n)(rn g(o 6))d(rn g L)(rn g U)_
   ltac:(lift move mq conditions_rename)rd).
 intros K l W N P Z R T H S0 left right count i j more graphs charge at0 dl dr child.
 pose(gl:=fun v=>l(g v)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ move more).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ small)as compact;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename,
   ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in compact.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in child.
 rewrite !rename_term_comp in at0,dl,dr.
 eapply(use K gl(rn l d)(rn l k)W N P Z R T H S0 left right count i j both compact graphs charge at0 dl dr child).
 eapply(ArithmeticFusedFixedHeadRead.at_path K(rename_parameters gl(obs X))W R N T P H(rn gl n)(rn gl(o 6))count left right(rn gl(o 7))(rn gl L)(rn gl U)).
 - lift both mm conditions_rename.
 - exact(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ graphs).
 - exact(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ graphs).
 - exact(ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ graphs).
 - exact at0.
 - pose proof(both _ large)as r;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in r;exact r.
Qed.
End ArithmeticFusedCompactSpineOrigin.
Print Assumptions ArithmeticFusedCompactSpineOrigin.from_parent.
Print Assumptions ArithmeticFusedCompactSpineOrigin.signed_head.
