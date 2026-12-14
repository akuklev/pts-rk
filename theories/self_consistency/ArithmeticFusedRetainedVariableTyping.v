(** At a retained variable-headed call, the actual argument digit has the
    callee's annotation. Both lookups follow the physical declaration path.
    This gives the sort comparison with no limit on the callee grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationChildLookup ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetLambdaPath
 ArithmeticFusedRetainedVariableArgument ArithmeticFusedRetainedSelectedDomain ArithmeticFusedRetainedPaidReturn ArithmeticFusedPaidClassifierAgreement
 ArithmeticFusedMarkedOperandHistory ArithmeticFusedZeroHead ArithmeticFusedCompactVariableOrigin ArithmeticVariableEndpointTyping ArithmeticTypedSourceTransfer
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypingContext ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticNaturalFunctionality ArithmeticTreeDeductions
 ArithmeticReadbackParallelAtomic ArithmeticFusedSpineImages ArithmeticNormalizedFacts ArithmeticTypingOffsetParameters ArithmeticCallBounds
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSourceModelWitnesses.
Module ArithmeticFusedRetainedVariableTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation inert u:=(Not(ArithmeticTypedEnvironmentSyntax.lambda u)).
Local Abbreviation ret:=ArithmeticFusedRetainedPaidReturn.returned. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma at_copy G Q F T R budget v r p q root s D C X A h (older:bool) i code y
 (M:=dst F T R)(n:=s 0)(k:=s 2)(base:basis G Q F T R budget v r p q root s D C)
 (dom:derives G(row M n k(s 3)X A h A))(aa:derives G(Le A v))(idx:derives G(raw Q Natural[code;i]))
 (guard:derives G(if older then Le k i else Le(Succ i)k))(range0:derives G(Le(Succ(if older then Succ i else i))(Succ n)))
 (lk:derives G(raw Q Lookup[s 1;if older then Succ i else i;X]))(e:derives G(Eq y(var code))):
 derives G(And(typed M n D y A)(inert y)).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base). pose(live:=ArithmeticFusedPathDeclarationHead.physical base).
 pose(mq:=and_left _ _ _ rd). pose(mm:=and_left _ _ _ (and_right _ _ _ rd)).
 pose(bd:=ArithmeticFusedPathDeclarationHead.small base). pose(pay:=ArithmeticFusedPathDeclarationHead.funds base).
 pose(start:=ArithmeticFusedPathDeclarationHead.start base). pose(fr:=ArithmeticFusedPathDeclarationHead.frame base).
 pose(cut:=ArithmeticFusedPathDeclarationHead.cut0 base). pose(hit:=and_left _ _ _ (and_right _ _ _ live)).
 pose(form:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ live))))).
 pose(box:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ (and_left _ _ _ live)).
 pose(boundD:=ArithmeticFusedSymbolicTargetWindow.bound _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ live)))(and_left _ _ _ (and_right _ _ _ box))).
 pose(path:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ rd fr start hit).
 pose(dep:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ path)).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd))).
 assert(room:derives G(Le n(ArithmeticTypingOffsetParameters.amount F))).
 { eapply transitive;[exact(and_left _ _ _ box)|eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))))|
   eapply transitive;[apply increasing|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ alloc)))]]]. }
 assert(target:derives G(raw M Lookup[D;i;A])).
 { destruct older.
   - exact(ArithmeticFusedPathDeclarationChildLookup.older _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd fr start cut(ArithmeticFusedPathDeclarationHead.ctx base)hit form guard lk dom).
   - exact(ArithmeticFusedPathDeclarationChildLookup.below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd fr start cut hit form room guard lk dom). }
 assert(within:derives G(Le(Succ i)n))by(destruct older;[exact(ArithmeticDiscreteOrder.reflects _ _ _ range0)|exact(transitive _ _ _ _ guard dep)]).
 pose(nn:=transitive _ _ _ _ (and_left _ _ _ box)(and_right _ _ _ bd)).
 pose(cc:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural[code;i]0 idx))(and_left _ _ _ bd)).
 pose(top:=increasing 128 G v).
 pose(cost:=ArithmeticVariableEndpointTyping.room G n D code A(iterate 128 v)(transitive _ _ _ _ nn top)
    (transitive _ _ _ _ boundD(monotone 128 G _ _ (and_right _ _ _ bd)))(transitive _ _ _ _ cc top)(transitive _ _ _ _ aa top)).
 assert(paid:derives G(Le(iterate 256(iterate 128 v))(iterate 3413 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 pose(out:=ArithmeticVariableEndpointTyping.at_code G M n D code i A _ mm form
   (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ (ArithmeticFusedPathDeclarationHead.inside base)idx)target within cost
   (transitive _ _ _ _ paid(and_left _ _ _ pay))(transitive _ _ _ _ paid(and_right _ _ _ pay))).
 pose(rev:=symmetry _ _ _ e);apply and_intro.
 - apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ out)| |exact(and_right _ _ _ out)];eqs.
 - exact(ArithmeticFusedSpineImages.transfer G(var code)y rev(ArithmeticReadbackParallelAtomic.leaf_head G true code)).
Qed.

Theorem proper G Q F T R budget v r p q root s D C V0 name arg U V A t B x pass last len L j y
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (pt:derives G(point Q F r n k(s 1)D u V0))(callee:derives G(Eq u(lam A t)))(exposed:derives G(Eq V0(pi A B)))
 (idx:derives G(raw Q Natural[name;k]))(fn:derives G(ty Q(Succ n)(s 1)(var name)(pi U V)))(arg0:derives G(ty Q(Succ n)(s 1)(var arg)U))
 (sub:derives G(raw Q Substitute[k;u;var arg;x]))(fp:derives G(frame pass))(at0:derives G(pos pass n x last len L j y))
 (ann:derives G(nf M n A)):derives G(And(typed M n D y A)(inert y)).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base). pose(mm:=and_left _ _ _ (and_right _ _ _ rd)).
 pose(bd:=ArithmeticFusedPathDeclarationHead.small base). pose(pay:=ArithmeticFusedPathDeclarationHead.funds base).
 pose(op:=ArithmeticFusedRetainedSelectedDomain.classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base pt idx fn).
 assert(whole:derives G(raw M Substitute[k;u;pi U V;pi A B]))by(eapply ArithmeticFactTransport.transport;[|exact op];eqs).
 pose(rawA:=ArithmeticFusedRetainedSelectedDomain.domain _ _ _ _ _ _ _ _ mm whole).
 pose(ub:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;var arg;x]1 sub))(and_left _ _ _ bd)).
 pose(aa:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TLam A t))(left_equality _ _ _ _ callee ub)).
 pose(nn:=transitive _ _ _ _ (and_left _ _ _ (ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))))(and_right _ _ _ bd)).
 eapply(ArithmeticFusedRetainedSelectedDomain.read_domain G M v n k u U A _ mm pay nn aa ann rawA).
 intros J g h m domain.
 pose(bb:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base).
 pose proof(m _ sub)as sf;rewrite fact_rename in sf;cbn[map rename_term]in sf;rewrite ArithmeticArgumentPruning.unary_rename in sf.
 pose proof(m _ fn)as op1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in op1.
 pose proof(m _ arg0)as a1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in a1.
 cbn[rename_formula Not];rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply(ArithmeticFusedRetainedVariableArgument.copied J(rename_parameters g Q)(Succ(rn g n))(rn g(s 1))(rn g k)(rn g u)(rn g name)(rn g arg)(rn g U)(rn g V)(rn g x)
   (rr g pass)(rn g n)(rn g last)(rn g len)(rn g L)(rn g j)(rn g y)_ ltac:(lift m (and_left _ _ _ rd) conditions_rename)
   ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)ltac:(lift m idx fact_rename)op1 a1 sf ltac:(lift m at0 ArithmeticFusedMarkedOperandHistory.position_ren)).
 intros K f older i code more num guard range0 lk _ e.
 pose(b2:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ more bb).
 cbn[rename_formula Not];rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticTypedEnvironmentSyntax.lambda_rename.
 exact(at_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ older i code _ b2 ltac:(lift more domain ArithmeticCapturedBinderRows.row_ren)
   (more _ (m _ aa))num guard range0 lk e).
Qed.

Theorem price G Q F T R budget v r p q root s D C V0 name arg U V A t B x pass last len L j y result c cv d dv ca i cb l
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (pt:derives G(point Q F r n k(s 1)D u V0))(callee:derives G(Eq u(lam A t)))(exposed:derives G(Eq V0(pi A B)))
 (idx:derives G(raw Q Natural[name;k]))(fn:derives G(ty Q(Succ n)(s 1)(var name)(pi U V)))(arg0:derives G(ty Q(Succ n)(s 1)(var arg)U))
 (sub:derives G(raw Q Substitute[k;u;var arg;x]))(fp:derives G(frame pass))(at0:derives G(pos pass n x last len L j y))
 (paid:derives G(ret M n D y A t B result(srt c)ca i cb l))(seen:derives G(sorted M n D result d dv))
 (num:derives G(ArithmeticTypedSourcePackets.nat_value M c cv)):derives G(And(Eq c d)(Eq cv dv)).
Proof.
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))).
 pose(cert:=and_left _ _ _ paid). pose(normal:=and_left _ _ _ cert). pose(reads:=and_right _ _ _ paid).
 pose(val:=proper G Q F T R budget v r p q root s D C V0 name arg U V A t B x pass last len L j y base pt callee exposed idx fn arg0 sub fp at0
   (and_left _ _ _ (ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.PiNode _ _ _ mm normal))).
 pose(eq0:=ArithmeticFusedPaidClassifierAgreement.sort_code G M n D y A t B result c d ca i cb l mm normal(and_right _ _ _ cert)(and_left _ _ _ val)
  ltac:(apply imp_intro,false_elim;eapply imp_elim;[apply under;exact(and_right _ _ _ val)|apply here])
  (and_left _ _ _ reads)(and_right _ _ _ reads)(and_left _ _ _ seen)).
 apply and_intro;[exact eq0|]. eapply ArithmeticNaturalFunctionality.natural_unique;[exact(original_model _ _ mm)|exact num|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ seen)];split;[apply symmetry;exact eq0|split;[apply eq_reflexivity|exact tt]].
Qed.
End ArithmeticFusedRetainedVariableTyping.
Print Assumptions ArithmeticFusedRetainedVariableTyping.proper.
Print Assumptions ArithmeticFusedRetainedVariableTyping.price.
