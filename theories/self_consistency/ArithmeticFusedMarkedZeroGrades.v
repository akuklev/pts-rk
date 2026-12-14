(** The selected variable at cutoff zero has the two sort codes of the
    signed operand. The shift checker is constructed from the observed
    typing, so no separately initialized lambda occurrence is required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces
 ArithmeticFreshProductGrades ArithmeticSelectedStampPrefixSupply ArithmeticGreedyClassifierGrades ArithmeticSourceModelWitnesses ArithmeticFactTransport
 ArithmeticSelectedStampWitness ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedMarkedCallerReturn ArithmeticFusedMarkedCalleeHistory
 ArithmeticFusedSelectedProductFrame ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticFusedSymbolicSelectedAlignment
 ArithmeticOriginalApplicationOccurrences ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNaturalModelRecovery.
Module ArithmeticFusedMarkedZeroGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation val P c i:=(fact(syntax_table P)(Succ(syntax_bound P))Natural[c;i]).
Local Abbreviation room:=ArithmeticFusedSymbolicDeclarationRead.room. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.

Lemma shifted G P Y n D A B code v a i b j name U V ca x cb y
 (mp:derives G(conditions P))(my:derives G(conditions Y))
 (normal:derives G(nf P n(pi A B)))(whole:derives G(sorted P n D(pi A B)code v))
 (source:derives G(grades P n D A B a i b j))
 (fn:derives G(ty Y(Succ n)(xt D(pi A B))(var name)(pi U V)))(idx:derives G(val Y name Zero))
 (at_use:derives G(grades Y(Succ n)(xt D(pi A B))U V ca x cb y)):derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.shift G(Add(syntax_bound P)(normal_bound P))).
 intros J f F m size cfg.
 pose(P1:=rename_parameters f P). pose(Y1:=rename_parameters f Y).
 pose(inc:=ArithmeticSelectedStampPrefixSupply.base J F P1 ltac:(lift m mp conditions_rename) cfg size).
 pose(p:=fun k=>nth k [rn f n;rn f D;rn f A;rn f B;rn f code;rn f v;rn f a;rn f i;rn f b;rn f j;
    rn f name;rn f U;rn f V;rn f ca;rn f x;rn f cb;rn f y]Zero).
 apply (ArithmeticFreshProductGrades.matches J F Y1 p).
 unfold ArithmeticFreshProductGrades.premises,ArithmeticFreshProductGrades.ctx,ArithmeticFreshProductGrades.decl,ArithmeticFreshProductGrades.use_pi,p;cbn [nth].
 apply and_intro;[exact cfg|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift m my conditions_rename|]].
 pose proof(m _ normal)as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nn.
 pose proof(m _ whole)as ww;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in ww.
 pose proof(m _ fn)as ff;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ff.
 pose proof(m _ at_use)as gg;rewrite ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename in gg.
 apply and_intro;[exact (ArithmeticTypedSourceTransfer.auxiliary J _ _ ArithmeticNormalizedProgram.Normal _ inc nn)|].
 apply and_intro;[eapply ArithmeticGreedyClassifierGrades.lift_sort;[exact inc|exact ww]|].
 apply and_intro;[eapply ArithmeticRankedLookupInterfaces.copy;[exact inc|lift m source ArithmeticRankedLookupInterfaces.grades_ren]|].
 apply and_intro;[exact ff|apply and_intro;[lift m idx fact_rename|exact gg]].
Qed.

Lemma grades_at_zero G Q n D A B u code v a i b j name U V ca x cb y
 (mq:derives G(conditions Q))(operand:derives G(ty Q n D u(pi A B)))
 (whole:derives G(sorted Q n D(pi A B)code v))(source:derives G(grades Q n D A B a i b j))
 (fn:derives G(ty Q(Succ n)(xt D(pi A B))(var name)(pi U V)))(idx:derives G(val Q name Zero))
 (at_use:derives G(grades Q(Succ n)(xt D(pi A B))U V ca x cb y)):derives G(And(Eq x i)(Eq y j)).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G(room Q));intros J f R N T E m _ _ _ _ mm.
 rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren in mm.
 pose(Q1:=rename_parameters f Q). pose(M:=ArithmeticTypedModelSyntax.instance(room Q1)R N T E).
 pose(mq1:=ltac:(lift m mq conditions_rename):derives J(conditions Q1)).
 assert(space:derives J(ArithmeticFusedMarkedCallerReturn.covers M Q1)).
 { apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose(inc:=ArithmeticFusedMarkedCallerReturn.include_source _ _ _ mq1 mm space).
 pose proof(m _ operand)as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in op.
 pose(nn:=ArithmeticFusedMarkedCalleeHistory.classifier_normal J Q1 M (rn f n)(rn f D)(rn f u)(pi(rn f A)(rn f B))mq1 mm
   (and_left _ _ _ space)(and_right _ _ _ space)op).
 pose proof(m _ whole)as ww;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in ww.
 pose proof(m _ fn)as ff;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ff.
 pose proof(m _ at_use)as gg;rewrite ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename in gg.
 exact (shifted J M Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm mq1 nn
   (ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ inc ww)
   (ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ inc ltac:(lift m source ArithmeticRankedLookupInterfaces.grades_ren))
   ff ltac:(lift m idx fact_rename)gg).
Qed.

Theorem at_mark G X table K n D u T mark code v A t B a i b j tag al bl height name arg U V s
 (Q:=obs X)(mq:derives G(conditions Q))(mk:derives G(ArithmeticOccurrenceCopyDescent.models K))
 (hit:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))
 (signed:derives G(ArithmeticFusedSelectedProductFrame.functional X table n D u T mark v A t B a i b j tag al bl height))
 (operand:derives G(ty Q n D u T))(price:derives G(sorted Q n D T code v))
 (inner:derives G(ArithmeticOriginalApplicationOccurrences.origin X(Succ n)(xt D(pi A B))(var name)arg(pi U V)s)):
 derives G(And(Eq(s 2)a)(Eq(s 4)b)).
Proof.
 pose(shape:=and_left _ _ _ (and_right _ _ _ signed)).
 assert(op:derives G(ty Q n D u(pi A B))) by (eapply ArithmeticFactTransport.transport;[|exact operand];repeat first[split|apply eq_reflexivity|exact shape|exact tt]).
 assert(wh:derives G(sorted Q n D(pi A B)code v)).
 { apply and_intro;[|field price];eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ price)];repeat first[split|apply eq_reflexivity|exact shape|exact tt]. }
 pose(part:=and_left _ _ _ (and_right _ _ _ inner)).
 pose(fn:=and_left _ _ _ part).
 pose(num:=ArithmeticFusedSymbolicSelectedAlignment.source_number G Q(Succ n)(xt D(pi A B))name(pi(s 0)(s 1))K Zero mq fn mk hit).
 assert(src:derives G(grades Q n D A B a i b j)) by field signed.
 assert(gs:derives G(grades Q(Succ n)(xt D(pi A B))(s 0)(s 1)(s 2)(s 3)(s 4)(s 5))) by (apply and_intro;apply and_intro;field part).
 pose(agree:=grades_at_zero G Q n D A B u code v a i b j name(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)mq op wh src fn num gs).
 apply and_intro.
 - eapply (ArithmeticNaturalModelRecovery.cross_injective G (syntax_bound Q)(syntax_table Q)(syntax_bound Q)(syntax_table Q)(s 2)a i
     (original_model _ _ mq)(original_model _ _ mq));[|field(and_left _ _ _ src)].
   eapply (ArithmeticFactTransport.transport G _ _ Natural [s 2;s 3]);[exact(eq_reflexivity _ _,(and_left _ _ _ agree,tt))|field part].
 - eapply (ArithmeticNaturalModelRecovery.cross_injective G (syntax_bound Q)(syntax_table Q)(syntax_bound Q)(syntax_table Q)(s 4)b j
     (original_model _ _ mq)(original_model _ _ mq));[|field(and_right _ _ _ src)].
   eapply (ArithmeticFactTransport.transport G _ _ Natural [s 4;s 5]);[exact(eq_reflexivity _ _,(and_right _ _ _ agree,tt))|field part].
Qed.
End ArithmeticFusedMarkedZeroGrades.
Print Assumptions ArithmeticFusedMarkedZeroGrades.at_mark.
