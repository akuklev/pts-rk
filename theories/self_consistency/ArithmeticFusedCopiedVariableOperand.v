(** An argument variable at a copied zero-headed application can only name
    an older declaration. Recover its typing in the original parent context
    from lookup and the two actual histories. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticSelectedVariableClassifier ArithmeticLookupFunctionality ArithmeticHornCases ArithmeticLookupCases ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticShiftCancellation ArithmeticGuardedArgumentEndpoint
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourceTransfer
 ArithmeticTypingContext ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticVariableEndpointTyping ArithmeticOuterVariableEndpoint ArithmeticTermTowerBounds
 ArithmeticTypedSourceLeafPackets ArithmeticVariableIndexObservation ArithmeticDomainSyntax ArithmeticSourceBinderOffsets ArithmeticCallCongruence
 ArithmeticFusedCopiedOperandTyping ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceCopyDescent
 ArithmeticOccurrenceVariableAction ArithmeticFusedSymbolicSelectedAlignment ArithmeticSingleModelSelection.
Module ArithmeticFusedCopiedVariableOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar).
Local Abbreviation raw P o xs:=(fact(syntax_table P)(Succ(syntax_bound P))o xs). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation tier:=ArithmeticTermTowerBounds.iterate.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Lemma same_index G P n D c d A B (mp:derives G(conditions P))(nc:derives G(raw P Natural[c;Zero]))(nd:derives G(raw P Natural[d;Zero]))
 (fn:derives G(ty P n D(var c)(pi A B)))(arg:derives G(ty P n D(var d)A)):derives G Bot.
Proof.
 pose(pr:=ArithmeticLookupFunctionality.lookup_unique G (syntax_bound P)(syntax_table P)D Zero (pi A B) A (original_model _ _ mp)
   (and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index G P n D c Zero(pi A B)mp nc fn))
   (and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index G P n D d Zero A mp nd arg))).
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply right_equality;[exact pr|apply ArithmeticBinaryConstructors.first_bound]].
Qed.

Lemma lower_raw G P W R D T A S i x z (mp:derives G(conditions P))(mr:derives G(model W R(Succ W)))
 (sub:derives G(fact R(Succ W)Substitute[Zero;x;S;z]))(shift:derives G(raw P Shift [Zero;A;S]))
 (lk:derives G(raw P Lookup [xt D T;Succ i;S])):derives G(raw P Lookup [D;i;A]).
Proof.
 pose(B:=syntax_bound P). pose(Y:=syntax_table P). pose(xs:=[xt D T;Succ i;S]).
 eapply ArithmeticHornCases.checker;[|exact (original_model _ _ mp)|exact (and_left _ _ _ lk)|exact (and_right _ _ _ lk)].
 change (ArithmeticHornCases.branches [lookup_zero;lookup_successor] G B Y (Succ B)(invoke Lookup xs)(raw P Lookup [D;i;A])).
 split;[apply ArithmeticLookupCases.zero_rejects_successor|split;[|exact tt]];unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose(f:=fun j=>5+j).
 match goal with |-derives (?E::?C) _=>pose(J:=E::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G B E);pose(h:=here C E)end.
 pose(det:=ArithmeticLookupCases.details J true Y(Succ B)D T(Succ i)S h).
 pose(l:=ArithmeticLookupCases.lookup_premise J Y(Succ B)(invoke Lookup xs)h).
 pose(sh:=ArithmeticLookupCases.shift_premise J true Y(Succ B)(invoke Lookup xs)h).
 pose(ix:=imp_elim _ _ _ (arithmetic J _ (successor_injective _ _))(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ det)))).
 pose(out:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ det))). pose(env:=and_left _ _ _ det).
 pose(P1:=rename_parameters f P). pose(mp1:=ltac:(lift m mp conditions_rename):derives J(conditions P1)).
 pose(mr1:=ltac:(lift m mr model_rename):derives J(model(rn f W)(rn f R)(Succ(rn f W)))).
 assert(sh1:derives J(raw P1 Shift[Zero;Var 3;rn f S])) by (eapply ArithmeticFactTransport.transport;[|exact sh];eqs).
 pose(su:=ltac:(lift m sub fact_rename):derives J(fact(rn f R)(Succ(rn f W))Substitute[Zero;rn f x;rn f S;rn f z])).
 pose(cancel:=ArithmeticShiftCancellation.cross_model J (syntax_bound P1)(syntax_table P1)(rn f W)(rn f R)Zero(rn f x)).
 pose(old:=cancel (Var 3)(rn f S)(rn f z)(original_model _ _ mp1)mr1 sh1 su).
 pose(new:=cancel (rn f A)(rn f S)(rn f z)(original_model _ _ mp1)mr1 ltac:(lift m shift fact_rename)su).
 pose(eq:=transitivity _ _ _ _ (symmetry _ _ _ old)new).
 rewrite fact_rename;eapply ArithmeticFactTransport.transport;[|exact l];eqs.
Qed.

Lemma lower G P q n D T A S i x word len actual(mp:derives G(conditions P))(fq:derives G(frame q))
 (run:derives G(next q n S x word len actual))(shift:derives G(raw P Shift[Zero;A;S]))(lk:derives G(raw P Lookup[xt D T;Succ i;S])):
 derives G(raw P Lookup[D;i;A]).
Proof.
 eapply (ArithmeticGuardedArgumentEndpoint.open_next G q n S x word len actual _ run).
 intros J g z m h;rewrite fact_rename.
 pose proof(m _ lk)as lo;rewrite fact_rename in lo;cbn [map] in lo;rewrite ArithmeticBinaryConstructors.binary_rename in lo.
 pose(mq:=ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename):derives J(frame(ren g q))).
 exact(lower_raw J(rename_parameters g P)(rn g(q 2))(rn g(q 1))(rn g D)(rn g T)(rn g A)(rn g S)(rn g i)(rn g x)z
   ltac:(lift m mp conditions_rename)(and_left _ _ _ mq)(and_left _ _ _ (and_right _ _ _ h))ltac:(lift m shift fact_rename)lo).
Qed.
Lemma older G P M q r n D T A S i d x word len y word0 len0 actual v c
 (mp:derives G(conditions P))(mm:derives G(conditions M))(inc:derives G(ArithmeticTypedSourceTransfer.includes P M))
 (fq:derives G(frame q))(fr:derives G(frame r))(bound:derives G(Le(normal_bound P)v))
 (bs:derives G(Le(tier 384 v)(syntax_bound M)))(bn:derives G(Le(tier 384 v)(normal_bound M)))
 (dom:derives G(ty P n D A(unary TSort c)))(shift:derives G(raw P Shift[Zero;A;S]))
 (idx:derives G(raw P Natural[d;Succ i]))(old:derives G(ty P(Succ n)(xt D T)(var d)S))
 (arg:derives G(next r n(var d)x word len y))(class0:derives G(next q n S x word0 len0 actual)):derives G(typed M n D y A).
Proof.
 pose(lookup:=ArithmeticSelectedVariableClassifier.at_index G P(Succ n)(xt D T)d(Succ i)S mp idx old).
 pose(lk:=lower G P q n D T A S i x word0 len0 actual mp fq class0 shift(and_right _ _ _ lookup)).
 pose(scope:=ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ lookup)).
 pose(coords:=fun j=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G(normal_bound P)(normal_table P)
   ArithmeticNormalizedProgram.Typing [n;D;A;unary TSort c] j dom)bound).
 pose(small:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ scope)(coords 0)).
 pose(ctx:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mp) dom).
 pose(ctx1:=ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Wf _ inc ctx).
 pose(lk1:=ArithmeticTypedSourceTransfer.numeric G P M Lookup _ inc lk).
 pose(idx1:=ArithmeticTypedSourceTransfer.numeric G P M Natural _ inc idx).
 eapply (ArithmeticVariableEndpointTyping.select G M i v _ mm small).
 - eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 128 384);lia|exact bs].
 - intros J f code m num bcode;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
   pose(M1:=rename_parameters f M). pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
   pose proof(m _ bs)as bs1;cbn [rename_formula] in bs1;rewrite ArithmeticTermTowerBounds.iterate_rename in bs1.
   pose proof(m _ bn)as bn1;cbn [rename_formula] in bn1;rewrite ArithmeticTermTowerBounds.iterate_rename in bn1.
   assert(cost:derives J(Le(ArithmeticVariableEndpointTyping.cost(rn f n)(rn f D)code(rn f A))(tier 384(rn f v)))).
   { change 384 with (256+128);rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticVariableEndpointTyping.room;
     first[exact bcode|eapply transitive;[first[exact(m _ (coords 0))|exact(m _ (coords 1))|exact(m _ (coords 2))]|apply ArithmeticTermTowerBounds.increasing]]. }
   pose(vc:=ArithmeticVariableEndpointTyping.at_code J M1(rn f n)(rn f D)code(rn f i)(rn f A)(tier 384(rn f v))mm1
      ltac:(unfold wf in *;lift m ctx1 ArithmeticNormalizedFacts.fact_rename)num ltac:(lift m lk1 fact_rename)(m _ scope)cost bs1 bn1).
   pose proof(m _ arg)as run;rewrite ArithmeticTypedSourceParallelContractum.next_rename,ArithmeticArgumentPruning.unary_rename in run.
   pose(ep:=ArithmeticOuterVariableEndpoint.pinned J M1(ren f r)(rn f n)(var(rn f d))(rn f d)code(rn f i)(rn f x)(rn f word)(rn f len)(rn f y)
      mm1 ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)(eq_reflexivity _ _)ltac:(lift m idx1 fact_rename)num (and_right _ _ _ vc)run).
   pose(e:=symmetry _ _ _ ep);apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ vc)]|
     eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ vc)]];eqs.
Qed.
Lemma successor_index G P n D c d A B Z (mp:derives G(conditions P))(nc:derives G(raw P Natural[c;Zero]))
 (fn:derives G(ty P n D(var c)(pi A B)))(arg:derives G(ty P n D(var d)A))
 (use:forall J f i,mv G J f->derives J(raw(rename_parameters f P)Natural[rn f d;Succ i])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticVariableIndexObservation.observe G P n D d A Z mp arg).
 intros J f idx m num;eapply (ArithmeticVariableIndexObservation.split J (rename_parameters f P)(rn f d)idx _ num).
 - intros K g more zero0;apply false_elim.
   pose(both:=join _ _ _ _ _ m more). pose(fg:=fun j=>g(f j)).
   pose proof(both _ fn)as fn1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in fn1.
   pose proof(both _ arg)as ar1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ar1.
   change(derives K(raw(rename_parameters g(rename_parameters f P))Natural[rn g(rn f d);Zero]))in zero0.
   rewrite ArithmeticSingleModelSelection.model_comp,rename_term_comp in zero0.
   exact(same_index K (rename_parameters fg P)(rn fg n)(rn fg D)(rn fg c)(rn fg d)(rn fg A)(rn fg B)
       ltac:(lift both mp conditions_rename)ltac:(lift both nc fact_rename)zero0 fn1 ar1).
 - intros K g i more num1;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   change(derives K(raw(rename_parameters g(rename_parameters f P))Natural[rn g(rn f d);Succ i]))in num1.
   rewrite ArithmeticSingleModelSelection.model_comp,rename_term_comp in num1.
   exact(use K _ i (join _ _ _ _ _ m more)num1).
Qed.

Theorem at_copy G X K M q r n D A B c d U V s x word len y domword domlen actual v ca
 (P:=ArithmeticSelectedStampWitness.obs X)
 (mp:derives G(conditions P))(mm:derives G(conditions M))(inc:derives G(ArithmeticTypedSourceTransfer.includes P M))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(idx:derives G(ArithmeticOccurrenceVariableAction.num K c Zero))
 (fq:derives G(frame q))(fr:derives G(frame r))(bound:derives G(Le(normal_bound P)v))
 (bs:derives G(Le(tier 384 v)(syntax_bound M)))(bn:derives G(Le(tier 384 v)(normal_bound M)))
 (dom:derives G(ty P n D A(unary TSort ca)))
 (inner:derives G(ArithmeticOriginalApplicationOccurrences.origin X(Succ n)(xt D(pi A B))(var c)(var d)(pi U V)s))
 (arun:derives G(next r n(var d)x word len y))(drun:derives G(next q n(s 0)x domword domlen actual)):
 derives G(typed M n D y A).
Proof.
 pose(part:=and_left _ _ _ (and_right _ _ _ inner)). pose(fn:=and_left _ _ _ part).
 pose(arg:=and_left _ _ _ (and_right _ _ _ part)).
 pose(nc:=ArithmeticFusedSymbolicSelectedAlignment.source_number G P(Succ n)(xt D(pi A B))c(pi(s 0)(s 1))K Zero mp fn mk idx).
 pose(sh:=ArithmeticFusedCopiedOperandTyping.domain G X K n D A B c(var d)U V s mp mk idx inner).
 eapply (successor_index G P(Succ n)(xt D(pi A B))c d(s 0)(s 1)_ mp nc fn arg).
 intros J f i m num;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose proof(m _ dom)as dom1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in dom1.
 pose proof(m _ arg)as arg1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in arg1.
 pose proof(m _ arun)as run;rewrite ArithmeticTypedSourceParallelContractum.next_rename,ArithmeticArgumentPruning.unary_rename in run.
 eapply (older J(rename_parameters f P)(rename_parameters f M)(ren f q)(ren f r)(rn f n)(rn f D)(pi(rn f A)(rn f B))(rn f A)(rn f(s 0))
    i(rn f d)(rn f x)(rn f word)(rn f len)(rn f y)(rn f domword)(rn f domlen)(rn f actual)(rn f v)(rn f ca)
    ltac:(lift m mp conditions_rename)ltac:(lift m mm conditions_rename)ltac:(lift m inc ArithmeticTypedSourceTransfer.includes_rename)
    ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)(m _ bound)).
 - pose proof(m _ bs)as h;cbn [rename_formula] in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(m _ bn)as h;cbn [rename_formula] in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - exact dom1.
 - lift m sh fact_rename.
 - exact num.
 - exact arg1.
 - exact run.
 - lift m drun ArithmeticTypedSourceParallelContractum.next_rename.
Qed.
End ArithmeticFusedCopiedVariableOperand.
Print Assumptions ArithmeticFusedCopiedVariableOperand.same_index.
Print Assumptions ArithmeticFusedCopiedVariableOperand.lower.
Print Assumptions ArithmeticFusedCopiedVariableOperand.older.
Print Assumptions ArithmeticFusedCopiedVariableOperand.at_copy.
