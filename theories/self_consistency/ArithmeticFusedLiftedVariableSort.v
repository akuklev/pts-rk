(** Sort comparison at a variable in the lifted codomain. At index zero
    the domain substitution fixes the observed declaration. At index one
    a sort lookup contradicts the callee's product type. Both older lookups
    reduce to the same parent context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticMaximumFunctionality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows ArithmeticFusedSymbolicDeclarationExtension
 ArithmeticSelectedVariableClassifier ArithmeticSelectedCodomainLeaves ArithmeticRankedSubstitutionVariable ArithmeticSortedLookupExtension
 ArithmeticTreeDeductions ArithmeticLookupFunctionality ArithmeticNaturalFunctionality ArithmeticOperationLeaves ArithmeticRigidReadback
 ArithmeticSourceModelWitnesses ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedLiftedVariableSort.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation lk Q D i a:=(raw Q Lookup[D;i;srt a]). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac lookup_up m h:=let z:=fresh in pose proof(m _ h)as z;rewrite fact_rename in z;cbn[map rename_term]in z;
 repeat rewrite ArithmeticBinaryConstructors.binary_rename in z;rewrite ArithmeticArgumentPruning.unary_rename in z;exact z.

Lemma previous G Q C U i a (mq:derives G(conditions Q))(old:derives G(lk Q(xt C U)(Succ i)a)):derives G(lk Q C i a).
Proof.
 eapply(ArithmeticFusedSymbolicDeclarationExtension.previous G Q C U i(srt a)_ (original_model _ _ mq)old).
 intros J g t m src sh;rewrite ArithmeticArgumentPruning.unary_rename in sh.
 pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions(rename_parameters g Q))).
 pose(e:=ArithmeticSelectedCodomainLeaves.sort_input _ _ _ _ _ _ _ (original_model _ _ cfg)sh).
 rewrite fact_rename;cbn[map rename_term];rewrite ArithmeticArgumentPruning.unary_rename.
 eapply ArithmeticFactTransport.transport;[|exact src];eqs.
Qed.

Lemma at_zero G Q C U a (mq:derives G(conditions Q))(src:derives G(lk Q(xt C U)Zero a)):derives G(Eq U(srt a)).
Proof. exact(ArithmeticSelectedCodomainLeaves.sort_input _ _ _ _ _ _ _ (original_model _ _ mq)
 (ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ (original_model _ _ mq)src)). Qed.

Lemma innermost G Q n D T U L u x h a b (mq:derives G(conditions Q))(r:derives G(row Q n Zero u U x h L))
 (old:derives G(lk Q(xt(xt D T)U)Zero a))(new:derives G(lk Q(xt D L)Zero b)):derives G(Eq a b).
Proof.
 pose(ea:=at_zero _ _ _ _ _ mq old). pose(eb:=at_zero _ _ _ _ _ mq new).
 assert(sub:derives G(raw Q Substitute[Zero;u;srt a;x]))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ r)];eqs).
 pose(fixed0:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ mq)sub).
 assert(rd:derives G(read Q n(srt a)h L))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ r)];eqs).
 pose(e:=ArithmeticRigidReadback.leaf G false _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)rd).
 apply ArithmeticTreeDeductions.unary_injective with(tag:=TSort);exact(transitivity _ _ _ _ e eb).
Qed.

Lemma outer G Q D T U L i a b (mq:derives G(conditions Q))(pos:derives G(Le(Succ Zero)i))
 (old:derives G(lk Q(xt(xt D T)U)(Succ i)a))(new:derives G(lk Q(xt D L)i b)):derives G(Eq a b).
Proof.
 pose(p:=previous _ _ _ _ _ _ mq old).
 eapply(ArithmeticSortedLookupExtension.split_index G i(Eq a b)).
 - intros J g m e;apply false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible J Zero)|eapply right_equality;[exact e|exact(m _ pos)]].
 - intros J g j m e;pose(P:=rename_parameters g Q). pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
   assert(l0:derives J(lk P(xt(rn g D)(rn g T))(rn g i)(rn g a)))by lookup_up m p.
   assert(r0:derives J(lk P(xt(rn g D)(rn g L))(rn g i)(rn g b)))by lookup_up m new.
   assert(l1:derives J(lk P(xt(rn g D)(rn g T))(Succ j)(rn g a)))by(eapply ArithmeticFactTransport.transport;[|exact l0];eqs).
   assert(r1:derives J(lk P(xt(rn g D)(rn g L))(Succ j)(rn g b)))by(eapply ArithmeticFactTransport.transport;[|exact r0];eqs).
   pose(same:=ArithmeticLookupFunctionality.lookup_unique J _ _ (rn g D)j(srt(rn g a))(srt(rn g b))(original_model _ _ cfg)
    (previous _ _ _ _ _ _ cfg l1)(previous _ _ _ _ _ _ cfg r1)).
   exact(ArithmeticTreeDeductions.unary_injective _ _ _ _ same).
Qed.

Theorem compare G Q n D T U L u dr dh raised name ar h H a b A B
 (mq:derives G(conditions Q))(product:derives G(Eq T(pi A B)))(domain:derives G(row Q n Zero u U dr dh L))
 (old:derives G(ty Q(Succ(Succ n))(xt(xt D T)U)(var name)(srt a)))
 (observed:derives G(ty Q(Succ n)(xt D L)H(srt b)))
 (cod:derives G(row Q(Succ n)(Succ Zero)raised(var name)ar h H)):derives G(Eq a b).
Proof.
 eapply(ArithmeticRankedSubstitutionVariable.indices G _ _ (Succ Zero)raised name ar _ (original_model _ _ mq)(and_left _ _ _ cod)).
 - intros J f high i code m num guard idx e;pose(P:=rename_parameters f Q);pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
   pose proof(m _ old)as ot;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in ot.
   pose proof(m _ observed)as seen;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in seen.
   pose proof(m _ (and_right _ _ _ cod))as rd;rewrite ArithmeticTypedSourcePackets.read_rename in rd.
   assert(r0:derives J(read P(Succ(rn f n))(var code)(rn f h)(rn f H)))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
   pose(fixed0:=ArithmeticRigidReadback.leaf J true _ _ _ _ _ _ _ _ _ (normal_model _ _ cfg)r0).
   pose(rev:=symmetry _ _ _ fixed0).
   assert(vt:derives J(ty P(Succ(rn f n))(xt(rn f D)(rn f L))(var code)(srt(rn f b))))by(eapply ArithmeticFactTransport.transport;[|exact seen];eqs).
   pose(l0:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ cfg num ot)).
   pose(r1:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ cfg idx vt)).
   destruct high.
   + exact(outer J P(rn f D)(rn f T)(rn f U)(rn f L)i(rn f a)(rn f b)cfg guard l0 r1).
   + pose(ii:=ArithmeticMaximumFunctionality.antisymmetric J i Zero(ArithmeticDiscreteOrder.reflects _ _ _ guard)(zero _ _)).
     eapply(innermost J P(rn f n)(rn f D)(rn f T)(rn f U)(rn f L)(rn f u)(rn f dr)(rn f dh)(rn f a)(rn f b)cfg ltac:(lift m domain ArithmeticCapturedBinderRows.row_ren));
      eapply ArithmeticFactTransport.transport;[|exact l0| |exact r1];eqs.
 - intros J f m num e;pose(P:=rename_parameters f Q);pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
   pose proof(m _ old)as ot;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in ot.
   pose(l0:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ cfg num ot)).
   pose(eq0:=at_zero _ _ _ _ _ cfg(previous _ _ _ _ _ _ cfg l0)).
   pose proof(m _ product)as prod;cbn[rename_formula]in prod;rewrite ArithmeticBinaryConstructors.binary_rename in prod.
   apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct J TSort TPi _ _ ltac:(discriminate));exact(transitivity _ _ _ _(symmetry _ _ _ eq0)prod).
Qed.
End ArithmeticFusedLiftedVariableSort.
Print Assumptions ArithmeticFusedLiftedVariableSort.compare.
