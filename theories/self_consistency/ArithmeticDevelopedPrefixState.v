(** Reuse the original syntax and counted-standard tables at each new
    binder depth. Scope and shape bound the open codomain and product
    independently of the number of insertions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax
 ArithmeticStandardRecoveryCapacity ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetSubstitutionSetup ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier
 ArithmeticWorkerBodyRankOneResult ArithmeticFusedPathAnnotation ArithmeticDevelopedInsertionShape ArithmeticDevelopedCallerInsertion ArithmeticSubstitutionModelRecovery
 ArithmeticFusedIndexedApplicationSubstitution ArithmeticFusedIndexedApplicationCost ArithmeticFusedIndexedApplicationSquare.
Module ArithmeticDevelopedPrefixState.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField.
Local Abbreviation pi:=(binary TPi). Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation shaped:=ArithmeticDevelopedInsertionShape.state. Local Abbreviation cap:=ArithmeticDevelopedInsertionShape.cap.
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards.
Local Abbreviation amount:=ArithmeticTypingOffsetParameters.amount. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation raw q:=(ArithmeticTypingOffsetParameters.src_original q). Local Abbreviation src q n t:=(fact(raw q)(Succ(low q))Scope[n;t]).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation size:=ArithmeticSubstitutionModelRecovery.size.
Local Abbreviation square:=ArithmeticFusedIndexedApplicationSquare.state. Local Abbreviation pool w:=(Add w(code w)).
Local Abbreviation cost q:=(ArithmeticStandardOffsetSetup.src_bound(sp q)).
Local Abbreviation models:=ArithmeticFusedPathAnnotation.models.
Definition state q w N H V T n arg cod s l b j:=And(src q n arg)(And(shaped q w N H V T(Succ n)cod)
 (And(shaped q w N H V T n(pi l b))(square q(pool w)j n arg cod(pi l b)j s))).
Definition bank q w j N H V T X D K:=And(cfg q)(And(models q w N H V T)(And(Le(cap w)(low q))
 (And(ArithmeticFusedIndexedApplicationSquare.room q(pool w)j)(And(model(size(pool w))X(Succ(size(pool w))))
 (And(ArithmeticHeadPathProgram.model(cost q)(ArithmeticStandardOffsetSetup.src_aux(sp q))(Succ(cost q))D)
 (ArithmeticStandardProgram.model(cost q)D(Succ(cost q))K)))))).
Definition inputs G q w N H V T n k arg cod s l b j v(m:derives G(cfg q))(cut:derives G(Le k n))
 (old:derives G(state q w N H V T n arg cod s l b j))(physical:derives G(off q k(amount q)arg v)):
 derives G(ArithmeticDevelopedCallerInsertion.inputs q n k arg cod s l b j v).
Proof.
 pose(cs:=and_left _ _ _ (and_right _ _ _ old));pose(ps:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old))).
 pose(sq:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old))).
 apply and_intro;[exact m|apply and_intro;[exact cut|]].
 do 4(apply and_intro;[eapply(ArithmeticTypingOffsetModels.old_scope_fact G q Scope _ m);first[field old|field cs|field ps|field sq]|]).
 apply and_intro;[field sq|apply and_intro;[field sq|exact physical]].
Qed.
Definition body_shape G q w N H V T n k cod h
 (m:derives G(cfg q))(aux:derives G(models q w N H V T))(cut:derives G(Le k n))(space:derives G(Le(cap w)(low q)))
 (depth:derives G(Le(Succ(Add n(amount q)))w))(old:derives G(shaped q w N H V T(Succ n)cod))
 (ch:derives G(off q(Succ k)(amount q)cod h)):derives G(shaped q w N H V T(Succ(Add n(amount q)))h).
Proof.
 pose(e:=ArithmeticSuccessorDeductions.left_successor G n(amount q)).
 assert(bn:derives G(Le(Add(Succ n)(amount q))w))by(eapply ArithmeticOrderDeductions.left_equality;[apply symmetry;exact e|exact depth]).
 pose(next:=ArithmeticDevelopedInsertionShape.step G q w N H V T(Succ n)(Succ k)(amount q)cod h m aux old
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ cut)(reflexive _ _)ch bn space).
 apply and_intro;[|exact(and_right _ _ _ next)].
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ next)];repeat first[split|apply eq_reflexivity|exact e|exact tt].
Qed.
Theorem at_offsets G q w N H V T X D K n k arg cod s l b j v h x y z
 (money:derives G(bank q w j N H V T X D K))(cut:derives G(Le k n))(depth:derives G(Le(Succ(Add n(amount q)))w))(bv:derives G(Le v w))
 (old:derives G(state q w N H V T n arg cod s l b j))
 (physical:derives G(off q k(amount q)arg v))(ch:derives G(off q(Succ k)(amount q)cod h))(cx:derives G(off q k(amount q)s x))
 (cy:derives G(off q k(amount q)(pi l b)(pi y z))):derives G(state q w N H V T(Add n(amount q))v h x y z j).
Proof.
 pose(m:=and_left _ _ _ money);pose(aux:=and_left _ _ _ (and_right _ _ _ money)).
 pose(c:=and_left _ _ _ (and_right _ _ _ old));pose(p:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old))).
 pose(sq:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old))).
 pose(n':=Add n(amount q)). pose(bn:=transitive G n' (Succ n') w (successor_right _ _ _ (reflexive G n')) depth).
 pose(c1:=body_shape G q w N H V T n k cod h m aux cut ltac:(field money) depth c ch).
 pose(p1:=ArithmeticDevelopedInsertionShape.step G q w N H V T n k(amount q)(pi l b)(pi y z)m aux p cut(reflexive _ _)cy bn ltac:(field money)).
 pose(ms:=ArithmeticTypingOffsetModels.substitution_conditions G q m);pose(ss:=ArithmeticTypingOffsetModels.old_scope_fact G q Scope).
 pose(ar:=ArithmeticOffsetSubstitutionCarrier.offset_scope G _ n k(amount q)arg v ms(ArithmeticTypingOffsetModels.amount_input_bound _ _ m)cut
 (ArithmeticTypingOffsetModels.scope_input_fact G q Scope _ m (ss _ m(and_left _ _ _ old)))physical).
 pose(left:=ArithmeticAdditionCancellation.extend_right G w(code w));pose(right:=ArithmeticDigitBounds.extend_left G w(code w)).
 pose(hp:=transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ c1))right).
 pose(vp:=transitive _ _ _ _ bv left);pose(np:=transitive _ _ _ _ bn left).
 assert(reserve:derives G(ArithmeticFusedIndexedApplicationSquare.room q(pool w)j))by(field money).
 pose(sub:=ArithmeticFusedIndexedApplicationSubstitution.step G q(pool w)X n k arg cod s v h x m ltac:(field money)ltac:(field reserve)ltac:(field reserve)cut
 ltac:(field sq)ltac:(field sq)(ss _ m(and_left _ _ _ old))(ss _ m(and_left _ _ _ c))physical ch cx np vp hp).
 pose(bx:=transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ sub))(ArithmeticFusedIndexedApplicationSquare.raw_price G(pool w)j)).
 pose(bj:=ArithmeticFusedIndexedApplicationSquare.cost_price G(pool w)j).
 assert(room:derives G(Le(ArithmeticStandardRecoveryCapacity.limit n' x j)(cost q))).
 { eapply transitive;[eapply ArithmeticStandardRecoveryCapacity.tower_bound;[eapply transitive;[exact np|apply ArithmeticFusedIndexedApplicationSquare.price]|exact bx|exact bj]|field reserve]. }
 apply and_intro;[|apply and_intro;[exact c1|apply and_intro;[exact p1|]]].
 - exact(ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (pool w)n' v (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)
 (ArithmeticTypingOffsetSetup.source_original _ _ m)ltac:(field money)ar np vp).
 - apply and_intro;[apply reflexive|apply and_intro;[exact bx|apply and_intro;[field sub|apply and_intro;[field sub|]]]].
   eapply(ArithmeticFusedIndexedApplicationCost.edge_at G q D K n k(amount q)s j(pi l b)x(pi y z)m);[field money|field money|exact cut|exact(ArithmeticTypingOffsetSetup.amount_capacity _ _ m)|
    exact(ArithmeticTypingOffsetModels.scope_input_fact G q Scope _ m(ss _ m(and_left _ _ _ p)))|field sq|exact cx|exact cy|exact room].
Qed.
End ArithmeticDevelopedPrefixState.
Print Assumptions ArithmeticDevelopedPrefixState.at_offsets.
