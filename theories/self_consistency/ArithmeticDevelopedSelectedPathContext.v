(** The source path counts exactly the context-extending edges. At count
    zero it still carries its original context, even after a descent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallArguments ArithmeticCallBounds ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments
 ArithmeticFiniteRelationInduction ArithmeticFiniteRelationConsequences ArithmeticHornPredicateSyntax
 ArithmeticInductionSyntax ArithmeticPositiveInterpretation ArithmeticRelativeHornSyntax ArithmeticHornProofs
 ArithmeticPositiveSyntax ArithmeticFusedSelectedPath ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedRootOperand ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticFusedOccurrenceCopyTree ArithmeticOffsetSubstitutionSetup ArithmeticAdditionCancellation ArithmeticFactTransport
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedSourcePolicy.
Module ArithmeticDevelopedSelectedPathContext.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term.
Local Abbreviation key:=ArithmeticFusedSelectedPath.key.
Local Abbreviation model:=ArithmeticFusedSelectedPath.model. Local Abbreviation reached:=ArithmeticFusedSelectedPath.reached.
Local Abbreviation rule:=ArithmeticFusedSelectedPath.rule. Local Abbreviation result:=ArithmeticFusedSelectedPath.result.
Local Abbreviation prev:=ArithmeticFusedSelectedPath.previous. Local Abbreviation arity:=ArithmeticFusedSelectedPath.arity.
Local Abbreviation program:=ArithmeticFusedSelectedPath.program. Local Abbreviation interpret:=ArithmeticPositiveInterpretation.interpret.
Local Abbreviation op:=ArithmeticRelativeHornSyntax.operator. Local Abbreviation clause:=ArithmeticRelativeHornSyntax.rule_operator.

Local Definition witness t (s:fs):=And(Eq t(key(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6)))
 (Imp(Eq(s 4)Zero)(Eq(s 3)(s 0))).
Local Definition holds t:=exists_block 7 t(witness(up 7 t)Var).
Local Definition predicate:=holds(Var 0).
Local Lemma small t:bounded(holds t).
Proof. apply exists_bounded;unfold witness;repeat constructor. Qed.
Local Lemma witness_ext t s z(E:forall i,i<7->s i=z i):witness t s=witness t z.
Proof. unfold witness;repeat rewrite E by lia;reflexivity. Qed.
Local Lemma witness_ren t s f:rename_formula f(witness t s)=witness(rn f t)(fun i=>rn f(s i)).
Proof. unfold witness,key;cbn[rename_formula];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Local Lemma witness_sub t s f:subst_formula f(witness t s)=witness(subst_term f t)(fun i=>subst_term f(s i)).
Proof. unfold witness,key;cbn[subst_formula];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Local Lemma holds_ren t f:rename_formula f(holds t)=holds(rn f t).
Proof. unfold holds;rewrite ArithmeticBoundedClauseSyntax.block_rename,witness_ren,ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;apply witness_ext;intros i hi;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact hi. Qed.
Local Lemma holds_sub t f:subst_formula f(holds t)=holds(subst_term f t).
Proof. unfold holds;rewrite ArithmeticGroundHornSyntax.block_subst,witness_sub,ArithmeticGroundHornSyntax.lifted_up.
 f_equal;apply witness_ext;intros i hi;apply ArithmeticGroundHornSyntax.lifts_before;exact hi. Qed.
Local Lemma instance t:inst t predicate=holds t.
Proof. unfold inst,predicate;rewrite holds_sub;reflexivity. Qed.
Local Lemma parameters k:ArithmeticClauseInvariant.parameters k predicate=predicate.
Proof. unfold ArithmeticClauseInvariant.parameters,predicate;rewrite holds_ren;reflexivity. Qed.
Local Lemma insert:ArithmeticInductionSyntax.insert predicate=predicate.
Proof. unfold ArithmeticInductionSyntax.insert,predicate;rewrite holds_ren;reflexivity. Qed.

Local Lemma put G D t l E b x a (law:derives G(Imp(Eq b Zero)(Eq E D))):
 derives G(holds(key D t l E b x a)).
Proof.
 pose(xs:=[D;t;l;E;b;x;a]). pose(s:=fun i=>nth i xs Zero).
 eapply(ArithmeticWitnessAssignments.witnesses G 7 (key D t l E b x a)_ s);
 [intros i hi;exact(ArithmeticCallBounds.call_field G Context xs i)|].
 rewrite witness_sub,ArithmeticLocalAssignments.assign_up.
 erewrite(witness_ext _ _ s);[apply and_intro;[apply eq_reflexivity|exact law]|intros i hi;apply ArithmeticLocalAssignments.assign_before;exact hi].
Qed.
Local Lemma get G D t l E b x a (h:derives G(holds(key D t l E b x a))):derives G(Imp(Eq b Zero)(Eq E D)).
Proof.
 eapply(eliminate 7);[|exact h].
 unfold ArithmeticQuantifierBlocks.raise;cbn[rename_formula rename_term].
 match goal with |-derives (cons ?A ?J) _=>pose(data:=here J A)end.
 pose proof(and_left _ _ _ data)as eq;unfold up,key in eq;rewrite ArithmeticCallSyntax.invoke_rename in eq.
 pose(f:=fun i=>7+i). pose(xs:=[rn f D;rn f t;rn f l;rn f E;rn f b;rn f x;rn f a]).
 pose(ys:=[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6]).
 pose(arg:=fun i=>ArithmeticCallArguments.argument _ Context Context xs ys i eq).
 apply imp_intro.
 match goal with |-derives (?F::?J) _=>pose(z:=transitivity _ _ _ _ (symmetry _ _ _ (under J F _ (arg 4)))(here J F));pose(back:=imp_elim _ _ _ (under J F _ (and_right _ _ _ data))z)end.
 exact(transitivity _ _ _ _ (under _ _ _ (arg 3))(transitivity _ _ _ _ back(symmetry _ _ _ (under _ _ _ (arg 0))))).
Qed.
Local Lemma rule_step G e (H:derives G(ArithmeticClauseInvariant.values predicate(prev e Var))):derives G(holds(result e Var)).
Proof.
 destruct e as [|side|lam side].
 - apply put,imp_intro,eq_reflexivity.
 - destruct side;apply put;eapply get;rewrite <-instance;exact(and_left _ _ _ H).
 - destruct side;apply put.
   + apply imp_intro,false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply here].
   + eapply get;rewrite <-instance;exact(and_left _ _ _ H).
Qed.
Local Lemma from_references G e
 (H:derives G(ArithmeticClauseInvariant.values (ArithmeticClauseInvariant.parameters (arity e) predicate)
   (ArithmeticRelativeHornSyntax.recursive(rule e)))):derives G(holds(result e Var)).
Proof. apply rule_step;rewrite parameters in H;destruct e;exact H. Qed.
Local Lemma one G V R m n e (H:derives G(interpret(clause V R m(rule e))predicate n)):derives G predicate.
Proof.
 unfold clause in H;rewrite ArithmeticHornPredicateSyntax.witness_interpret in H.
 eapply(eliminate (arity e) V);[|exact H].
 match goal with |-derives ?J _ => change(derives J (rename_formula(fun i=>arity e+i)(holds(Var 0)))) end;rewrite holds_ren;cbn[rename_term];rewrite Nat.add_0_r.
 match goal with |-derives (cons ?A ?J) _=>pose(data:=here J A)end.
 pose(recs:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose proof(ArithmeticHornPredicateSyntax.reference_properties _ _ _ _ recs)as vals.
 rewrite <-instance;eapply(eq_subst _ (result e Var) _ predicate);[exact(and_left _ _ _ data)|rewrite instance;exact(from_references _ e vals)].
Qed.
Local Lemma all_edges edges G V R m n (H:derives G(interpret(op(map rule edges)V R m)predicate n)):derives G predicate.
Proof.
 revert G H;induction edges as [|e rest IH];intros G H;[apply false_elim;exact H|].
 eapply or_elim;[exact H|eapply(one _ V R m n e);apply here|apply IH,here].
Qed.
Theorem at_zero G V Z D t l E b x a (table:derives G(model V Z))
 (path:derives G(reached Z V D t l E b x a))(zero:derives G(Eq b Zero)):derives G(Eq E D).
Proof.
 eapply imp_elim;[apply(get G D t l E b x a)|exact zero].
 rewrite <-instance;eapply ArithmeticFiniteRelationConsequences.use_invariant;[|exact(and_left _ _ _ path)|exact(and_right _ _ _ path)].
 eapply ArithmeticFiniteRelationInduction.induction;[apply small|exact table|].
 apply all_intro,imp_intro,imp_intro,imp_intro.
 eapply(all_edges ArithmeticFusedSelectedPath.edges _ (shift_term V)(shift_term Zero)(shift_term Zero)(shift_term(Succ V))).
 rewrite <-insert at 1;apply here.
Qed.

Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation book X w:= (model(ArithmeticFusedSelectedPath.capacity(ArithmeticFusedSelectedQuerySource.width X w))(w 14)).
Local Abbreviation input:=ArithmeticDevelopedRootOperand.input.
Theorem at_registered_child G X Z P w p s x A l ux br g h m v a
 (off:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))(root:derives G(Eq m(w 3)))(table:derives G(book X w))
 (child:derives G(reg X Z P w s x l ux br A g h))
 (src:ArithmeticDevelopedOffsetInduction.bounds G p(s 4)ux br)(dst:ArithmeticDevelopedOffsetInduction.bounds G p m v a)
 (track:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key(s 4)ux br)(ArithmeticFusedOccurrenceCopyTree.key m v a))):
 derives G(And(Eq(s 1)(w 1))(And(Eq(s 2)Zero)(And(Eq(s 0)(w 0))(And(Eq(s 3)(w 4))(input X w(w 1)x A l v a))))).
Proof.
 pose(same:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p s x A l ux br g h m v a off root child src dst track).
 pose(level:=and_left _ _ _ same).
 pose(occ:=and_left _ _ _ child). pose(anchor:=and_left _ _ _ (and_right _ _ _ occ)).
 pose(depth:=and_left _ _ _ (and_right _ _ _ anchor)).
 assert(z:derives G(Eq(s 2)Zero)).
 { eapply(ArithmeticAdditionCancellation.cancel_left G(s 2)Zero(w 0)).
   eapply transitivity;[apply symmetry;exact depth|eapply transitivity;[exact level|apply symmetry,arithmetic,addition_zero]]. }
 pose(scene:=at_zero _ _ _ _ _ _ _ _ _ _ table(and_left _ _ _ occ)z).
 apply and_intro;[exact scene|apply and_intro;[exact z|apply and_intro;[exact level|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ same))|]]]].
 pose(pair0:=and_right _ _ _ (and_right _ _ _ same)).
 apply and_intro;[apply and_intro|exact(and_right _ _ _ pair0)].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ pair0))];repeat first[split|apply eq_reflexivity|exact tt|exact scene].
 - exact(and_right _ _ _ (and_left _ _ _ pair0)).
Qed.
Theorem at_grant G X Z P w Q U D V T oh th s p x A l ux br g h m v a
 (authorized:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (child:derives G(reg X Z P w s x l ux br A g h))
 (track:ArithmeticDevelopedRegisteredChildren.track G p(s 4)ux br m v a)(root:derives G(Eq m(w 3))):
 derives G(And(Eq(s 1)(w 1))(input X w(w 1)x A l v a)).
Proof.
 destruct track as [[src dst]steps].
 pose(funded:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ authorized))).
 pose(table:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ authorized))))).
 pose(row:=at_registered_child G X Z P w p s x A l ux br g h m v a
    (and_left _ _ _ funded)root table child src dst steps).
 apply and_intro;[exact(and_left _ _ _ row)|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ row))))].
Qed.
End ArithmeticDevelopedSelectedPathContext.
Print Assumptions ArithmeticDevelopedSelectedPathContext.at_zero.
Print Assumptions ArithmeticDevelopedSelectedPathContext.at_registered_child.
Print Assumptions ArithmeticDevelopedSelectedPathContext.at_grant.
