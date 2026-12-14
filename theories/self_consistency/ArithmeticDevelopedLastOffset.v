(** Locate the last strictly depth-increasing offset in a registered prefix.
    Equal-depth steps preserve the entire triple and can be removed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseRenaming ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticRankedOccurrenceInduction ArithmeticCheckerFacts ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticDevelopedObservedNode
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedPathClosure ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedQueryPath ArithmeticDevelopedPathInvariant
 ArithmeticCallCongruence ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDevelopedUnchangedDepth ArithmeticDevelopedOffsetInduction ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedLastOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation path:=ArithmeticDevelopedQueryPath.path. Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation pass:=ArithmeticDevelopedQueryPath.pass. Local Abbreviation room:=ArithmeticDevelopedQueryPath.room.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation boundkey:=ArithmeticDevelopedQueryPath.bounded_code.
Local Abbreviation changed:=ArithmeticDevelopedQueryPath.shift.
Definition witness p x y (s:fs):=And(prefix p x(key(s 0)(s 1)(s 2)))
 (And(changed p s)(And(Le(Succ(s 0))(s 3))(Eq(key(s 3)(s 4)(s 2))y))).
Definition last p x y:=exists_block 7(rank p)(witness(ren(fun k=>7+k)p)(up 7 x)(up 7 y)Var).
Lemma wit_ext p q x y s z(E:forall i,p i=q i)(H:forall i,i<7->s i=z i):witness p x y s=witness q x y z.
Proof. unfold witness,changed;repeat rewrite H by lia;rewrite(ArithmeticDevelopedOffsetPrefix.path_ext p q _ _ E),(ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ext p q _ _ _ _ E),(ArithmeticDevelopedObservedNode.now_ext p q _ _ _ E);reflexivity. Qed.
Lemma wit_ren p x y s f:rename_formula f(witness p x y s)=witness(ren f p)(rn f x)(rn f y)(ren f s).
Proof. unfold witness;cbn[rename_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_ren,ArithmeticDevelopedQueryPath.shift_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma wit_sub p x y s f:subst_formula f(witness p x y s)=witness(sub f p)(st f x)(st f y)(sub f s).
Proof. unfold witness,changed;cbn[subst_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_sub,ArithmeticFusedOccurrenceCopyOffsetEdge.edge_sub,ArithmeticDevelopedObservedNode.now_sub,!ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
Lemma last_ext p q x y(E:forall i,p i=q i):last p x y=last q x y.
Proof. unfold last;assert(r:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite r;f_equal;apply wit_ext;[intro i;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma last_ren p x y f:rename_formula f(last p x y)=last(ren f p)(rn f x)(rn f y).
Proof. unfold last;rewrite block_rename,wit_ren,ArithmeticUniformStampObservers.rank_ren,!up_rename;f_equal;apply wit_ext;[intro i;apply up_rename|intros i b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Lemma last_sub p x y f:subst_formula f(last p x y)=last(sub f p)(st f x)(st f y).
Proof. unfold last;rewrite block_subst,wit_sub,ArithmeticUniformSweepActions.rank_sub,!lifted_up;f_equal;apply wit_ext;[intro i;apply lifted_up|intros i b;apply lifts_before;exact b]. Qed.
Lemma small p x y:bounded(last p x y).
Proof. apply exists_bounded;unfold witness,changed;repeat first[apply ArithmeticDevelopedOffsetPrefix.path_bounded|apply ArithmeticDevelopedQueryPath.path_bounded|apply ArithmeticDevelopedObservedNode.now_bounded|apply ArithmeticFusedOccurrenceCopyOffsetEdge.bounded_edge|apply bounded_le|apply bounded_eq|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and]. Qed.
Lemma pack G p x y s(B:room G p s)(w:derives G(witness p x y s)):derives G(last p x y).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 7(rank p)_ s B);rewrite wit_sub,!assign_up.
 erewrite wit_ext;[exact w|intro i;apply assign_up|intros i b;apply assign_before;exact b]. Qed.
Definition ending p x y:=Or(Eq x y)(last p x y).
Lemma ending_sub p x y f:subst_formula f(ending p x y)=ending(sub f p)(st f x)(st f y).
Proof. unfold ending;cbn[subst_formula];rewrite last_sub;reflexivity. Qed.
Lemma ending_ext p q x y(E:forall i,p i=q i):ending p x y=ending q x y.
Proof. unfold ending;rewrite(last_ext p q _ _ E);reflexivity. Qed.
Lemma cast G p x y z (eq:derives G(Eq y z))(e:derives G(ending p x y)):derives G(ending p x z).
Proof.
 pose(f:=eq_subst G y z(ending(ren S p)(shift_term x)(Var 0))eq).
 unfold inst in f;rewrite !ending_sub,!instantiate_shift_term in f.
 match type of f with derives _ (ending ?p0 _ _) -> derives _ (ending ?p1 _ _) =>
 rewrite (ending_ext p0 p _ _ (fun h=>instantiate_shift_term _ _)),(ending_ext p1 p _ _ (fun h=>instantiate_shift_term _ _))in f end.
 exact(f e).
Qed.
Definition test(p:fs)(_ n t l x _:term):=And(prefix p x(key n t l))(ending p x(key n t l)).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive test
 (fun p d n t l x j=>ltac:(apply bounded_and;[apply ArithmeticDevelopedOffsetPrefix.path_bounded|apply bounded_or;[apply bounded_eq|apply small]]))
 (fun p q d n t l x j E=>ltac:(unfold test;rewrite(ArithmeticDevelopedOffsetPrefix.path_ext p q _ _ E),(ending_ext p q _ _ E);reflexivity))
 (fun p d n t l x j f=>ltac:(unfold test,ending;cbn[rename_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_ren,last_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun p d n t l x j f=>ltac:(unfold test;cbn[subst_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_sub,ending_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Lemma advances G p x j:ArithmeticDevelopedOffsetInduction.advances G motive p x j.
Proof.
 intros J f s m fit step prev;pose(P:=ren f p);pose(edge:=ArithmeticDevelopedOffsetPrefix.one J P s fit step).
 apply and_intro;[eapply ArithmeticFusedPathClosure.compose;[exact(and_left _ _ _ prev)|exact edge]|].
 assert(start:bounds J P(s 0)(s 1)(s 2))by(repeat split;apply fit;lia).
 assert(stop:bounds J P(s 3)(s 4)(s 2))by(repeat split;apply fit;lia).
 pose(rule:=ArithmeticDevelopedUnchangedDepth.along J P(s 0)(s 1)(s 2)(s 3)(s 4)(s 2)start stop edge).
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete _ _ _ (and_left _ _ _ rule))| |].
 - pose(still:=imp_elim _ _ _ (under _ _ _ (and_right _ _ _ rule))(symmetry _ _ _ (here _ _))).
   eapply cast;[apply ArithmeticCallCongruence.pair_equal;[exact(here _ _)|apply ArithmeticCallCongruence.pair_equal;[apply symmetry;exact(and_left _ _ _ still)|apply eq_reflexivity]]|apply under;exact(and_right _ _ _ prev)].
 - apply or_right;eapply(pack _ P(rn f x)(key(s 3)(s 4)(s 2))s);[intros k b;apply under;exact(fit k b)|apply and_intro;[apply under;exact(and_left _ _ _ prev)|apply and_intro;[apply under;exact step|apply and_intro;[apply here|apply eq_reflexivity]]]].
Qed.
Theorem split_path G p n t l m u a (src:bounds G p n t l)(dst:bounds G p m u a)(history:derives G(prefix p(key n t l)(key m u a))):
 derives G(ending p(key n t l)(key m u a)).
Proof.
 eapply and_right;eapply(ArithmeticDevelopedOffsetInduction.along G motive p(key n t l)Zero n t l m u a src dst history).
 - apply and_intro;[apply ArithmeticFusedPathClosure.identity,boundkey;destruct src as [[N T] L];assumption|apply or_left,eq_reflexivity].
 - intros J f ext;apply advances.
Qed.
End ArithmeticDevelopedLastOffset.
Print Assumptions ArithmeticDevelopedLastOffset.split_path.
