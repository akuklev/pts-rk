(** Split a registered path at its first decorated sweep. The prefix
    contains only actual offsets; the suffix uses the original relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseRenaming ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticRankedOccurrenceInduction ArithmeticCheckerFacts ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticDevelopedObservedNode
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedPathClosure ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedQueryPath ArithmeticDevelopedPathInvariant
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFirstPass.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation path:=ArithmeticDevelopedQueryPath.path. Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation pass:=ArithmeticDevelopedQueryPath.pass. Local Abbreviation room:=ArithmeticDevelopedQueryPath.room.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation boundkey:=ArithmeticDevelopedQueryPath.bounded_code.
Definition witness p x y (s:fs):=And(prefix p x(key(s 0)(s 1)(s 2)))
 (And(pass p s)(path p(key(s 0)(s 4)(s 5))y)).
Definition first p x y:=exists_block 7(rank p)(witness(ren(fun k=>7+k)p)(up 7 x)(up 7 y)Var).
Lemma wit_ext p q x y s z(E:forall i,p i=q i)(H:forall i,i<7->s i=z i):witness p x y s=witness q x y z.
Proof. unfold witness,pass;repeat rewrite H by lia;rewrite(ArithmeticDevelopedOffsetPrefix.path_ext p q _ _ E),(ArithmeticDevelopedQueryPath.path_ext p q _ _ E),
 (ArithmeticLiftedPassInvariant.graph_ext p q _ _ _ _ _ E),(ArithmeticDevelopedObservedNode.now_ext p q _ _ _ E);reflexivity. Qed.
Lemma wit_ren p x y s f:rename_formula f(witness p x y s)=witness(ren f p)(rn f x)(rn f y)(ren f s).
Proof. unfold witness;cbn[rename_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_ren,ArithmeticDevelopedQueryPath.pass_ren,ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma wit_sub p x y s f:subst_formula f(witness p x y s)=witness(sub f p)(st f x)(st f y)(sub f s).
Proof. unfold witness,pass;cbn[subst_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_sub,ArithmeticLiftedPassInvariant.graph_sub,ArithmeticDevelopedObservedNode.now_sub,ArithmeticDevelopedQueryPath.path_sub,!ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
Lemma first_ext p q x y(E:forall i,p i=q i):first p x y=first q x y.
Proof. unfold first;assert(r:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite r;f_equal;apply wit_ext;[intro i;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma first_ren p x y f:rename_formula f(first p x y)=first(ren f p)(rn f x)(rn f y).
Proof. unfold first;rewrite block_rename,wit_ren,ArithmeticUniformStampObservers.rank_ren,!up_rename;f_equal;apply wit_ext;[intro i;apply up_rename|intros i b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Lemma first_sub p x y f:subst_formula f(first p x y)=first(sub f p)(st f x)(st f y).
Proof. unfold first;rewrite block_subst,wit_sub,ArithmeticUniformSweepActions.rank_sub,!lifted_up;f_equal;apply wit_ext;[intro i;apply lifted_up|intros i b;apply lifts_before;exact b]. Qed.
Lemma small p x y:bounded(first p x y).
Proof. apply exists_bounded;unfold witness,pass;repeat first[apply ArithmeticDevelopedOffsetPrefix.path_bounded|apply ArithmeticDevelopedQueryPath.path_bounded|apply ArithmeticDevelopedObservedNode.now_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and]. Qed.
Lemma pack G p x y s(B:room G p s)(w:derives G(witness p x y s)):derives G(first p x y).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 7(rank p)_ s B);rewrite wit_sub,!assign_up.
 erewrite wit_ext;[exact w|intro i;apply assign_up|intros i b;apply assign_before;exact b]. Qed.
Lemma extend G p x y z (past:derives G(first p x y))(tail:derives G(path p y z)):derives G(first p x z).
Proof. eapply(eliminate 7(rank p));[|exact past];unfold raise;rewrite first_ren;pose(f:=fun i=>7+i).
 match goal with |-derives (?H::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 7 G(rank p)H);pose(a:=here J H)end.
 eapply(pack _ (ren f p)(rn f x)(rn f z)Var);[intros i b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under,ArithmeticClauseAssignments.variable_bound;exact b|].
 apply and_intro;[exact(and_left _ _ _ a)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ a))|]].
 eapply ArithmeticFusedPathClosure.compose;[exact(and_right _ _ _ (and_right _ _ _ a))|pose proof(m _ tail)as t;rewrite ArithmeticDevelopedQueryPath.path_ren in t;exact t].
Qed.
Definition covered p x n t l:=Or(prefix p x(key n t l))(first p x(key n t l)).
Definition test(p:fs)(_ n t l x _:term):=covered p x n t l.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive test
 (fun p d n t l x j=>ltac:(apply bounded_or;[apply ArithmeticDevelopedOffsetPrefix.path_bounded|apply small]))
 (fun p q d n t l x j E=>ltac:(unfold test,covered;rewrite(ArithmeticDevelopedOffsetPrefix.path_ext p q _ _ E),(first_ext p q _ _ E);reflexivity))
 (fun p d n t l x j f=>ltac:(unfold test,covered;cbn[rename_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_ren,first_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun p d n t l x j f=>ltac:(unfold test,covered;cbn[subst_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_sub,first_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Lemma advances G p x j:ArithmeticDevelopedPathInvariant.advances G motive p x j.
Proof.
 intros J f s bit m fit motion prev.
 pose(P:=ren f p). pose(edge:=ArithmeticDevelopedQueryPath.one J P s bit fit motion).
 destruct bit;cbn[ArithmeticDevelopedPathInvariant.motion]in motion.
 - eapply or_elim;[exact prev|apply or_left;eapply ArithmeticFusedPathClosure.compose;[apply here|apply under;exact(ArithmeticDevelopedOffsetPrefix.one J P s fit motion)]|].
   apply or_right;eapply extend;[apply here|apply under;exact edge].
 - eapply or_elim;[exact prev|apply or_right|apply or_right;eapply extend;[apply here|apply under;exact edge]].
   eapply(pack _ P(rn f x)(key(s 0)(s 4)(s 5))s);[intros k b;apply under;exact(fit k b)|].
   apply and_intro;[apply here|apply and_intro;[apply under;exact motion|]].
   apply ArithmeticFusedPathClosure.identity,boundkey;apply under;apply fit;lia.
Qed.
Theorem split_path G p n t l m u a (src:bounds G p n t l)(dst:bounds G p m u a)
 (history:derives G(path p(key n t l)(key m u a))):derives G(covered p(key n t l)m u a).
Proof. eapply(ArithmeticDevelopedPathInvariant.along G motive p(key n t l)Zero n t l m u a src dst history).
 - apply or_left,ArithmeticFusedPathClosure.identity,boundkey;destruct src as [[N T] L];assumption.
 - intros J f ext0;apply advances.
Qed.
End ArithmeticDevelopedFirstPass.
Print Assumptions ArithmeticDevelopedFirstPass.split_path.
