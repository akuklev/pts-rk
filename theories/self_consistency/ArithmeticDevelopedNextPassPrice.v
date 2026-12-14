(** A retained operator can owe a price even when it has no original indexed
    issuer. Its next observed pass can pay instead. Binder offsets may occur
    before that pass. After the pass the original query suffices again. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniformSweepActions
 ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopySpineImage
 ArithmeticRankedCompactRows ArithmeticUniformSweepSite ArithmeticRankedRedexProgram ArithmeticUniformRankedNodes ArithmeticUniformSweepProvenance
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedFilteredDeadline ArithmeticUniformSweepBetaSource ArithmeticDevelopedRegisteredPrices
 ArithmeticDevelopedQueryPath ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedObservedNode ArithmeticLiftedPassInvariant ArithmeticCheckerFacts
 ArithmeticFusedPathClosure ArithmeticDevelopedPathInvariant ArithmeticSourceModelWitnesses ArithmeticDevelopedQueryInclusion ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedPhysicalPrice.
Module ArithmeticDevelopedNextPassPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation motive:=ArithmeticRankedOccurrenceInduction.motive.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation table:=ArithmeticFusedOccurrenceCopySpineImage.book.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation offset:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation pass:=ArithmeticDevelopedQueryPath.pass. Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Definition point Q p x i j (s:nat->term):=Imp(offset p x(vertex(s 0)(s 1)(s 2)))
 (Imp(pass p s)(key(fixed Q)true p(s 0)(s 4)(s 5)i j)).
Definition next Q p x i j:=alls 7(rank p)(point Q(ren(fun k=>7+k)p)(up 7 x)(up 7 i)(up 7 j)Var).
Local Lemma point_ext Q p q x i j s v (ep:forall k,p k=q k)(es:forall k,k<7->s k=v k):point Q p x i j s=point Q q x i j v.
Proof. unfold point,pass,key;repeat rewrite es by lia;rewrite(ArithmeticDevelopedOffsetPrefix.path_ext p q _ _ ep),
 (ArithmeticLiftedPassInvariant.graph_ext p q _ _ _ _ _ ep),(ArithmeticDevelopedObservedNode.now_ext p q _ _ _ ep),
 (ArithmeticRankedOccurrenceInduction.test_ext (fixed Q)p q _ _ _ _ _ _ ep);reflexivity. Qed.
Local Lemma point_ren Q p x i j s f:rename_formula f(point Q p x i j s)=point Q(ren f p)(rn f x)(rn f i)(rn f j)(ren f s).
Proof. unfold point,key;cbn[rename_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren,
 ArithmeticDevelopedQueryPath.pass_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Local Lemma point_sub Q p x i j s f:subst_formula f(point Q p x i j s)=point Q(sub f p)(st f x)(st f i)(st f j)(sub f s).
Proof. unfold point,key,pass;cbn[subst_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_sub,ArithmeticFusedOccurrenceCopyTree.key_sub,
 ArithmeticLiftedPassInvariant.graph_sub,ArithmeticDevelopedObservedNode.now_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Local Lemma next_ext Q p q x i j (ep:forall k,p k=q k):next Q p x i j=next Q q x i j.
Proof. unfold next;assert(h:rank p=rank q)by(unfold rank;repeat rewrite ep;reflexivity);rewrite h;f_equal;apply point_ext;[intro k;unfold ren;rewrite ep;reflexivity|reflexivity]. Qed.
Lemma next_ren Q p x i j f:rename_formula f(next Q p x i j)=next Q(ren f p)(rn f x)(rn f i)(rn f j).
Proof. unfold next;rewrite all_block_rename,point_ren,ArithmeticUniformStampObservers.rank_ren,!up_rename;f_equal;apply point_ext;[intro k;apply up_rename|intros k b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Lemma next_sub Q p x i j f:subst_formula f(next Q p x i j)=next Q(sub f p)(st f x)(st f i)(st f j).
Proof. unfold next;rewrite block_subst,point_sub,ArithmeticUniformSweepActions.rank_sub,!lifted_up;f_equal;apply point_ext;[intro k;apply lifted_up|intros k b;apply lifts_before;exact b]. Qed.
Local Lemma next_bounded Q p x i j:bounded(next Q p x i j).
Proof. apply alls_bounded;unfold point,pass,key;repeat first[apply ArithmeticDevelopedOffsetPrefix.path_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticDevelopedObservedNode.now_bounded|apply bounded_and|apply bounded_imp]. Qed.
Lemma at_pass G Q p x i j s (old:derives G(next Q p x i j))(rs:room G p s)
 (prefix:derives G(offset p x(vertex(s 0)(s 1)(s 2))))(edge:derives G(pass p s)):
 derives G(key(fixed Q)true p(s 0)(s 4)(s 5)i j).
Proof. pose proof(assigned 7 G _ _ s rs old)as h;rewrite point_sub,!assign_up,(point_ext _ _ p _ _ _ _ s)in h;
 [exact(imp_elim _ _ _ (imp_elim _ _ _ h prefix)edge)|intro k;apply assign_up|intros k b;apply assign_before;exact b]. Qed.
Definition introduce G Q p x i j (pay:forall J f s,mv G J f->room J(ren f p)s->
 derives J(offset(ren f p)(rn f x)(vertex(s 0)(s 1)(s 2)))->derives J(pass(ren f p)s)->
 derives J(key(fixed Q)true(ren f p)(s 0)(s 4)(s 5)(rn f i)(rn f j))):derives G(next Q p x i j).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;
 eapply(pay _ (fun k=>7+k)Var);[intros F h;do 2 apply under;apply push;exact h|
 intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;do 2 apply under;apply ArithmeticClauseAssignments.variable_bound;exact b|apply under,here|apply here]. Defined.
Local Lemma after_offset G Q p x y i j (start:derives G(next Q p x i j))(path:derives G(offset p x y)):
 derives G(next Q p y i j).
Proof. apply introduce;intros J f s m rs prefix pass0;eapply(at_pass J Q(ren f p)(rn f x)(rn f i)(rn f j)s);
 [pose proof(m _ start)as h;rewrite next_ren in h;exact h|exact rs|eapply ArithmeticFusedPathClosure.compose;[pose proof(m _ path)as h;rewrite ArithmeticDevelopedOffsetPrefix.path_ren in h;exact h|exact prefix]|exact pass0]. Qed.
Definition credit Q:ArithmeticDevelopedPhysicalPrice.credit Q.
Proof.
 refine(ArithmeticDevelopedPhysicalPrice.Credit Q (next Q)(next_bounded Q)(next_ext Q)(next_ren Q)(next_sub Q) _ _).
 - intros G p i j s rs edge old;eapply after_offset;[exact old|exact(ArithmeticDevelopedOffsetPrefix.one _ _ _ rs edge)].
 - intros G p i j s rs edge old;apply or_left;eapply(at_pass _ Q _ _ i j s);[exact old|exact rs|
   apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;apply rs;lia|exact edge].
Defined.
Definition query Q:=ArithmeticDevelopedPhysicalPrice.query Q(credit Q).
Definition extended Q:=ArithmeticDevelopedPhysicalPrice.extended Q(credit Q).
Definition included Q:=ArithmeticDevelopedPhysicalPrice.included Q(credit Q).
Definition offer G Q:=ArithmeticDevelopedPhysicalPrice.offer Q(credit Q)G.
Definition split_span G Q:=ArithmeticDevelopedPhysicalPrice.split_span Q(credit Q)G.
Definition split_key G Q:=ArithmeticDevelopedPhysicalPrice.split_key Q(credit Q)G.
Definition answer G Q:=ArithmeticDevelopedPhysicalPrice.answer Q(credit Q)G.
Definition rules Q:=ArithmeticDevelopedPhysicalPrice.rules Q(credit Q).
End ArithmeticDevelopedNextPassPrice.
Print Assumptions ArithmeticDevelopedNextPassPrice.at_pass.
Print Assumptions ArithmeticDevelopedNextPassPrice.introduce.
Print Assumptions ArithmeticDevelopedNextPassPrice.included.
Print Assumptions ArithmeticDevelopedNextPassPrice.offer.
Print Assumptions ArithmeticDevelopedNextPassPrice.split_key.
Print Assumptions ArithmeticDevelopedNextPassPrice.answer.
Print Assumptions ArithmeticDevelopedNextPassPrice.rules.
