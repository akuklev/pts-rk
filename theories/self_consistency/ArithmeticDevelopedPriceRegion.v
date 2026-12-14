(** A finite set of marked occurrences can carry a pair of prices through
    arbitrarily many observed passes. A pass either reaches a paid key, or
    stays in the set at a neutral output. Offsets keep the same prices. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyOffsetEdge
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopySpineImage ArithmeticDevelopedObservedNode
 ArithmeticDevelopedQueryPath ArithmeticDevelopedPathInvariant ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedPhysicalPrice ArithmeticDevelopedNextPassPrice
 ArithmeticDevelopedOffsetPrefix ArithmeticFusedPathClosure ArithmeticDevelopedQueryInclusion.
Module ArithmeticDevelopedPriceRegion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation cap:=ArithmeticFusedOccurrenceCopyTreeLive.cap. Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift. Local Abbreviation pass:=ArithmeticDevelopedQueryPath.pass.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Definition step Q p T i j (s:fs):=Imp(mem T(vertex(s 0)(s 1)(s 2)))
 (And(Imp(shift p s)(mem T(vertex(s 3)(s 4)(s 2))))
     (Imp(pass p s)(Or(key(fixed Q)true p(s 0)(s 4)(s 5)i j)
                      (And(Not(head(s 4)))(mem T(vertex(s 0)(s 4)(s 5))))))).
Definition laws Q p T i j:=alls 7(rank p)(step Q(ren(fun k=>7+k)p)(up 7 T)(up 7 i)(up 7 j)Var).
Definition member Q p T x i j:=And(laws Q p T i j)(mem T x).
Definition safe Q p x i j:=exists_block 1(cap p)(member Q(ren(fun k=>1+k)p)(Var 0)(up 1 x)(up 1 i)(up 1 j)).
Lemma step_ext Q p q T i j s v(ep:forall k,p k=q k)(es:forall k,k<7->s k=v k):step Q p T i j s=step Q q T i j v.
Proof. unfold step,shift,pass,key;repeat rewrite es by lia;rewrite(ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ext p q _ _ _ _ ep),
 (ArithmeticLiftedPassInvariant.graph_ext p q _ _ _ _ _ ep),!(ArithmeticDevelopedObservedNode.now_ext p q _ _ _ ep),
 (ArithmeticRankedOccurrenceInduction.test_ext (fixed Q)p q _ _ _ _ _ _ ep);reflexivity. Qed.
Lemma step_ren Q p T i j s f:rename_formula f(step Q p T i j s)=step Q(ren f p)(rn f T)(rn f i)(rn f j)(ren f s).
Proof. unfold step,key,Not;cbn[rename_formula];rewrite ArithmeticDevelopedQueryPath.shift_ren,ArithmeticDevelopedQueryPath.pass_ren,
 !ArithmeticFiniteSetActions.member_rename,!ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Lemma step_sub Q p T i j s f:subst_formula f(step Q p T i j s)=step Q(sub f p)(st f T)(st f i)(st f j)(sub f s).
Proof. unfold step,key,shift,pass,Not;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_sub,ArithmeticLiftedPassInvariant.graph_sub,!ArithmeticDevelopedObservedNode.now_sub,
 !ArithmeticFiniteSetActions.member_subst,!ArithmeticFusedOccurrenceCopyTree.key_sub,ArithmeticFusedOccurrenceCopyHead.shape_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma laws_ext Q p q T i j(ep:forall k,p k=q k):laws Q p T i j=laws Q q T i j.
Proof. unfold laws;assert(h:rank p=rank q)by(unfold rank;repeat rewrite ep;reflexivity);rewrite h;f_equal;apply step_ext;[intro k;unfold ren;rewrite ep;reflexivity|reflexivity]. Qed.
Lemma laws_ren Q p T i j f:rename_formula f(laws Q p T i j)=laws Q(ren f p)(rn f T)(rn f i)(rn f j).
Proof. unfold laws;rewrite all_block_rename,step_ren,ArithmeticUniformStampObservers.rank_ren,!up_rename;f_equal;apply step_ext;[intro k;apply up_rename|intros k b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Lemma laws_sub Q p T i j f:subst_formula f(laws Q p T i j)=laws Q(sub f p)(st f T)(st f i)(st f j).
Proof. unfold laws;rewrite block_subst,step_sub,ArithmeticUniformSweepActions.rank_sub,!lifted_up;f_equal;apply step_ext;[intro k;apply lifted_up|intros k b;apply lifts_before;exact b]. Qed.
Lemma member_ren Q p T x i j f:rename_formula f(member Q p T x i j)=member Q(ren f p)(rn f T)(rn f x)(rn f i)(rn f j).
Proof. unfold member;cbn[rename_formula];rewrite laws_ren,ArithmeticFiniteSetActions.member_rename;reflexivity. Qed.
Lemma member_sub Q p T x i j f:subst_formula f(member Q p T x i j)=member Q(sub f p)(st f T)(st f x)(st f i)(st f j).
Proof. unfold member;cbn[subst_formula];rewrite laws_sub,ArithmeticFiniteSetActions.member_subst;reflexivity. Qed.
Lemma safe_ext Q p q x i j(ep:forall k,p k=q k):safe Q p x i j=safe Q q x i j.
Proof. unfold safe,member,cap;rewrite(ArithmeticFusedOccurrenceCopyTreeLive.size_ext p q ep);f_equal;rewrite(laws_ext Q _ (ren(fun k=>1+k)q) _ _ _);[reflexivity|intro k;unfold ren;rewrite ep;reflexivity]. Qed.
Lemma safe_ren Q p x i j f:rename_formula f(safe Q p x i j)=safe Q(ren f p)(rn f x)(rn f i)(rn f j).
Proof. unfold safe;rewrite block_rename,member_ren,ArithmeticFusedOccurrenceCopyTreeLive.cap_ren,!up_rename;f_equal;unfold member;f_equal;apply laws_ext;intro k;apply up_rename. Qed.
Lemma safe_sub Q p x i j f:subst_formula f(safe Q p x i j)=safe Q(sub f p)(st f x)(st f i)(st f j).
Proof. unfold safe;rewrite ArithmeticGroundHornSyntax.block_subst,member_sub,ArithmeticFusedOccurrenceCopyTreeLive.cap_sub,!lifted_up;f_equal;unfold member;f_equal;apply laws_ext;intro k;apply lifted_up. Qed.
Lemma safe_bounded Q p x i j:bounded(safe Q p x i j).
Proof. apply exists_bounded,bounded_and;[apply alls_bounded;unfold step,shift,pass,key,Not|];
 repeat first[apply ArithmeticBoundedDigits.digit_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded|
 solve[apply exists_bounded,bounded_eq]|apply ArithmeticFusedOccurrenceCopyOffsetEdge.bounded_edge|apply ArithmeticDevelopedObservedNode.now_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|apply bounded_le|apply bounded_eq|apply bounded_bot|apply bounded_imp|apply bounded_and|apply bounded_or]. Qed.
Lemma pack G Q p T x i j(b:derives G(Le T(cap p)))(closed:derives G(laws Q p T i j))(inside:derives G(mem T x)):derives G(safe Q p x i j).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 1(cap p)_ (fun _=>T));[intros;exact b|].
 rewrite member_sub,!assign_up;unfold member;rewrite(laws_ext Q _ p _ _ _ (fun k=>assign_up 1(fun _=>T)(p k)));exact(and_intro _ _ _ closed inside). Qed.
Lemma open_region G Q p x i j result (h:derives G(safe Q p x i j))
 (use:forall J f T,move G J f->derives J(Le T(cap(ren f p)))->derives J(laws Q(ren f p)T(rn f i)(rn f j))->
 derives J(mem T(rn f x))->derives J(rename_formula f result)):derives G result.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1);[|exact h];unfold raise;eapply(use _ (fun k=>1+k)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|
 rewrite <-ArithmeticFusedOccurrenceCopyTreeLive.cap_ren;apply under,ArithmeticClauseAssignments.variable_bound;lia|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Lemma apply_laws G Q p T i j s(rs:room G p s)(h:derives G(laws Q p T i j)):derives G(step Q p T i j s).
Proof. pose proof(assigned 7 G(rank p)_ s rs h)as rule;rewrite step_sub,!assign_up,(step_ext Q _ p _ _ _ _ s)in rule;[exact rule|intro k;apply assign_up|intros k b;apply assign_before;exact b]. Qed.
Theorem after_offset G Q p i j s(rs:room G p s)(edge:derives G(shift p s))(prior:derives G(safe Q p(vertex(s 0)(s 1)(s 2))i j)):
 derives G(safe Q p(vertex(s 3)(s 4)(s 2))i j).
Proof. eapply(open_region _ _ _ _ _ _ _ prior);intros J f T m fit closed incoming.
 rewrite safe_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in incoming.
 pose(r:=apply_laws J Q(ren f p)T(rn f i)(rn f j)(ren f s)ltac:(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ (rs k b)))closed).
 pose proof(m _ edge)as e;rewrite ArithmeticDevelopedQueryPath.shift_ren in e.
 exact(pack _ _ _ _ _ _ _ fit closed (imp_elim _ _ _ (and_left _ _ _ (imp_elim _ _ _ r incoming))e)). Qed.
Theorem after_pass G Q p i j s(rs:room G p s)(edge:derives G(pass p s))(prior:derives G(safe Q p(vertex(s 0)(s 1)(s 2))i j)):
 derives G(Or(key(fixed Q)true p(s 0)(s 4)(s 5)i j)(And(Not(head(s 4)))(safe Q p(vertex(s 0)(s 4)(s 5))i j))).
Proof. eapply(open_region _ _ _ _ _ _ _ prior);intros J f T m fit closed incoming.
 unfold key,Not;cbn[rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticFusedOccurrenceCopyHead.shape_ren,safe_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in incoming.
 pose(r:=apply_laws J Q(ren f p)T(rn f i)(rn f j)(ren f s)ltac:(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ (rs k b)))closed).
 pose proof(m _ edge)as e;rewrite ArithmeticDevelopedQueryPath.pass_ren in e.
 eapply or_elim;[exact(imp_elim _ _ _ (and_right _ _ _ (imp_elim _ _ _ r incoming))e)|apply or_left,here|apply or_right,and_intro;[eapply and_left;apply here|]].
 eapply pack;[apply under;exact fit|apply under;exact closed|eapply and_right;apply here]. Qed.
Definition region_credit Q:=ArithmeticDevelopedPhysicalPrice.Credit Q (safe Q)
 (safe_bounded Q)(safe_ext Q)(safe_ren Q)(safe_sub Q)(fun G=>after_offset G Q)(fun G=>after_pass G Q).
Local Abbreviation debt:=ArithmeticDevelopedPhysicalPrice.debt.
Local Abbreviation table:=ArithmeticFusedOccurrenceCopySpineImage.book.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition vertices Q (C:ArithmeticDevelopedPhysicalPrice.credit Q):=ArithmeticRankedOccurrenceInduction.Motive
 (fun p _ n t l i j=>debt Q C p(vertex n t l)i j)
 (fun p d n t l i j=>ArithmeticDevelopedPhysicalPrice.debt_bounded Q C p _ i j)
 (fun p q d n t l i j e=>ArithmeticDevelopedPhysicalPrice.debt_ext Q C p q _ i j e)
 (fun p d n t l i j f=>ltac:(cbv beta;rewrite ArithmeticDevelopedPhysicalPrice.debt_ren,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(cbv beta;rewrite ArithmeticDevelopedPhysicalPrice.debt_sub,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity)).
Local Lemma table_laws G Q C p T i j (entries:derives G(table(vertices Q C)p i j T)):
 derives G(laws Q p T i j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose(f:=fun k=>7+k).
 match goal with |-derives (?inside::?prior) _=>pose(J:=inside::prior);
   assert(m:move G J f)by(intros A h;apply under;apply push;exact h);pose(incoming:=here prior inside)end.
 pose(P:=ren f p);pose(Z:=rn f T);pose(I:=rn f i);pose(K:=rn f j).
 pose proof(m _ entries)as book;rewrite ArithmeticFusedOccurrenceCopySpineImage.book_ren in book.
 assert(rs:room J P Var)by(intros k b;unfold P;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under,ArithmeticClauseAssignments.variable_bound;exact b).
 pose(start:=ArithmeticFusedOccurrenceCopySpineImage.read J(vertices Q C)P I K Z(Var 0)(Var 1)(Var 2)book(rs 0 ltac:(lia))(rs 1 ltac:(lia))(rs 2 ltac:(lia))incoming).
 apply and_intro;apply imp_intro.
 - eapply(ArithmeticFusedOccurrenceCopySpineImage.insert _ (vertices Q C)P I K Z(Var 3)(Var 4)(Var 2));[apply under;exact book|
   apply under;apply rs;lia|apply under;apply rs;lia|apply under;apply rs;lia|].
   eapply(ArithmeticDevelopedPhysicalPrice.offset_debt Q C _ P I K Var);[intros k b;apply under;exact(rs k b)|apply here|apply under;exact start].
 - match goal with |-derives (?edge::_) _=>pose(pr:=ArithmeticDevelopedPhysicalPrice.pass_debt Q C _ P I K Var
    ltac:(intros k b;apply under;exact(rs k b))(here J edge)(under _ _ _ start))end.
   eapply or_elim;[exact pr|apply or_left,here|apply or_right,and_intro;[eapply and_left;apply here|]].
   eapply(ArithmeticFusedOccurrenceCopySpineImage.insert _ (vertices Q C)P I K Z(Var 0)(Var 4)(Var 5));[do 2 apply under;exact book|
     do 2 apply under;apply rs;lia|do 2 apply under;apply rs;lia|do 2 apply under;apply rs;lia|eapply and_right;apply here].
Qed.
(** Bounded separation collects every occurrence certified by a particular
    credit. Its own local transition laws prove the finite set is sufficient. *)
Theorem from_credit G Q C p n t l i j (rs:ArithmeticDevelopedPathInvariant.bounds G p n t l)
 (paid:derives G(debt Q C p(vertex n t l)i j)):derives G(safe Q p(vertex n t l)i j).
Proof.
 destruct rs as [[bn bt] bl]. eapply(ArithmeticFusedOccurrenceCopySpineImage.fresh G(vertices Q C)p i j);intros J f Z m fit book.
 rewrite safe_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 eapply pack;[exact fit|exact(table_laws _ _ _ _ _ _ _ book)|].
 eapply(ArithmeticFusedOccurrenceCopySpineImage.insert _ (vertices Q C));[exact book|
   rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ bn)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ bt)|
   rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ bl)|].
 pose proof(m _ paid)as h;rewrite ArithmeticDevelopedPhysicalPrice.debt_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in h;exact h.
Qed.
Definition policy Q:=ArithmeticDevelopedPhysicalPrice.extended Q(region_credit Q).
(** A credit evaluated against the regional policy may postpone the decision
    again. The resulting certificate is in exactly the same bounded policy. *)
Theorem absorb G Q (C:ArithmeticDevelopedPhysicalPrice.credit(policy Q))p n t l i j
 (rs:ArithmeticDevelopedPathInvariant.bounds G p n t l)(paid:derives G(debt _ C p(vertex n t l)i j)):
 derives G(safe Q p(vertex n t l)i j).
Proof. eapply(from_credit G Q(ArithmeticDevelopedPhysicalPrice.joined Q(region_credit Q)C));[exact rs|apply or_right;exact paid]. Qed.
Theorem defer G Q p n t l i j (rs:ArithmeticDevelopedPathInvariant.bounds G p n t l)
 (later:derives G(ArithmeticDevelopedNextPassPrice.next(policy Q)p(vertex n t l)i j)):
 derives G(safe Q p(vertex n t l)i j).
Proof. exact(absorb G Q(ArithmeticDevelopedNextPassPrice.credit(policy Q))p n t l i j rs later). Qed.
Theorem offer G Q p n t l i j (rs:ArithmeticDevelopedPathInvariant.bounds G p n t l)
 (neutral:derives G(Not(head t)))(paid:derives G(safe Q p(vertex n t l)i j)):
 derives G(key(fixed(policy Q))true p n t l i j).
Proof. exact(ArithmeticDevelopedPhysicalPrice.offer Q(region_credit Q)G p n t l i j rs neutral paid). Qed.

Local Lemma offset_closed G Q p T i j (closed:derives G(laws Q p T i j)):
 derives G(ArithmeticDevelopedOffsetPrefix.closed p T).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce.
 pose(f:=fun k=>7+k). pose(J:=ArithmeticBoundedQuantifierBlocks.context 7(rank p)G).
 pose proof(push 7(rank p)G _ closed)as moved.
 unfold raise in moved;rewrite laws_ren in moved.
 assert(rs:room J(ren f p)Var)by(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;
   apply ArithmeticClauseAssignments.variable_bound;exact b).
 pose(rule:=apply_laws J Q(ren f p)(rn f T)(rn f i)(rn f j)Var rs moved).
 apply imp_intro,imp_intro;eapply imp_elim;[eapply and_left;eapply imp_elim;
   [do 2 apply under;exact rule|apply here]|apply under,here].
Qed.

(** An offset prefix traverses the same witnessing set, even when the
    number of binder shifts is unavailable as an external natural number. *)
Theorem along_offsets G Q p x y i j (start:derives G(safe Q p x i j))
 (prefix:derives G(ArithmeticDevelopedOffsetPrefix.path p x y)):derives G(safe Q p y i j).
Proof.
 eapply(open_region _ _ _ _ _ _ _ start);intros J f T move0 fit closed incoming.
 rewrite safe_ren;pose proof(move0 _ prefix)as route;rewrite ArithmeticDevelopedOffsetPrefix.path_ren in route.
 eapply pack;[exact fit|exact closed|].
 eapply ArithmeticFusedPathClosure.use_link;[exact(and_right _ _ _ (and_right _ _ _ route))|exact fit|
   rewrite ArithmeticDevelopedOffsetPrefix.condition_at;exact(offset_closed _ _ _ _ _ _ closed)|exact incoming].
Qed.

(** Together with [defer], this characterizes regional credit by what the
    next physical pass can supply, including every possible offset prefix. *)
Theorem unfold_at G Q p x i j (paid:derives G(safe Q p x i j)):
 derives G(ArithmeticDevelopedNextPassPrice.next(policy Q)p x i j).
Proof.
 apply ArithmeticDevelopedNextPassPrice.introduce;intros J f s move0 rs prefix edge.
 pose proof(move0 _ paid)as start;rewrite safe_ren in start.
 pose(prior:=along_offsets _ _ _ _ _ _ _ start prefix).
 eapply or_elim;[exact(after_pass _ _ _ _ _ s rs edge prior)| |].
 - eapply(ArithmeticDevelopedQueryInclusion.lift Q(policy Q)
    (ArithmeticDevelopedPhysicalPrice.included Q(region_credit Q)));apply here.
 - eapply offer;[repeat split;apply under;apply rs;lia|eapply and_left;apply here|eapply and_right;apply here].
Qed.
End ArithmeticDevelopedPriceRegion.
Print Assumptions ArithmeticDevelopedPriceRegion.after_offset.
Print Assumptions ArithmeticDevelopedPriceRegion.after_pass.
Print Assumptions ArithmeticDevelopedPriceRegion.from_credit.
Print Assumptions ArithmeticDevelopedPriceRegion.absorb.
Print Assumptions ArithmeticDevelopedPriceRegion.defer.
Print Assumptions ArithmeticDevelopedPriceRegion.offer.
Print Assumptions ArithmeticDevelopedPriceRegion.along_offsets.
Print Assumptions ArithmeticDevelopedPriceRegion.unfold_at.
