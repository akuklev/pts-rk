(** Select the first physical sweep on a history ending at a known firing.
    An earlier sweep retains its registered suffix to the firing input. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticScopedRenaming
 ArithmeticUniformStampObservers ArithmeticDevelopedHistoryDepth ArithmeticDevelopedObservedNode ArithmeticDevelopedFirstPass ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedPathInvariant ArithmeticDevelopedQueryPath
 ArithmeticFusedOccurrenceCopyTree ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFirstFiring.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation history:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Definition suffix G p N T L V B m u a v b:Type:=
 ((derives G(Eq(key N T L)(key m u a))*derives G(Eq(key N V B)(key m v b)))+derives G(history p(key N V B)(key m u a)))%type.
Definition use_first G p n t l m u a v b X:=forall J f N T L V B,mv G J f->bounds J(ren f p)N T L->
 derives J(prefix(ren f p)(key(rn f n)(rn f t)(rn f l))(key N T L))->derives J(edge(ren f p)N T L V B)->
 suffix J(ren f p)N T L V B(rn f m)(rn f u)(rn f a)(rn f v)(rn f b)->derives J(rename_formula f X).
Definition use_ordered G p n t l m u a v b X:=forall J f N T L V B,mv G J f->bounds J(ren f p)N T L->
 derives J(prefix(ren f p)(key(rn f n)(rn f t)(rn f l))(key N T L))->derives J(edge(ren f p)N T L V B)->
 derives J(Le N(rn f m))->suffix J(ren f p)N T L V B(rn f m)(rn f u)(rn f a)(rn f v)(rn f b)->derives J(rename_formula f X).
Definition recorded G p N T L V B m u a v b:Type:=
 ((derives G(Eq(key N T L)(key m u a))*derives G(Eq(key N V B)(key m v b)))+
  (derives G(ArithmeticDevelopedObservedNode.now p N V B)*derives G(history p(key N V B)(key m u a))))%type.
Definition recording G p n t l m u a v b X:=forall J f N T L V B,mv G J f->bounds J(ren f p)N T L->
 derives J(prefix(ren f p)(key(rn f n)(rn f t)(rn f l))(key N T L))->derives J(edge(ren f p)N T L V B)->
 derives J(Le N(rn f m))->recorded J(ren f p)N T L V B(rn f m)(rn f u)(rn f a)(rn f v)(rn f b)->derives J(rename_formula f X).
Theorem choose_recorded G p n t l m u a v b X (src:bounds G p n t l)(dst:bounds G p m u a)
 (past:derives G(history p(key n t l)(key m u a)))(last:derives G(edge p m u a v b))(go:recording G p n t l m u a v b X):derives G X.
Proof.
 pose(split0:=ArithmeticDevelopedFirstPass.split_path G p n t l m u a src dst past).
 eapply or_elim;[exact split0| |].
 - match goal with |-derives (?H::?J) _=>pose(id0:=fun k:nat=>k);assert(ext:mv G(H::G)id0)by(intros Y h;unfold id0;rewrite ArithmeticScopedRenaming.identity;apply under;exact h);
 assert(stay:mv(H::G)(H::G)id0)by(intros Y h;unfold id0;rewrite ArithmeticScopedRenaming.identity;exact h);
 pose(start:=stay H(here G H))end.
   rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in start.
   pose proof(ext _ last)as op;rewrite ArithmeticLiftedPassInvariant.graph_ren in op.
   assert(bds:bounds _ (ren id0 p)(rn id0 m)(rn id0 u)(rn id0 a))by(destruct dst as [[bm bu]ba];repeat split;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ bm)|exact(ext _ bu)|exact(ext _ ba)]).
   rewrite <-(ArithmeticScopedRenaming.identity X).
   eapply(go _ id0 _ _ _ _ _ ext bds start op);[apply ArithmeticOrderDeductions.reflexive|left;split;apply eq_reflexivity].
 - eapply(ArithmeticBoundedQuantifierBlocks.eliminate 7(rank p));[|apply here];unfold ArithmeticQuantifierBlocks.raise.
   pose(f:=fun k=>7+k).
   match goal with |-derives (?H::?K) _=>pose(h:=here K H);pose(ext0:=ArithmeticSourceModelWitnesses.under_block 7 (ArithmeticDevelopedFirstPass.first p(key n t l)(key m u a)::G) (rank p) H);
 pose(I:=H::K);assert(ext:mv G(H::K)f)by(intros Y g;apply ext0,under;exact g)end.
   unfold ArithmeticDevelopedFirstPass.witness,ArithmeticClauseFormula.up in h;rewrite !ArithmeticFusedOccurrenceCopyTree.key_ren in h.
   assert(bds:bounds I (ren f p)(Var 0)(Var 1)(Var 2))by(repeat split;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under,ArithmeticClauseAssignments.variable_bound;lia).
   assert(after:bounds I(ren f p)(Var 0)(Var 4)(Var 5))by(repeat split;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under,ArithmeticClauseAssignments.variable_bound;lia).
   assert(last_bounds:bounds I(ren f p)(rn f m)(rn f u)(rn f a)).
   { destruct dst as [[d0 d1]d2];repeat split;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ d0)|exact(ext _ d1)|exact(ext _ d2)]. }
   pose(tail0:=and_right _ _ _ (and_right _ _ _ h)).
   pose(depth:=ArithmeticDevelopedHistoryDepth.along I(ren f p)(Var 0)(Var 4)(Var 5)(rn f m)(rn f u)(rn f a)after last_bounds tail0).
   eapply(go _ f(Var 0)(Var 1)(Var 2)(Var 4)(Var 5)ext bds);[exact(and_left _ _ _ h)|exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ h)))|exact depth|right;split;[exact(and_right _ _ _ (and_left _ _ _ (and_right _ _ _ h)))|exact tail0]].
Qed.
Theorem choose_ordered G p n t l m u a v b X (src:bounds G p n t l)(dst:bounds G p m u a)
 (past:derives G(history p(key n t l)(key m u a)))(last:derives G(edge p m u a v b))(go:use_ordered G p n t l m u a v b X):derives G X.
Proof.
 eapply(choose_recorded G p n t l m u a v b X src dst past last).
 intros J f N T L V B more fit route step age tail0.
 eapply(go J f N T L V B more fit route step age);destruct tail0 as [same|[_ after]];[left;exact same|right;exact after].
Qed.
Theorem choose G p n t l m u a v b X (src:bounds G p n t l)(dst:bounds G p m u a)
 (past:derives G(history p(key n t l)(key m u a)))(last:derives G(edge p m u a v b))(go:use_first G p n t l m u a v b X):derives G X.
Proof.
 eapply(choose_ordered G p n t l m u a v b X src dst past last);intros J f N T L V B more fit route pass _ tail0.
 exact(go J f N T L V B more fit route pass tail0).
Qed.
End ArithmeticDevelopedFirstFiring.
Print Assumptions ArithmeticDevelopedFirstFiring.choose.
Print Assumptions ArithmeticDevelopedFirstFiring.choose_ordered.
Print Assumptions ArithmeticDevelopedFirstFiring.choose_recorded.
