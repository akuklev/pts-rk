(** Reachability along the registered binder offsets before the first sweep.
    An offset changes the term and depth while preserving the physical label. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticCheckerFacts ArithmeticStructuralCallBounds
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedObservedNode
 ArithmeticDevelopedQueryPath ArithmeticFusedPathClosure ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetPrefix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyTree.size. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation seen:=ArithmeticDevelopedObservedNode.now.
Local Abbreviation offset:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge. Local Abbreviation swept:=ArithmeticLiftedPassRows.edge.
Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift. Local Abbreviation room:=ArithmeticDevelopedQueryPath.room.
Local Abbreviation bounded_code:=ArithmeticDevelopedQueryPath.bounded_code.
Definition step p Z (s:nat->term):=Imp(shift p s)(Imp(mem Z(code(s 0)(s 1)(s 2)))(mem Z(code(s 3)(s 4)(s 2)))).
Definition closed p Z:=alls 7(rank p)(step(ren(fun h=>7+h)p)(up 7 Z)Var).
Definition condition p:=closed(ren S p)(Var 0).
Definition path p x y:=ArithmeticFusedPathClosure.path(size p)(condition p)x y.
Definition first (A:formula):=match A with And B _=>B|_=>A end.
Lemma step_ext p q Z s v(E:forall k,p k=q k)(H:forall k,k<7->s k=v k):step p Z s=step q Z v.
Proof. exact(f_equal first(ArithmeticDevelopedQueryPath.step_ext p q Z s v E H)). Qed.
Lemma step_ren p Z s f:rename_formula f(step p Z s)=step(ren f p)(rn f Z)(ren f s).
Proof. exact(f_equal first(ArithmeticDevelopedQueryPath.step_ren p Z s f)). Qed.
Lemma step_sub p Z s f:subst_formula f(step p Z s)=step(sub f p)(st f Z)(sub f s).
Proof. exact(f_equal first(ArithmeticDevelopedQueryPath.step_sub p Z s f)). Qed.
Lemma closed_ext p q Z(E:forall k,p k=q k):closed p Z=closed q Z.
Proof. unfold closed;assert(r:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite r;f_equal;apply step_ext;[intro k;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma closed_ren p Z f:rename_formula f(closed p Z)=closed(ren f p)(rn f Z).
Proof. unfold closed;rewrite all_block_rename,step_ren,up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply step_ext;[intro k;apply up_rename|intros k b;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b]. Qed.
Lemma closed_sub p Z f:subst_formula f(closed p Z)=closed(sub f p)(st f Z).
Proof. unfold closed;rewrite block_subst,step_sub,lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply step_ext;[intro k;apply lifted_up|intros k b;apply lifts_before;exact b]. Qed.
Lemma condition_ren p f:rename_formula(lift_rename f)(condition p)=condition(ren f p).
Proof. unfold condition;rewrite closed_ren;apply closed_ext;intro k;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma condition_sub p f:subst_formula(lift_subst f)(condition p)=condition(sub f p).
Proof. unfold condition;rewrite closed_sub;apply closed_ext;intro k;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma condition_at p Z:inst Z(condition p)=closed p Z.
Proof. unfold inst,condition;rewrite closed_sub;apply closed_ext;intro k;apply instantiate_shift_term. Qed.
Lemma path_ext p q x y(E:forall k,p k=q k):path p x y=path q x y.
Proof. unfold path,condition;rewrite(ArithmeticFusedOccurrenceCopyTreeLive.size_ext p q E);f_equal;apply closed_ext;intro k;unfold ren;rewrite E;reflexivity. Qed.
Lemma path_ren p x y f:rename_formula f(path p x y)=path(ren f p)(rn f x)(rn f y).
Proof. unfold path;rewrite ArithmeticFusedPathClosure.path_ren,condition_ren,ArithmeticFusedOccurrenceCopyTree.size_ren;reflexivity. Qed.
Lemma path_sub p x y f:subst_formula f(path p x y)=path(sub f p)(st f x)(st f y).
Proof. unfold path;rewrite ArithmeticFusedPathClosure.path_sub,condition_sub,ArithmeticFusedOccurrenceCopyTree.size_sub;reflexivity. Qed.
Lemma path_bounded p x y:bounded(path p x y).
Proof. apply ArithmeticFusedPathClosure.path_bounded,alls_bounded;unfold step,shift;repeat first[apply ArithmeticBoundedDigits.digit_bounded|apply ArithmeticFusedOccurrenceCopyOffsetEdge.bounded_edge|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticDevelopedObservedNode.now_bounded|apply bounded_le|apply bounded_eq|apply bounded_and|apply bounded_imp]. Qed.
Lemma at_set G p Z s (ranges:room G p s)(c:derives G(closed p Z)):derives G(step p Z s).
Proof. pose proof(assigned 7 G(rank p)_ s ranges c)as h;rewrite step_sub,assign_up,(step_ext _ p _ _ s)in h;[exact h|intro k;apply assign_up|intros k b;apply assign_before;exact b]. Qed.

Theorem one G p s (ranges:room G p s)(edge:derives G(shift p s)):
 derives G(path p(code(s 0)(s 1)(s 2))(code(s 3)(s 4)(s 2))).
Proof.
 eapply ArithmeticFusedPathClosure.edge;[apply bounded_code;apply ranges;lia|apply bounded_code;apply ranges;lia|].
 intros J f m Z _ c from;rewrite condition_ren,condition_at in c.
 assert(fit:room J(ren f p)(ren f s))by(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ (ranges k b))).
 pose(advance:=at_set J(ren f p)Z(ren f s)fit c).
 pose proof(m _ edge)as moved;rewrite ArithmeticDevelopedQueryPath.shift_ren in moved.
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in from|-*;exact(imp_elim _ _ _ (imp_elim _ _ _ advance moved)from).
Qed.
Theorem forget G p x y (old:derives G(path p x y)):derives G(ArithmeticDevelopedQueryPath.path p x y).
Proof.
 eapply(ArithmeticFusedPathClosure.weaken G(size p)(condition p)(ArithmeticDevelopedQueryPath.condition p)x y old).
 intros J f ext U _ both;rewrite condition_ren,condition_at.
 rewrite ArithmeticDevelopedQueryPath.condition_ren,ArithmeticDevelopedQueryPath.condition_at in both.
 apply ArithmeticBoundedQuantifierBlocks.introduce.
 pose(h:=fun k=>7+k). pose(K:=ArithmeticBoundedQuantifierBlocks.context 7(rank(ren f p))J).
 pose(m:=fun A (x:derives J A)=>ArithmeticBoundedQuantifierBlocks.push 7(rank(ren f p))J A x).
 pose proof(m _ both)as both0;unfold ArithmeticQuantifierBlocks.raise in both0;rewrite ArithmeticDevelopedQueryPath.closed_ren in both0.
 assert(fit:room K(ren h(ren f p))Var)by(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact b).
 exact(and_left _ _ _ (ArithmeticDevelopedQueryPath.at_set K(ren h(ren f p))(rn h U)Var fit both0)).
Qed.
End ArithmeticDevelopedOffsetPrefix.
Print Assumptions ArithmeticDevelopedOffsetPrefix.one.
Print Assumptions ArithmeticDevelopedOffsetPrefix.forget.
