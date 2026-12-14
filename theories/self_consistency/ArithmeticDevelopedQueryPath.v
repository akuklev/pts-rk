(** Reachability from one specified occurrence by exactly the offsets and
    decorated passes used by the original query closure. No source book
    occurs in the transition relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticCheckerFacts ArithmeticStructuralCallBounds
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedObservedNode
 ArithmeticFusedPathClosure ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedQueryPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyTree.size. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation seen:=ArithmeticDevelopedObservedNode.now.
Local Abbreviation offset:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge. Local Abbreviation swept:=ArithmeticLiftedPassRows.edge.
Definition shift p(s:nat->term):=And(Eq(s 3)(Add(s 0)(s 6)))(And(Le(s 5)(s 0))(And(offset p(s 5)(s 6)(s 1)(s 4))(seen p(s 3)(s 4)(s 2)))).
Definition pass p(s:nat->term):=And(swept p(s 0)(s 1)(s 2)(s 4)(s 5))(seen p(s 0)(s 4)(s 5)).
Definition step p Z (s:nat->term):=And
 (Imp(shift p s)(Imp(mem Z(code(s 0)(s 1)(s 2)))(mem Z(code(s 3)(s 4)(s 2)))))
 (Imp(pass p s)(Imp(mem Z(code(s 0)(s 1)(s 2)))(mem Z(code(s 0)(s 4)(s 5))))).
Definition closed p Z:=alls 7(rank p)(step(ren(fun h=>7+h)p)(up 7 Z)Var).
Definition condition p:=closed(ren S p)(Var 0).
Definition path p x y:=ArithmeticFusedPathClosure.path(size p)(condition p)x y.
Lemma step_ext p q Z s v(E:forall k,p k=q k)(H:forall k,k<7->s k=v k):step p Z s=step q Z v.
Proof. unfold step,shift,pass;repeat rewrite H by lia;rewrite(ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ext p q _ _ _ _ E),(ArithmeticLiftedPassInvariant.graph_ext p q _ _ _ _ _ E),!(ArithmeticDevelopedObservedNode.now_ext p q _ _ _ E);reflexivity. Qed.
Lemma shift_ren p s f:rename_formula f(shift p s)=shift(ren f p)(ren f s).
Proof. unfold shift;cbn[rename_formula rename_term];rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren,ArithmeticDevelopedObservedNode.now_ren;reflexivity. Qed.
Lemma pass_ren p s f:rename_formula f(pass p s)=pass(ren f p)(ren f s).
Proof. unfold pass;cbn[rename_formula];rewrite ArithmeticLiftedPassInvariant.graph_ren,ArithmeticDevelopedObservedNode.now_ren;reflexivity. Qed.
Lemma step_ren p Z s f:rename_formula f(step p Z s)=step(ren f p)(rn f Z)(ren f s).
Proof. unfold step;cbn[rename_formula];rewrite shift_ren,pass_ren,!ArithmeticFiniteSetActions.member_rename,!ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma step_sub p Z s f:subst_formula f(step p Z s)=step(sub f p)(st f Z)(sub f s).
Proof. unfold step,shift,pass;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_sub,ArithmeticLiftedPassInvariant.graph_sub,!ArithmeticDevelopedObservedNode.now_sub,!ArithmeticFiniteSetActions.member_subst,!ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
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
Proof. apply ArithmeticFusedPathClosure.path_bounded,alls_bounded;unfold step,shift,pass;repeat first[apply ArithmeticBoundedDigits.digit_bounded|apply ArithmeticFusedOccurrenceCopyOffsetEdge.bounded_edge|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticDevelopedObservedNode.now_bounded|apply bounded_le|apply bounded_eq|apply bounded_and|apply bounded_imp]. Qed.
Definition room G p(s:nat->term):=forall h,h<7->derives G(Le(s h)(rank p)).
Lemma bounded_code G p n t l(N:derives G(Le n(rank p)))(F:derives G(Le t(rank p)))(L:derives G(Le l(rank p))):derives G(Le(code n t l)(size p)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[exact N|apply ArithmeticStructuralCallBounds.pair_monotone;assumption]. Qed.
Lemma at_set G p Z s (ranges:room G p s)(c:derives G(closed p Z)):derives G(step p Z s).
Proof. pose proof(assigned 7 G(rank p)_ s ranges c)as h;rewrite step_sub,assign_up,(step_ext _ p _ _ s)in h;[exact h|intro k;apply assign_up|intros k b;apply assign_before;exact b]. Qed.

Definition next (offsetting:bool) s:=if offsetting then code(s 3)(s 4)(s 2) else code(s 0)(s 4)(s 5).
Lemma one G p s (offsetting:bool)(ranges:room G p s)(op:derives G(if offsetting then shift p s else pass p s)):
 derives G(path p(code(s 0)(s 1)(s 2))(next offsetting s)).
Proof.
 eapply ArithmeticFusedPathClosure.edge;[apply bounded_code;apply ranges;lia|destruct offsetting;apply bounded_code;apply ranges;lia|].
 intros J f m Z _ c from;rewrite condition_ren,condition_at in c.
 assert(r:room J(ren f p)(ren f s))by(intros k b;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ (ranges k b))).
 pose(rules:=at_set J(ren f p)Z(ren f s)r c).
 rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in from;destruct offsetting;unfold next;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren.
 - pose proof(m _ op)as o;rewrite shift_ren in o;exact(imp_elim _ _ _ (imp_elim _ _ _ (and_left _ _ _ rules)o)from).
 - pose proof(m _ op)as o;rewrite pass_ren in o;exact(imp_elim _ _ _ (imp_elim _ _ _ (and_right _ _ _ rules)o)from).
Qed.
End ArithmeticDevelopedQueryPath.
Print Assumptions ArithmeticDevelopedQueryPath.one.
