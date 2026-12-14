(** Re-encode a history using the query bounds of its adjacent digits.
    Index and digit evidence are available at the point where a new edge
    is inserted into the destination word. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticInductionSyntax ArithmeticGreedyWalkSyntax
 ArithmeticGreedyWalkCombine ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionRules ArithmeticCallBounds
 ArithmeticParallelHistoryInvariant ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalHistoryTraversal
 ArithmeticOriginalStepProgram ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedLocatedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticGreedyWalkSyntax.ArithmeticGreedyWalkSyntax.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation step:=ArithmeticOriginalStepProgram.fact.
Local Abbreviation rn:=rename_term.
Definition edge_map G (p:nat->term):=forall K f,mv G K f->forall i x y,
 derives K (Le (Succ i) (rn f(p 5))) ->
 derives K (at_digit (ren f p) (Succ i) x) -> derives K (at_digit (ren f p) i y) ->
 derives K (step (rn f(p 0)) (rn f(p 1)) (rn f(p 2)) x y) ->
 derives K (step (rn f(p 7)) (rn f(p 8)) (rn f(p 9)) x y).
Lemma moved_map G K f (m:mv G K f) p (H:edge_map G p):edge_map K (ren f p).
Proof.
 intros C g h i x y I X Y E;unfold at_digit,ren in I,X,Y,E|-*;repeat match goal with H0:context[rn g(rn f ?t)]|-_=>rewrite(rename_term_comp t g f)in H0 end;repeat match goal with |-context[rn g(rn f ?t)]=>rewrite(rename_term_comp t g f)end.
 exact (H _ _ (ArithmeticSuperdevelopmentSubstitutionRules.compose _ _ _ _ _ m h) i x y I X Y E).
Qed.
Record valid G (p:nat->term):Type:=Valid {map:edge_map G p; original:derives G (trace p);
 endpoint:derives G (Le (p 11) (p 7)); room:derives G (Le (Add (p 12) (p 5)) (p 7));
 same_end:derives G(Eq(p 4)(p 11))}.
Arguments map {G p} _. Arguments original {G p} _. Arguments endpoint {G p} _. Arguments room {G p} _. Arguments same_end {G p} _.
Lemma moved G K f (m:mv G K f) p (F:valid G p):valid K (ren f p).
Proof. constructor;[exact(moved_map _ _ _ m _ (map F))|pose proof(m _ (original F))as T;rewrite trace_rename in T;exact T|exact(m _ (endpoint F))|exact(m _ (room F))|exact(m _ (same_end F))]. Qed.
Lemma zero G p (F:valid G p):derives G(level Keep p Zero).
Proof.
 apply build;intros K f m z I D;pose(q:=ren f p);pose(ff:=moved _ _ _ m p F).
 pose(eq:=ArithmeticNormalHistoryTraversal.digit_unique K(q 6)(Succ(q 0))Zero z(q 4)D(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ (original ff))).
 eapply ArithmeticNormalHistoryConstructors.stopped;[eapply transitivity;[exact eq|exact(same_end ff)]|exact(endpoint ff)].
Qed.
Lemma next G p i (F:valid G p) (P:derives G(level Keep p i)):derives G(level Keep p(Succ i)).
Proof.
 apply build;intros K f m z I D;pose(q:=ren f p);pose(a:=rn f i);pose(ff:=moved _ _ _ m p F).
 eapply (ArithmeticParallelHistoryInvariant.open_previous K (ArithmeticGreedyWalkCombine.config q) a z);[exact I|exact(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ (original ff))|exact D|].
 intros C g h v V E;rewrite suffix_rename;pose(r:=ren g q).
 pose proof(h _ (m _ P))as pp;rewrite !level_rename in pp.
 pose(prev:=use C Keep r (rn g a) v pp (ArithmeticCallBounds.forget_successor _ _ _ (h _ I)) V).
 eapply(ArithmeticNormalHistoryConstructors.prepend C(r 7)(r 8)(r 9)(rn g z)v(r 11)_(Add(r 12)(rn g a))).
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact(h _ I)|exact(h _ (room ff))].
 - apply arithmetic,addition_successor.
 - eapply(map ff C g h (rn g a));[exact(h _ I)|pose proof(h _ D)as d;rewrite at_rename in d;exact d|exact V|exact E].
 - exact prev.
Qed.
Theorem traced G p (F:valid G p):derives G(suffix Keep p(p 3)(p 5)).
Proof.
 assert(H:derives G(All(property Keep p))).
 {apply induct;[apply level_bounded|rewrite inst_property;exact(zero G p F)|rewrite next_property;apply all_intro,imp_intro].
 match goal with |-derives ?C _=>assert(m:mv G C S) by (intros A h;apply under,renaming;exact h) end.
 exact(next _ (ren S p)(Var 0)(moved _ _ _ m p F)(here _ _)). }
 pose proof(all_elim _ _ (p 5) H)as I;rewrite inst_property in I.
 exact(use G Keep p(p 5)(p 3)I(reflexive _ _)(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (original F))).
Qed.
End ArithmeticFusedLocatedWalk.
Print Assumptions ArithmeticFusedLocatedWalk.traced.
