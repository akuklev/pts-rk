(** A telescope records one measured formation for each actual lookup.
    Its full tag and grade are enough for every measured choice made later. *)
From Stdlib Require Import List Lia.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage TagInductionRules.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticTypedVariable ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticNormalLookupValues
 ArithmeticLocalAssignments ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation map_terms := RoundLogic.mapped.
Local Abbreviation raw W R op xs := (fact R (Succ W) op xs).
Local Abbreviation env := RoundLogic.env.

(** The fixed registers are the original checker, tagger, source bound,
    height model, receiving lookup checkers, and the two telescopes. *)
Definition registers e tags W P V K d C D E : env :=
 fun i => nth i [e 0;e 1;tags;e 8;e 18;e 19;W;P;V;K;d;C;D;E] Zero.
Definition written (b : env) i T p h a A l g :=
 And (Faithful.formed (b 0) (b 1) (b 2) (b 10) (b 11) T a p A l g)
 (And (Depth.tree (b 4) (b 5) p h)
 (And (Le h (b 3)) (Faithful.output (b 6) (b 7) (b 8) (b 9) (b 12) (b 13) i A g))).
Definition pattern := written (fun i => Var (8+i)) (Var 6) (Var 7) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5).
Definition site (b : env) i T := RoundLogic.locals 6 (Faithful.cap (b 0)) pattern [i;T] b.
Definition branch (b : env) i T := Imp (raw (b 0) (b 1) Lookup [b 11;i;T]) (site b i T).
Definition table (b : env) := ArithmeticBoundedQuantifierBlocks.alls 2 (b 0) (branch (map_terms (up 2) b) (Var 1) (Var 0)).
Lemma small b : bounded (table b).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp; [apply fact_bounded|].
 apply RoundLogic.locals_bounded. unfold pattern,written,Faithful.formed,Faithful.output,TagPackets.ready_formula,Storage.paid.
 repeat first [apply fact_bounded|apply bounded_and|constructor].
Qed.
Lemma written_sub b i T p h a A l g f : subst_formula f (written b i T p h a A l g) =
 written (map_terms (st f) b) (st f i) (st f T) (st f p) (st f h) (st f a) (st f A) (st f l) (st f g).
Proof.
 unfold written,Faithful.formed,Faithful.output,Depth.tree,Depth.row,HeadFacts.lookup; cbn [subst_formula];
 rewrite !fact_subst,TagPackets.formula_sub; unfold tj; cbn [map subst_term];
 rewrite !ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst,ArithmeticTypedVariable.unary_subst; reflexivity.
Qed.
Lemma fields b i T (x : env) : RoundLogic.call pattern (RoundLogic.front 6 x ++ [i;T]) b =
 written b i T (x 0) (x 1) (x 2) (x 3) (x 4) (x 5).
Proof. unfold RoundLogic.call,pattern;rewrite written_sub;reflexivity. Qed.
Lemma output_ren W P V K D E i A g f : rename_formula f (Faithful.output W P V K D E i A g) =
 Faithful.output (rn f W) (rn f P) (rn f V) (rn f K) (rn f D) (rn f E) (rn f i) (rn f A) (rn f g).
Proof. unfold Faithful.output,HeadFacts.lookup;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma site_ren b i T f : rename_formula f (site b i T) = site (map_terms (rn f) b) (rn f i) (rn f T).
Proof. unfold site,Faithful.cap;rewrite RoundLogic.locals_ren;cbn [rn];rewrite TagPackets.ceiling_ren;reflexivity. Qed.
Lemma branch_sub b i T f : subst_formula f (branch b i T) =
 branch (map_terms (st f) b) (st f i) (st f T).
Proof. unfold branch,site,Faithful.cap;cbn [subst_formula];rewrite fact_subst,RoundLogic.locals_sub;cbn [subst_term];
 rewrite TagPackets.ceiling_sub;reflexivity. Qed.
Lemma site_ext b b' i T (agree : forall k,b k=b' k) : site b i T=site b' i T.
Proof. unfold site,RoundLogic.locals;rewrite (agree 0);f_equal;apply RoundLogic.call_ext;intro k;unfold map_terms;rewrite agree;reflexivity. Qed.
Lemma fetch G b i T (saved : derives G (table b)) (input : derives G (raw (b 0) (b 1) Lookup [b 11;i;T])) :
 derives G (site b i T).
Proof.
 pose (args := fun k => nth k [T;i] Zero).
 assert (room : forall k,k<2 -> derives G (Le (args k) (b 0))).
 { intros [|[|k]] ok; [exact (Payment.within _ _ _ _ _ 2 input)|exact (Payment.within _ _ _ _ _ 1 input)|lia]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ args room saved) as read.
 rewrite branch_sub in read. unfold branch in read.
 erewrite (site_ext _ b) in read by (intro k;apply ArithmeticLocalAssignments.assign_up).
 unfold map_terms in read; rewrite !ArithmeticLocalAssignments.assign_up in read.
 change (derives G (Imp (raw (b 0) (b 1) Lookup [b 11;i;T]) (site b i T))) in read.
 exact (imp_elim _ _ _ read input).
Qed.
Lemma put G b i T p h a A l g (source_bound : derives G (Le (b 3) (b 0)))
 (data : derives G (written b i T p h a A l g)) : derives G (site b i T).
Proof.
 pose (form := and_left _ _ _ data). pose (tail := and_right _ _ _ data).
 pose (num := and_left _ _ _ (and_right _ _ _ form)).
 pose (tags := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ form))).
 pose (low := ArithmeticAdditionCancellation.extend_right G (b 0) (Storage.ceiling (b 0))).
 pose (high := ArithmeticDigitBounds.extend_left G (b 0) (Storage.ceiling (b 0))).
 pose (x := fun k => nth k [p;h;a;A;l;g] Zero).
 eapply (RoundLogic.introduce G 6 _ pattern _ _ x).
 - intros [|[|[|[|[|[|k]]]]]] ok;try lia.
   + exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 (and_left _ _ _ form)) low).
   + exact (transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ tail)) (transitive _ _ _ _ source_bound low)).
   + exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 num) low).
   + exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 tags) high).
   + exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 tags) high).
   + exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 num) low).
 - rewrite fields;exact data.
Qed.
Lemma store G b (supply : forall J f (m : ArithmeticSourceModelWitnesses.extends G J f) i T,
 derives J (raw (rn f (b 0)) (rn f (b 1)) Lookup [rn f (b 11);i;T]) -> derives J (site (map_terms (rn f) b) i T)) :
 derives G (table b).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?F::?C) _ => exact (supply _ (fun i=>2+i)
   (ArithmeticSourceModelWitnesses.under_block 2 G (b 0) F) (Var 1) (Var 0) (here C F)) end.
Qed.
Theorem empty G e tags W P V K d D E (raw0 : derives G (model (e 0) (e 1) (Succ (e 0)))) :
 derives G (table (registers e tags W P V K d (atom StructuralCodes.GEmpty) D E)).
Proof.
 apply store;intros J f m i T row. pose proof (m _ raw0) as orig;rewrite model_rename in orig.
 apply false_elim. exact (ArithmeticNormalLookupValues.empty_lookup _ _ _ _ _ orig row).
Qed.
Theorem select G e tags W P V K d C D E n i T k h q A l g
 (entry : derives G (TraceEntry.entry e)) (space : derives G (TraceEntry.comparison_room e))
 (md : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags))
 (depth : derives G (raw (e 0) (e 1) Natural [d;n]))
 (saved : derives G (table (registers e tags W P V K d C D E)))
 (input : derives G (raw (e 0) (e 1) Lookup [C;i;T]))
 (chosen : derives G (Faithful.formed (e 0) (e 1) tags d C T k q A l g))
 (measured : derives G (Depth.tree (e 18) (e 19) q h)) (cap : derives G (Le h (e 8))) :
 derives G (Faithful.output W P V K D E i A g).
Proof.
 pose (b := registers e tags W P V K d C D E).
 eapply (RoundLogic.eliminate _ _ _ _ _ _ _ (fetch G b i T saved input)).
 intros J f m x bound rows;cbn [map] in rows;rewrite fields in rows.
 pose proof (m _ entry) as moved;rewrite TraceEntry.entry_ren in moved.
 pose proof (m _ space) as room;rewrite TraceEntry.comparison_room_ren in room.
 pose proof (m _ md) as tags0;rewrite TagInductionRules.model_ren in tags0.
 pose proof (m _ depth) as label;rewrite fact_rename in label.
 pose proof (m _ chosen) as target;rewrite Choice.formed_ren in target.
 pose proof (m _ measured) as hm;unfold Depth.tree in hm;rewrite DepthView.row_ren in hm.
 pose (w := and_right _ _ _ rows). pose (tail := and_right _ _ _ w).
 pose (eqs := Choice.agreement J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ moved room tags0
  (and_left _ _ _ tail) (m _ cap) (and_left _ _ _ w) hm label (and_left _ _ _ rows) target).
 rewrite output_ren. eapply Choice.lookup; [|exact (and_right _ _ _ tail)].
 exact (and_intro _ _ _ (and_left _ _ _ eqs) (and_right _ _ _ (and_right _ _ _ eqs))).
Qed.
Print Assumptions empty.
Print Assumptions select.
