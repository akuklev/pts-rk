(** Carry all earlier arithmetic-domain hypotheses into the current assignment
    word. Each change of word is licensed by a specific vacuous-quantifier
    row of the stage. Quantifiers and finite conjunctions are proved in R. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Hw Require Import Theories HInterpretation HFiniteMarginSemantics FullNATInterpretation.
From Robinson Require Import FiniteFold.
From RankPrefix Require Bounded.
From FiniteReflection Require Reading Inference.
From CutTransfer Require Prefix Transfer.
Import FirstOrder FunctionalSyntax ListNotations.
Module H := Hw.Syntax.
Unset Implicit Arguments.

Definition next m ps := h_nat_minus_template m :: map (H.ren S) ps.
Fixpoint accumulated m n ps := match n with
 | 0 => ps | S k => accumulated m k (next m ps) end.

Fixpoint carries (ps:list H.formula) := match ps with
 | [] => Reading.leaf Prefix.default_atom
 | p::rest => Reading.fork (Reading.leaf (H.Imp p (H.All (H.ren S p)))) (carries rest)
 end.
Fixpoint guard m n ps := match n with
 | 0 => Reading.leaf Prefix.default_atom
 | S k => Reading.fork (carries ps) (Reading.bind (guard m k (next m ps)))
 end.
Definition legal ps := Forall (fun p=>formula_wf TH p=true) ps.
Lemma legal_next m ps (h:legal ps) : legal (next m ps).
Proof.
 constructor;[apply h_nat_minus_template_language|]. induction h;cbn;constructor;auto.
 now rewrite formula_wf_ren.
Qed.
Lemma genuine_carries ps (h:legal ps): Inference.genuine (carries ps).
Proof.
 induction h as [|x xs hx tail ih];[apply Prefix.default_genuine|]. split;[|assumption].
 exists (LVacuous x). unfold axiom_formula,Theories.guard;cbn [raw_axiom formula_wf].
 now rewrite formula_wf_ren,hx.
Qed.
Lemma genuine m n ps (h:legal ps): Inference.genuine (guard m n ps).
Proof.
 revert ps h;induction n;intros ps h;[apply Prefix.default_genuine|].
 split;[apply genuine_carries,h|apply IHn,legal_next,h].
Qed.

Definition holds {k} G (top c data env:term k) ps :=
 forall p, In p ps -> derives G (Reading.read top c data env p).
Lemma vacuous {k} G (top c data env:term k) ps p (member:In p ps)
 (supply:derives G (Reading.test top c data env (carries ps))) :
 derives G (Reading.read top c data env (H.Imp p (H.All (H.ren S p)))).
Proof.
 induction ps as [|a rest ih];[contradiction|].
 destruct member as [<-|member];[exact (conjunction_left _ _ _ _ supply)|].
 apply ih;[exact member|exact (conjunction_right _ _ _ _ supply)].
Qed.
Lemma open_at {k} G (top:term k) p
 (all:derives G (universal (implication (less_equal (variable fzero) (Reading.raise top)) p))) :
 derives (less_equal (variable fzero) (Reading.raise top)::map (frename fsucc) G) p.
Proof.
 eapply implication_elim;[apply under,Bounded.fresh_body,all|apply here_rule].
Qed.

Definition body_at m n ps q := forall k G (top c data env:term k),
 holds G top c data env (accumulated m n ps) ->
 derives G (Reading.read top c data env (full_nat_translation m q)).

Lemma enter m n ps q (body:body_at m n ps q) :
 forall k G (top c data env:term k),
 derives G (Reading.test top c data env (guard m n ps)) ->
 holds G top c data env ps ->
 derives G (Reading.read top c data env (full_nat_translation m (hfm_prefix n q))).
Proof.
 revert ps body;induction n as [|n ih];intros ps body k G top c data env supply names.
 - exact (body k G top c data env names).
 - apply universal_intro,implication_intro,implication_intro.
   apply (ih (next m ps) body).
   + apply under,open_at. exact (conjunction_right _ _ _ _ supply).
   + intros p [<-|old];[apply here_rule|].
     apply in_map_iff in old as [a [<- old]].
     apply under,open_at. eapply implication_elim.
     * exact (vacuous G top c data env ps a old (conjunction_left _ _ _ _ supply)).
     * apply names,old.
Qed.
Definition compile m n q (body:body_at m n [] q) :
 Transfer.family (full_nat_translation m (hfm_prefix n q)).
Proof.
 destruct (Prefix.covers _ (genuine m n [] (Forall_nil _))) as [i cover].
 exists i;intros b fit. apply DirectRTheorem7.Theorem7.effective_deduction.
 apply universal_intro,universal_intro,universal_intro,implication_intro.
 apply (enter m n [] q body).
 - apply cover,(Prefix.weaken_index i b fit),here_rule.
 - intros p impossible;contradiction.
Defined.
Print Assumptions enter.
Print Assumptions compile.
