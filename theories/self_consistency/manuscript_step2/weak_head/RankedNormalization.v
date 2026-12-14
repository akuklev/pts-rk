(** Entry point for a six-rule derivation, including one obtained by source
    elaboration. The seed is the number of original written subject nodes. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.NormalizationComplexity Require Bounds Runtime.
From Interpretation_of_R Require Import DirectREval.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation HereditaryEvaluation
  OriginalEndpoint ActiveLabels DegreePass PassBounds PassMachine.

Definition active_rank {n G s T g} (D : @judgment n G s T g) := peak (select D).

(** The original beta edge and both endpoint sizes can be read without
    retaining a tagging or a typing derivation. *)
Inductive original_trace {n} (bound : nat) (s : Term nat n) : nat -> Term nat n -> Type :=
| raw_start : Bounds.nodes s <= bound -> original_trace bound s 0 s
| raw_step k t u : original_trace bound s k t -> step nat n t u -> Bounds.nodes u <= bound ->
                   original_trace bound s (S k) u.
Arguments raw_start {n bound s} _.
Arguments raw_step {n bound s k t u} _ _ _.

Lemma forget_trace n B s k (v : expr n) : trace B s k v ->
  original_trace B (forget s) k (forget v).
Proof.
  induction 1; [exact (raw_start l)|exact (raw_step IHtrace (original_step _ _ _ p) l)].
Defined.

Record normalization {n} (G : telescope n) s T g r (t : marked n) : Type := {
  result_typing : judgment G (subject (rounds r t)) T g;
  result_normal : normal (subject (rounds r t)) = true;
  result_trace : trace (Bounds.tower r (size s)) s (count r t) (subject (rounds r t));
  contraction_bound : count r t <= Bounds.tower r (2*size s+1);
  execution_bound : mass (rounds r t) + work (run r t) <= Bounds.tower r (32*size s);
  execution_correct : represents (run r t) (rounds r t)
}.

Theorem normalize_at {n G s T g} (D : @judgment n G s T g) r :
  active_rank D <= r -> normalization G s T g r (select D).
Proof.
  intro cap; pose (t := select D).
  assert (E : subject t = s) by apply selected_subject.
  assert (B : mass t = size s) by (unfold mass; now rewrite E).
  destruct (rounds_normal r n t G T g (selected_typing _ _ _ _ _ D) cap) as [[J _] N].
  constructor.
  - apply unlabel, J.
  - exact N.
  - pose proof (rounds_trace n r t) as P; rewrite B,E in P; exact P.
  - rewrite <- B; apply count_bound.
  - rewrite <- B; apply rounds_work.
  - apply run_correct.
Defined.

Definition normalize_judgment {n G s T g} (D : @judgment n G s T g) :=
  normalize_at D (active_rank D) (Nat.le_refl _).

(** The public original-term conclusion uses the original reduction,
    head evaluator, encoding size and fixed-height elementary bound. *)
Theorem original_elementary {n G s T g} (D : @judgment n G s T g) r :
  active_rank D <= r ->
  let t := select D in let v := subject (rounds r t) in
  (original_trace (Bounds.tower r (Bounds.nodes (forget s))) (forget s) (count r t) (forget v) *
   (RkEval.head_step (forget v) = None) *
   (Bounds.nodes (forget v) + work (run r t) <=
     Bounds.elementaryBound r 32 (Bounds.encodingSize (forget s))))%type.
Proof.
  intros cap t v.
  destruct (normalize_at D r cap) as [J N P C W M].
  split; [split|].
  - exact (forget_trace _ _ _ _ _ P).
  - unfold v,t; rewrite original_head, (normal_stops _ _ N); reflexivity.
  - eapply Nat.le_trans; [exact W|]. apply Bounds.tower_monotone.
    unfold size; pose proof (Runtime.nodes_encoding (forget s)); lia.
Defined.

Module ExposedCallee.
  Local Definition U {n} : expr n := sort 0.
  Local Definition A {n} : expr n := product 0 0 U U.
  Local Definition B {n} : expr n := product 1 1 A A.
  Local Definition low {n} (G : telescope n) :=
    intro_abs G 0 0 U (variable fzero) U (ax_var (extend G U 0) fzero).
  Local Definition high {n} (G : telescope n) :=
    intro_abs G 1 1 A (variable fzero) A (ax_var (extend G A 1) fzero).
  Local Definition maker {n} (G : telescope n) :=
    intro_abs G 0 2 U _ B (high (extend G U 0)).
  Local Definition example_tree :=
    elim_app empty 0 0 U U _ _
      (elim_app empty 1 1 A A _ _
        (elim_app empty 0 2 U B _ _ (maker empty) (ax_sort empty 0)) (low empty))
      (ax_sort empty 0).

  Example same_pass : let t := select example_tree in
    peak t = 2 /\ steps 2 t = 2 /\ peak (pass 2 t) = 1 /\
    steps 1 (pass 2 t) = 1 /\ count 2 t = 3 /\ subject (rounds 2 t) = U.
  Proof. repeat split; reflexivity. Qed.
End ExposedCallee.
