(** Formula IDs and proof-line references occupy separate tables. Line
    reference 1 is ordinary zero-based Hw index 0. All successes below are
    about the specific submitted trace, including unused intermediate lines. *)
From Stdlib Require Import Lists.List Bool.Bool PArith.PArith Arith.PeanoNat Lia.
From Hw Require Import Syntax Hilbert Theories ProofCode.
From ProofLines Require Import FormulaTable AxiomLookup.
Import ListNotations.

Inductive rule := ByAx (a : axref) | ByMP (implication premise : positive)
                | ByGen (premise : positive).
Record shared_line := Row { conclusion : positive; via : rule }.
Definition hw_index p := Nat.pred (Pos.to_nat p).
Definition expand_line db l : line axiom_tag :=
  Line (value db (conclusion l))
    (match via l with
     | ByAx a => Ax (original_tag db a)
     | ByMP i j => MP (hw_index i) (hw_index j)
     | ByGen i => Gen (hw_index i)
     end).

Definition history := Table.t positive.
Definition step T db (previous : history) l :=
  match via l with
  | ByAx a => axiom_ok T db (conclusion l) a
  | ByMP i j =>
      match Table.find i previous, Table.find j previous with
      | Some f, Some p => matches db (Arrow (Ref p) (Ref (conclusion l))) f
      | _, _ => false
      end
  | ByGen i =>
      match Table.find i previous with
      | Some p => matches db (ForallP (Ref p)) (conclusion l)
      | None => false
      end
  end.

Fixpoint steps T db next previous lines :=
  match lines with
  | [] => true
  | l :: rest =>
      if step T db previous l then
        steps T db (Pos.succ next) (Table.add next (conclusion l) previous) rest
      else false
  end.

Fixpoint final_id (lines : list shared_line) :=
  match lines with
  | [] => None
  | l :: rest => match rest with [] => Some (conclusion l) | _ => final_id rest end
  end.

Definition replay T db lines target :=
  match final_id lines with
  | Some i => if Pos.eqb i target then steps T db 1%positive (Table.empty positive) lines else false
  | None => false
  end.

Definition verify T nodes lines target :=
  match build T nodes with Some db => replay T db lines target | None => false end.

Definition represents db (previous : history) (claims : list formula) :=
  forall i c, Table.find i previous = Some c -> nth_error claims (hw_index i) = Some (value db c).

Lemma step_agrees T db previous claims l :
  coherent T db -> represents db previous claims -> step T db previous l = true ->
  check_line (axiom_formula T) claims (expand_line db l) = true.
Proof.
  intros good hist. destruct l as [c [a|i j|i]]; cbn [step expand_line conclusion via check_line reason claim].
  - intro hit. rewrite (axiom_lookup_agrees _ _ _ _ good hit). apply eqb_refl.
  - destruct (Table.find i previous) as [f|] eqn:Fi; [|discriminate].
    destruct (Table.find j previous) as [p|] eqn:Fj; [|discriminate].
    intro hit. pose proof (matched_shape T db (Arrow (Ref p) (Ref c)) good f hit) as shape.
    rewrite (hist _ _ Fi), (hist _ _ Fj), shape. cbn [instantiate].
    now rewrite !eqb_refl.
  - destruct (Table.find i previous) as [p|] eqn:Fi; [|discriminate].
    intro hit. pose proof (matched_shape T db (ForallP (Ref p)) good c hit) as shape.
    rewrite (hist _ _ Fi), shape. apply eqb_refl.
Qed.

Lemma extend_history db prev claims c :
  represents db prev claims ->
  represents db (Table.add (Pos.of_succ_nat (length claims)) c prev) (claims ++ [value db c]).
Proof.
  intros hist i x found. destruct (Pos.eq_dec i (Pos.of_succ_nat (length claims))) as [->|ne].
  - rewrite Table.gss in found. inversion found; subst. unfold hw_index.
    rewrite SuccNat2Pos.id_succ. cbn. rewrite nth_error_app2 by lia.
    now rewrite Nat.sub_diag.
  - rewrite Table.gso in found by exact ne. specialize (hist _ _ found).
    rewrite nth_error_app1; [exact hist|]. apply nth_error_Some. congruence.
Qed.

Lemma steps_agree T db lines : coherent T db -> forall previous claims,
  represents db previous claims ->
  steps T db (Pos.of_succ_nat (length claims)) previous lines = true ->
  check_lines (axiom_formula T) claims (map (expand_line db) lines) = true.
Proof.
  intros good. induction lines as [|l rest IH]; intros prev claims rep; [reflexivity|].
  cbn [steps]. destruct (step T db prev l) eqn:hit; [|discriminate].
  cbn [map check_lines]. rewrite (step_agrees _ _ _ _ _ good rep hit). cbn [andb].
  rewrite <- SuccNat2Pos.inj_succ.
  replace (S (length claims)) with (length (claims ++ [value db (conclusion l)]))
    by (rewrite length_app; cbn; lia).
  apply IH, extend_history, rep.
Qed.

Lemma final_id_last db lines i : final_id lines = Some i ->
  last_claim (map (expand_line db) lines) = Some (value db i).
Proof.
  induction lines as [|l rest IH]; [discriminate|].
  destruct rest as [|k rest].
  - intros [= <-]. reflexivity.
  - intro E. specialize (IH E).
    unfold last_claim in *. cbn [map length] in *.
    replace (S (S (length (map (expand_line db) rest))) - 1)
      with (S (S (length (map (expand_line db) rest)) - 1)) by lia.
    exact IH.
Qed.

Theorem replay_agrees T db lines target : coherent T db ->
  replay T db lines target = true ->
  Hilbert.check (axiom_formula T) (map (expand_line db) lines) (value db target) = true.
Proof.
  intros good. unfold replay. destruct (final_id lines) as [i|] eqn:E; [|discriminate].
  destruct (Pos.eqb i target) eqn:same; [|discriminate]. apply Pos.eqb_eq in same; subst i.
  intro valid. apply check_intro.
  - apply (steps_agree _ _ _ good (Table.empty positive) []).
    + intros i c H. now rewrite Table.gempty in H.
    + exact valid.
  - exact (final_id_last _ _ _ E).
Qed.

(** Bind the replay to an independently specified literal target. *)
Theorem replay_at_target T nodes db lines root phi :
  build T nodes = Some db -> value db root = phi -> verify T nodes lines root = true ->
  Hilbert.check (axiom_formula T) (map (expand_line db) lines) phi = true.
Proof.
  intros built <-. unfold verify. rewrite built.
  apply replay_agrees, (build_coherent _ _ _ built).
Qed.

Theorem replay_packet T nodes db lines root phi :
  build T nodes = Some db -> value db root = phi -> verify T nodes lines root = true ->
  check_code_for T phi (encode_packet_code (Packet T phi (map (expand_line db) lines))) = true.
Proof. rewrite check_code_encode. exact (replay_at_target T nodes db lines root phi). Qed.

Print Assumptions build_coherent.
Print Assumptions axiom_lookup_agrees.
Print Assumptions replay_agrees.
Print Assumptions replay_at_target.
Print Assumptions replay_packet.
