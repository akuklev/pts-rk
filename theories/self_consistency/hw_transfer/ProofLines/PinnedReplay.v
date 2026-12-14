(** The caller supplies the theory, target table and root independently of
    the proof. A proof may append formula IDs but cannot replace one. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Hilbert Theories ProofCode.
From ProofLines Require Import FormulaTable Replay.
Import ListNotations.

Lemma insert_extends T small i n large : insert T small i n = Some large -> extends small large.
Proof.
  unfold insert. destruct (Table.find i small) eqn:fresh; [discriminate|].
  destruct (read_node T small n) as [[p b]|]; [|discriminate]. intros [= <-] j e found.
  destruct (Table.E.eq_dec j i); [congruence|now rewrite Table.gso].
Qed.

Lemma build_extension T extra : forall small large, build_from T small extra = Some large ->
  extends small large /\ (coherent T small -> coherent T large).
Proof.
  induction extra as [|[i n] rest IH]; intros small large; cbn.
  - intros [= <-]; split; [intros j e H; exact H|auto].
  - destruct (insert T small i n) as [middle|] eqn:ins; [|discriminate].
    intro built. destruct (IH _ _ built) as [ext good].
    split; [intros j e found; apply ext, (insert_extends _ _ _ _ _ ins), found|].
    intro initial. apply good, (insert_coherent _ _ _ _ _ initial ins).
Qed.

Definition target_value T prefix root :=
  match build T prefix with
  | Some base => option_map tree (Table.find root base)
  | None => None
  end.

Definition verify_for T prefix root extra lines :=
  match build T prefix with
  | Some base =>
      match Table.find root base with
      | Some _ =>
          match build_from T base extra with
          | Some db => replay T db lines root
          | None => false
          end
      | None => false
      end
  | None => false
  end.

Theorem pinned_agreement T prefix root extra lines phi :
  target_value T prefix root = Some phi ->
  verify_for T prefix root extra lines = true ->
  exists base db,
    build T prefix = Some base /\ build_from T base extra = Some db /\
    Hilbert.check (axiom_formula T) (map (expand_line db) lines) phi = true.
Proof.
  unfold target_value, verify_for. destruct (build T prefix) as [base|] eqn:pre; [|discriminate].
  destruct (Table.find root base) as [e|] eqn:bound; [|discriminate].
  intros [= <-]. destruct (build_from T base extra) as [db|] eqn:built; [|discriminate].
  intro ok. exists base, db. split; [reflexivity|]. split; [exact built|].
  destruct (build_extension _ _ _ _ built) as [ext good].
  pose proof (replay_agrees _ _ _ _ (good (build_coherent _ _ _ pre)) ok) as result.
  assert (value db root = tree e) as pin by (unfold value; now rewrite (ext _ _ bound)).
  now rewrite pin in result.
Qed.

Corollary pinned_packet T prefix root extra lines phi :
  target_value T prefix root = Some phi ->
  verify_for T prefix root extra lines = true ->
  exists base db, build T prefix = Some base /\ build_from T base extra = Some db /\
    check_code_for T phi (encode_packet_code (Packet T phi (map (expand_line db) lines))) = true.
Proof.
  intros bound ok. destruct (pinned_agreement _ _ _ _ _ _ bound ok) as (base & db & pre & built & H).
  exists base, db. rewrite check_code_encode. auto.
Qed.

Print Assumptions pinned_agreement.
Print Assumptions pinned_packet.
