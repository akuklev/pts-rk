(** Keep the fixed guarded deduction on the positive side of the interface. *)
From Stdlib Require Import Lists.List.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Matrix Ladder Replay Admission Observer.
From ManuscriptStepTwo Require Endpoint.
Import E ListNotations.
Definition inventory := guard Endpoint.consistency.
Lemma checked : genuine inventory.
Proof. exact(Admission.inventory Endpoint.consistency). Qed.
Theorem replay levels : reads levels zero_env inventory ->
 reads levels zero_env (negative Observation.Published.A).
Proof. intro paid;apply (@DirectWindow.Replay.run [] _ Endpoint.consistency levels zero_env paid);intros b []. Qed.
Definition observe em p w := select em inventory checked Observation.Published.A p w.
Theorem attack levels p w : verify inventory Observation.Published.A p w levels=true ->
 Observation.accepts Observation.Published.A p w=true ->
 eval levels zero_env (negative Observation.Published.A)=false.
Proof. apply rejects. Qed.
Print Assumptions checked.
Print Assumptions replay.
Print Assumptions observe.
Print Assumptions attack.
