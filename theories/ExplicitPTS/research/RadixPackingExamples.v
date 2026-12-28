From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixMinimizeExamples.
From PTSrk.ExplicitPTS.research Require RadixPacking.
Import ListNotations.

(** Use the same table as the strict minimizer. Choose [Broken] as
    representative on purpose. Its [Read] cell is absent, but [Left]
    supplies the rule required at the shared key. *)
Definition merge x :=
  match x with
  | Left | Right | Later => Broken
  | Again => Read
  | _ => x
  end.
Lemma stable x : merge (merge x) = merge x.
Proof. destruct x; reflexivity. Qed.

Example accepts :
  match @RadixPacking.check _ eq_label labels pos (fun _ => 0) rules
      [Yes; No] merge stable with
  | Some _ => true
  | None => false
  end = true.
Proof. vm_compute; reflexivity. Qed.

Example missing_representative :
  match RadixPacking.image eq_label merge labels pos rules with
  | Some table => (table Broken Read, table Broken Stop)
  | None => (None, None)
  end = (Some (send Broken), Some empty).
Proof. vm_compute; reflexivity. Qed.

(** Erasure, a change to the wiring and a public alias each forbid a merge. *)
Definition erase x := match x with Stop => Read | _ => merge x end.
Example erasure_conflict : RadixPacking.image eq_label erase labels pos rules = None.
Proof. vm_compute; reflexivity. Qed.
Example wiring_conflict : RadixPacking.image eq_label merge labels pos cross = None.
Proof. vm_compute; reflexivity. Qed.
Definition alias x := match x with Yes => No | _ => x end.
Lemma alias_stable x : alias (alias x) = alias x.
Proof. destruct x; reflexivity. Qed.
Example public_conflict :
  @RadixPacking.check _ eq_label labels pos (fun _ => 0) rules
    [Yes; No] alias alias_stable = None.
Proof. vm_compute; reflexivity. Qed.
