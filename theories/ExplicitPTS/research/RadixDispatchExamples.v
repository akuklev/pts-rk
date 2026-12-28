From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixDispatch.
Import ListNotations.

(** The exposition's table before merging. Rows A, A', B have codes
    0, 1, 2. Columns r, s, t, u have codes 3, 4, 5, 6. *)
Definition pair : graph@{Set Set Set Set} nat nat :=
  equation (node 0 []) (node 3 []).
Definition rule p n :=
  match p,n with
  | 0,3 | 1,3 => Some empty
  | 0,4 | 1,4 => Some pair
  | 2,5 => Some (beside pair pair)
  | 2,6 => Some (beside pair (beside pair pair))
  | _,_ => None
  end.
Definition trial := candidate Nat.eq_dec [0;1;2;3;4;5;6] (fun i => i <? 3) rule (fun i => i).

(** B with r probes slot 2, owned by s. A with r really erases. *)
Example shared_slot :
  match trial [0;2;2;3] with
  | Some (_,get) => (get 2 3,get 0 4,get 0 3)
  | None => (None,None,None)
  end = (None,Some pair,Some empty).
Proof. reflexivity. Qed.

Example conflicting_shifts : trial [0;0;2;3] = None.
Proof. reflexivity. Qed.
Example wrong_polarity_range :
  candidate Nat.eq_dec [0;1;2;3;4;5;6] (fun i => i <? 3) rule (fun i => 6-i) [0;2;2;3] = None.
Proof. reflexivity. Qed.

Print Assumptions shared_slot.
