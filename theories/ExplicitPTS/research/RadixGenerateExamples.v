From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixGenerate.
Import ListNotations.

(** The first pair emits two new partners. Both must subsequently meet
    the earlier labels and each other. A rule that needs the absent
    private label [Hidden] cannot introduce it. *)
Inductive label : Set := A | B | C | D | E | F | G | Hidden.
Definition equal (x y : label) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition pol x := match x with B | D | F | Hidden => false | _ => true end.
Definition send p n : graph@{Set Set Set Set} label nat := equation (node p []) (node n []).
Definition rules p n :=
  match p, n with
  | A, B => Some (send C D)
  | A, D => Some (send E B)
  | C, B => Some (send C F)
  | C, D => Some (send G D)
  | E, F => Some empty
  | A, Hidden => Some (send G Hidden)
  | _, _ => None
  end.
Lemma polar p n g : rules p n = Some g -> pol p = true /\ pol n = false.
Proof. destruct p,n; cbn; intuition discriminate. Qed.
Lemma finite : exists xs : list label, forall x, In x xs.
Proof. exists [A;B;C;D;E;F;G;Hidden]; intros []; cbn; tauto. Defined.
Definition labels := RadixGenerate.generate equal pol rules polar finite [A;B;A].
Example batches : labels = [G;F;E;C;D;B;A].
Proof. vm_compute; reflexivity. Qed.
Example no_seeds : RadixGenerate.generate equal pol rules polar finite [] = [].
Proof. vm_compute; reflexivity. Qed.
Print Assumptions batches.
