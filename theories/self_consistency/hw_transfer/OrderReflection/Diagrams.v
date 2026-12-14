(** Split on the finitely many atomic comparisons inside the Hilbert calculus. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Theories Syntax TheoryHilbertContext TheoryPropositionalSeeds.
From EqualityPatterns Require Logic.
From OrderReflection Require FiniteRanks OrderRules.
Import ListNotations.
Local Abbreviation D := (theory_context_derives TEA).
Local Abbreviation edge := OrderRules.edge.
Definition records G cells r := forall i j, In (i,j) cells -> D G(Logic.lit (r i j)(edge i j)).

Lemma insert G cells r a b (on:bool) (have:records G cells r) :
 exists s, records (Logic.lit on (edge a b)::G) ((a,b)::cells) s.
Proof.
 exists (fun i j=>if (i=?a)&&(j=?b) then on else r i j).
 intros i j member;destruct ((i=?a)&&(j=?b))eqn:same.
 - apply andb_true_iff in same as [ia jb];apply Nat.eqb_eq in ia,jb;subst.
   apply Logic.top;destruct on;reflexivity.
 - apply Logic.push,have. destruct member as [eq|inside];[|assumption].
   inversion eq;subst;rewrite !Nat.eqb_refl in same;discriminate.
Qed.
Lemma enumerate cells goal (ok:formula_wf TEA goal=true):
 forall G,(forall H r, records H cells r->D H goal)->D G goal.
Proof.
 induction cells as [|[a b] cells ih];intros G use.
 - apply(use G(fun _ _=>false));intros i j [].
 - apply(ih G);intros H r have. apply(Logic.split_case TEA H (edge a b) goal);try reflexivity;try assumption.
   + destruct(insert _ _ _ a b true have)as [s supplied];exact(use _ s supplied).
   + destruct(insert _ _ _ a b false have)as [s supplied];exact(use _ s supplied).
Qed.

Lemma finite_cases n (P:nat->Prop) (escape:Prop):
 (forall i,i<n->P i \/ escape)->(forall i,i<n->P i) \/ escape.
Proof.
 induction n as [|n ih];intro point;[left;intros;lia|].
 destruct(ih ltac:(intros;apply point;lia))as [init|done];[|now right].
 destruct(point n ltac:(lia))as [last|done];[|now right].
 left;intros i hi;destruct(Nat.eq_dec i n)as [->|ne];[assumption|apply init;lia].
Qed.
Definition total n (r:nat->nat->bool) := forall i j,i<n->j<n->r i j=true \/ r j i=true.
Definition transitive n (r:nat->nat->bool) :=
 forall i j k,i<n->j<n->k<n->r i j=true->r j k=true->r i k=true.
Definition observed G n r := forall i j,i<n->j<n->D G (Logic.lit (r i j)(edge i j)).

Lemma total_or G n r (obs:observed G n r): total n r \/ D G theory_false.
Proof.
 assert(parts:(forall i,i<n->forall j,j<n->r i j=true \/ r j i=true) \/ D G theory_false).
 { apply finite_cases;intros i hi;apply finite_cases;intros j hj.
   specialize(obs i j hi hj)as a;specialize(obs j i hj hi)as b.
   destruct(r i j),(r j i);try solve[left;intuition]. right;exact(OrderRules.inconsistent _ _ _ a b). }
 destruct parts as [all|no];[left;unfold total;intros;apply all;assumption|now right].
Qed.
Lemma transitive_or G n r (obs:observed G n r):transitive n r \/ D G theory_false.
Proof.
 assert(parts:(forall i,i<n->forall j,j<n->forall k,k<n->r i j=true->r j k=true->r i k=true) \/ D G theory_false).
 { apply finite_cases;intros i hi;apply finite_cases;intros j hj;apply finite_cases;intros k hk.
   specialize(obs i j hi hj)as a;specialize(obs j k hj hk)as b;specialize(obs i k hi hk)as c.
   destruct(r i j),(r j k),(r i k);try solve[left;congruence].
   right;exact(Logic.contra TEA _ _ (OrderRules.trans _ _ _ _ a b) c). }
 destruct parts as [all|no];[left;unfold transitive;intros;apply all with (j:=j);assumption|now right].
Qed.

Definition cells n := list_prod (seq 0 n) (seq 0 n).
Lemma observed_all G n r (rows:records G (cells n) r):observed G n r.
Proof. intros i j hi hj;apply rows,in_prod;apply in_seq;lia. Qed.
Print Assumptions enumerate.
Print Assumptions transitive_or.
