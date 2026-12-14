(** The selected declaration is renamed directly into the final context,
    including a suffix depending on it. The embedding grows while the output
    context and its witness stay fixed. *)
From Equations Require Import Equations.
From Stdlib Require Import Lia Arith.PeanoNat.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From ManuscriptSourceDecoration Require Import SourceCut Formation.
From ManuscriptFormationDepth Require Import Transform Cut.
Lemma context_height n G t A(p:@E.typ n G t A):hw(ctx_of p)<=ht p.
Proof. induction p;cbn[ctx_of hw ht];lia. Qed.
Definition formed n (G:Ctx nat n) A bound:Type:={s:formation G A | ht(proof s)<=bound}.
Definition into n (G:Ctx nat n)(w:E.wf G):forall m (D:Ctx nat m)(f:Fin n->Fin m),
 thin G D f->forall dst:E.wf D,forall i,formed m D(rename f(G!!i))(hw dst+hw w).
Proof.
 revert G w;induction n as [|n ih];intros G w m D f env dst i;[dependent elimination i|].
 dependent elimination w as [E.wf_extend G A a p].
 pose(r:=fun j=>f(fsucc j)).
 assert(emb:thin G D r).
 { intro j;pose proof(env(fsucc j))as h;change(rename f(shift(G!!j))=D!!r j)in h;unfold shift in h;rewrite rename_comp in h;exact h. }
 dependent elimination i as [fzero|fsucc j].
 - change(formed _ D(rename f(shift A))(hw dst+S(ht p))).
   unfold shift;rewrite rename_comp. destruct(rename_paid p r emb dst)as [q h].
   exists(form a q);cbn[proof];eapply Nat.le_trans;[exact h|apply Nat.add_le_mono_l,Nat.le_succ_diag_r].
 - change(formed _ D(rename f(shift(G!!j)))(hw dst+S(ht p))).
   unfold shift;rewrite rename_comp. destruct(ih G(ctx_of p)_ D r emb dst j)as [q h].
   exists q;eapply Nat.le_trans;[exact h|apply Nat.add_le_mono_l;pose proof(context_height _ _ _ _ p);lia].
Defined.
Definition select n (G:Ctx nat n)(w:E.wf G)i:formed _ G(G!!i)(hw w+hw w).
Proof.
 assert(emb:thin G G(fun i=>i))by(intro j;apply rename_id).
 pose(out:=into _ G w _ G _ emb w i);rewrite rename_id in out;exact out.
Defined.
Print Assumptions into.
Print Assumptions select.
