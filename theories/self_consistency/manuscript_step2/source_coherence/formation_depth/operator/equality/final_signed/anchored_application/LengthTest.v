(** Two accepted explicit-equality proofs of the same closed judgment. The
    proof with the smaller structural key has the longer binary word. *)
From Stdlib Require Import Arith.PeanoNat List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes ExplicitRuleCodes ExplicitProofChecker ProofBinaryCodec.
Import ListNotations ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker.
Local Abbreviation key:=ArithmeticTreeCodes.encode.
Local Abbreviation bits x:=(length(ProofBinaryCodec.binary x)).
Example small_codes:
 let s:=Pair (Atom NZero)(Pair(Atom NZero)(Atom NZero)) in let r:=Pair(Atom ERefl)(Atom ERefl) in
 key s=1056 /\ key r=1072 /\ bits s=20 /\ bits r=13.
Proof. repeat split;reflexivity. Qed.

Fixpoint height (s:code):=match s with Atom _=>0 |Pair a b=>S(Nat.max(height a)(height b))end.
Fixpoint scale (h:nat):=match h with O=>512|S j=>scale j*scale j end.
Lemma grows G:1<=scale G /\ scale G<=scale(S G).
Proof. induction G;cbn [scale] in *;nia. Qed.
Lemma monotone k j (h:k<=j):scale k<=scale j.
Proof. induction h;[lia|eapply Nat.le_trans;[exact IHh|apply grows]]. Qed.
Lemma upper s:8*(key s+8)<=scale(height s).
Proof.
 induction s as [t|l ih r rec];[destruct t;vm_compute;lia|].
 cbn [ArithmeticTreeCodes.encode height scale];unfold ArithmeticTreeCodes.pair.
 pose(m:=scale(Nat.max(height l)(height r))).
 assert(A:8*(key l+8)<=m)by(eapply Nat.le_trans;[exact ih|apply monotone,Nat.le_max_l]).
 assert(B:8*(key r+8)<=m)by(eapply Nat.le_trans;[exact rec|apply monotone,Nat.le_max_r]).
 change(8*(32+(key l+key r)*(key l+key r)+key l+8)<=m*m).
 assert(H:4*(key l+key r)+64 <=m)by lia.
 pose proof(Nat.mul_le_mono _ _ _ _ H H);nia.
Qed.
Lemma lower s h:S(S h)<=height s->scale h<=key s.
Proof.
 revert h;induction s as [t|l ih r rec];intros h big;[cbn in big;lia|].
 cbn [height] in big;cbn [ArithmeticTreeCodes.encode];unfold ArithmeticTreeCodes.pair.
 destruct h as [|h].
 - cbn [scale];destruct l,r;cbn [height] in big;try lia;
   cbn[ArithmeticTreeCodes.encode];unfold ArithmeticTreeCodes.pair;nia.
 - cbn [scale];destruct(Nat.le_ge_cases(height l)(height r))as [L|R].
   + rewrite Nat.max_r in big by exact L. pose proof(rec h ltac:(lia));nia.
   + rewrite Nat.max_l in big by exact R. pose proof(ih h ltac:(lia));nia.
Qed.
Lemma strict_key l r (deep:S(S(height l))<=height r):key l<key r.
Proof. pose proof(upper l);pose proof(lower r (height l)deep);lia. Qed.
Definition empty:=node REmpty [].
Definition sort0:=node (RSort ε 0)[empty].
Definition same:=node (RReflexivity ε (𝓤 0)(𝓤 0))[sort0].
Definition reverse p:=node (RSymmetry ε (𝓤 0)(𝓤 0)(𝓤 0))[p].
Definition composite:=node (RTransitivity ε (𝓤 0)(𝓤 0)(𝓤 0)(𝓤 0))[same;same].
Definition twice:=reverse(reverse same).
Theorem accepted_inversion:
 check composite=true /\ check twice=true /\ claim composite=claim twice /\
 key composite<key twice /\ bits composite=748 /\ bits twice=608.
Proof. repeat split; try reflexivity; try solve[apply strict_key;vm_compute;lia]; vm_compute;reflexivity.
Qed.
Print Assumptions accepted_inversion.
