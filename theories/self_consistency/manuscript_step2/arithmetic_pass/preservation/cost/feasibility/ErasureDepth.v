(** Church fields of an arbitrary processed full product, measured before
    serialization. The fixed spines and binder shifts cost constant depth. *)
From Stdlib Require Import Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From ManuscriptWeakHead Require Import TaggedSyntax PassMachine.
From ManuscriptProjectionFeasibility Require Import PhysicalDepth.
Local Abbreviation h:=term_depth.
Lemma pi n(A:Term nat n)(B:Term nat(S n)):h(Π A B)=2+Nat.max(h A)(h B).
Proof. reflexivity. Qed.
Lemma lam0 n(A:Term nat n)(B:Term nat(S n)):h(lam A B)=2+Nat.max(h A)(h B).
Proof. reflexivity. Qed.
Lemma app0 n(f u:Term nat n):h(app f u)=2+Nat.max(h f)(h u).
Proof. reflexivity. Qed.
Lemma sort0 n i:h(@𝓤 nat n i)=1+depth(StructuralCodes.encode_nat i).
Proof. reflexivity. Qed.
Lemma sh n (t:Term nat n):h(shift t)<=1+h t.
Proof. apply term_shift;intro i;right;reflexivity. Qed.
Lemma constant n:h(@𝓤 nat n dummy)=2. Proof. reflexivity. Qed.
Lemma binder n (t:Term nat(S n)):h(abs t)<=4+h t.
Proof. unfold abs;rewrite lam0,constant;lia. Qed.
Lemma tuple0 n (u v w x y:Term nat n) k:
 h u<=k->h v<=k->h w<=k->h x<=k->h y<=k->h(tuple u v w x y)<=k+14.
Proof. intros hu hv hw hx hy;unfold tuple,abs;rewrite lam0,constant,!app0.
 pose proof(sh _ u);pose proof(sh _ v);pose proof(sh _ w);pose proof(sh _ x);pose proof(sh _ y).
 change(h (@var nat (S n) fzero)) with 1;lia. Qed.
Lemma index0 n i:h(@𝓤 nat n(index i))<=h(@𝓤 nat n i)+3.
Proof. rewrite !sort0;unfold index;pose proof(digit_step i);pose proof(digit_step(S i));pose proof(digit_step(S(S i)));lia. Qed.
Theorem bounded n(t:expr n):h(erase t)<=32*(1+h(full t)).
Proof. induction t;cbn [erase full].
 - unfold universe;pose proof(index0 n n0). eapply Nat.le_trans;[apply(tuple0 _ _ _ _ _ _ (h(@𝓤 nat n n0)+3))|];
 try change (h (@𝓤 nat _ sort_mark)) with 1;try change (h (@𝓤 nat _ (index 0))) with 2;try rewrite constant;lia.
 - unfold pi_code;unfold tags;rewrite pi,!app0.
 pose proof(index0 n n0);pose proof(index0 n n1);pose proof(binder n(erase t2)).
 eapply Nat.le_trans;[apply(tuple0 _ _ _ _ _ _ (Nat.max(h(@𝓤 nat n(index n0)))(Nat.max(h(@𝓤 nat n(index n1)))(Nat.max(h(erase t1))(h(abs(erase t2)))))))|];
 try change (h (@𝓤 nat _ pi_mark)) with 1;try lia.
 all: pose proof(sort0 n (index n0));lia.
 - lia.
 - rewrite lam0;pose proof(binder n(erase t2));lia.
 - rewrite !app0;lia.
Qed.
Print Assumptions bounded.
