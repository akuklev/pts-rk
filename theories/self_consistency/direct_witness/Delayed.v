(** Scoped meaning of the first-order constructors used by Retained. An
    explicit substitution can be nested and decoded at any ambient depth. *)
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
 CertificateEqualityOperations.
From DirectWitness Require Import Concrete Specimen Machine.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
 CertificateEqualityOperations.CertificateEqualityOperations.

Inductive syntax (n:nat) :=
 | universe (r:nat) | variable (i:Fin n)
 | product (A:syntax n) (B:syntax (S n))
 | abstraction (A:syntax n) (t:syntax (S n))
 | application (f u:syntax n) | suspension (B:syntax (S n)) (u:syntax n).
Arguments universe {n}. Arguments variable {n}.
Arguments product {n}. Arguments abstraction {n}.
Arguments application {n}. Arguments suspension {n}.
Fixpoint read {n} (t:syntax n) : Term nat n := match t with
 | universe i=>𝓤 i | variable j=>var j | product A B=>Π (read A) (read B)
 | abstraction A t=>lam (read A) (read t) | application f u=>app (read f) (read u)
 | suspension B u=>subst (read B) (read u) end.
Fixpoint number {n} (i:Fin n) := match i with fzero=>0|fsucc j=>S (number j) end.
Definition unary i x := fork (num i) x.
Definition binary i x y := unary i (fork x y).
Fixpoint encode {n} (t:syntax n) := match t with
 | universe r=>unary 5 (num r) | variable i=>unary 8 (num (number i))
 | product A B=>binary 0 (encode A) (encode B)
 | abstraction A b=>binary 1 (encode A) (encode b)
 | application f u=>binary 2 (encode f) (encode u)
 | suspension B u=>binary 3 (encode B) (encode u) end.
Fixpoint literal {n} (t:Term nat n) : syntax n := match t with
 | 𝓤 r=>universe r | var i=>variable i | Π A B=>product (literal A) (literal B)
 | lam A t=>abstraction (literal A) (literal t) | app f u=>application (literal f) (literal u) end.
Lemma read_literal n (t:Term nat n) : read (literal t) = t.
Proof. induction t; cbn; congruence. Qed.
Definition decode_pair {n} (G:Ctx nat n) (f w T:syntax n) :=
 Answer G (read f) (read w) (read T).
Definition move {n} (G:Ctx nat n) (A:syntax n) (B:syntax (S n)) (f u w:syntax n)
 (op:TypedPacket G (read f) (read (product A B)))
 (old:CertificateFor G (read u) (read A)) (child:decode_pair G u w A) :
 decode_pair G (application f u) (application f w) (suspension B u) :=
 apply_answer op old child.
Definition zero_image {n} (x:syntax n) :
 read (suspension (variable fzero) x) = read x := eq_refl.
Print Assumptions read_literal.
Print Assumptions move.
Print Assumptions zero_image.
