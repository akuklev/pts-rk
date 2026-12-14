(** Evaluate the certificate producer twice at the precise open context of
    the emitted example; retain the physical classifiers at both calls. *)
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets CertificateEqualityOperations.
From DirectWitness Require Import Concrete Branch.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
 CertificateEqualityOperations.CertificateEqualityOperations.
Definition U {n} : Term nat n := 𝓤 0.
Definition X {n} : Term nat (S n) := var fzero.
Definition red {n} : Term nat n := app (lam U X) U.
Definition contraction {n} : EqualityCode n := Reduce (Contract U X U).
Definition ctx := ε & Π U X & Π red X.
Definition op : Term nat 2 := var (fsucc fzero).
Definition outer : Term nat 2 := var fzero.
Definition old_arg {n} (G : Ctx nat n) : CertificateFor G red U :=
 application_certificate
   (lambda_certificate (sort_certificate G 0) (variable_certificate (G & U) fzero))
   (sort_certificate G 0).
Definition moved : Answer ctx red U U :=
 {| typed := sort_certificate ctx 0; edge := contraction; signed := conj eq_refl (conj eq_refl eq_refl) |}.
Definition operator_packet : TypedPacket ctx op (Π U X) :=
 {| term_certificate := variable_certificate ctx (fsucc fzero); classifier_rank := 1;
    classifier_certificate := product_certificate (sort_certificate ctx 0)
     (variable_certificate (ctx & U) fzero) |}.
Definition outer_family : CertificateFor (ctx & red) X U :=
 conversion_certificate (variable_certificate (ctx & red) fzero)
   (sort_certificate _ 0) contraction (conj eq_refl (conj eq_refl eq_refl)).
Definition outer_packet : TypedPacket ctx outer (Π red X) :=
 {| term_certificate := variable_certificate ctx fzero; classifier_rank := 1;
    classifier_certificate := product_certificate (old_arg ctx) outer_family |}.
Definition result : Answer ctx (app outer (app op red)) (app outer (app op U)) (app op red) :=
 apply_again operator_packet (old_arg ctx) moved outer_packet.
Example actual_rows :
 check ctx (raw (typed result)) = true /\
 subject (raw (typed result)) = app outer (app op U) /\
 type (raw (typed result)) = app op red /\
 witnessed (edge result) (app outer (app op red)) (app outer (app op U)).
Proof.
 destruct (raw_checked (typed result)) as [H [S T]].
 exact (conj H (conj S (conj T (signed result)))).
Qed.
Example emitted_subject :
 lam (Π U X) (lam (Π red X) (subject (raw (typed result)))) = Branch.spec_new.
Proof. rewrite (proj1 (proj2 actual_rows)); reflexivity. Qed.
Example emitted_type :
 Π (Π U X) (Π (Π red X) (type (raw (typed result)))) = Branch.spec_type.
Proof. rewrite (proj1 (proj2 (proj2 actual_rows))); reflexivity. Qed.
Print Assumptions actual_rows.
Print Assumptions emitted_subject.
Print Assumptions emitted_type.
