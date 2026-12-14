(** Width of the arithmetic proof key, including every variable index and
    the complete signed evidence of each conversion. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateMassEncoding
 CertificateSerialization PositiveNormalizationSyntaxBounds ArithmeticTreeCodes ReadbackTreeCodeEnvelope.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation PassMachine.
From ManuscriptElaborationCost Require Import Weight TaggedPrice.
From ManuscriptPricedSubstitution Require Import Certificate Serialization.

Lemma full_span n (s:expr n) : Weight.term (full s)<=span s.
Proof. induction s;cbn [span full tags Weight.term];lia. Qed.

Definition unit R := 32*(2*R+2).
Lemma wire_size n (s:expr n) R : n+span s<=R ->
 code_size (wire s)<=unit R * span s.
Proof.
 intros room;destruct (term_encoding _ (full s)) as [N M];pose proof(full_span _ s).
 pose proof(CertificateMassEncoding.term_code_cap _ (full s) R R ltac:(lia) ltac:(lia)).
 unfold wire,unit;nia.
Qed.
Lemma equality_size n s t (e:@equation n s t) R : n+cost e<=R ->
 code_size (encode_equality (proj1_sig e))<=unit R*cost e.
Proof.
 unfold cost;intro room;destruct(code_encoding _ (proj1_sig e)) as [N M].
 pose proof(CertificateMassEncoding.equality_code_cap _ (proj1_sig e) R R ltac:(lia) ltac:(lia)).
 unfold unit;nia.
Qed.
Lemma index_bound n (i:Fin n): fin_number i<=n.
Proof. induction i;cbn [fin_number];lia. Qed.

Ltac price_wires R :=
 repeat match goal with
 | |- context[code_size (wire ?s)] =>
    let bound:=fresh "price" in let x:=fresh "w" in let eqx:=fresh "size" in
    pose proof(wire_size _ s R ltac:(lia)) as bound;
    remember (code_size (wire s)) as x eqn:eqx in bound |- *
 end.
Lemma grade_size R a : code_size (encode_nat a)<=unit R*a+1.
Proof.
 pose proof (PositiveNormalizationSyntaxBounds.nat_code_value_bound a).
 assert (2*a<=unit R*a) by (apply Nat.mul_le_mono_r;unfold unit;lia).
 lia.
Qed.
Ltac price_grades R :=
 repeat match goal with
 | |- context[code_size (encode_nat ?r)] =>
    let bound:=fresh "price" in let x:=fresh "w" in let eqx:=fresh "size" in
    pose proof(grade_size R r) as bound;
    remember (code_size (encode_nat r)) as x eqn:eqx in bound |- *
 end.

Theorem depth_size n G s T g (p:@judgment n G s T g) :
 forall R, n+mass p<=R -> code_size (written p)<=unit R*mass p.
Proof.
 induction p;intros R room;cbn [mass] in room |- *;
 cbn [written node fold_right code_size].
 1: { pose proof (index_bound _ i);pose proof (PositiveNormalizationSyntaxBounds.nat_code_value_bound (fin_number i)).
   unfold unit;lia. }
 all: try specialize(IHp R ltac:(lia));try specialize(IHp1 R ltac:(lia));try specialize(IHp2 R ltac:(lia)).
 all: try match goal with c:conv _ _ |- _ => pose proof(equality_size _ _ _ c R ltac:(lia)) end.
 all: price_wires R;price_grades R.
 all: assert (1<=unit R) by (unfold unit;lia).
 all: rewrite !Nat.mul_add_distr_l;lia.
Qed.
Definition limit n m := ReadbackTreeCodeEnvelope.envelope (unit(n+m)*m).
Theorem key_size n G s T g (p:@judgment n G s T g) m : mass p<=m ->
 ArithmeticTreeCodes.encode(written p)<limit n m.
Proof.
 intro bound;unfold limit;apply ReadbackTreeCodeEnvelope.tree_bound.
 eapply Nat.le_trans;[apply (depth_size _ _ _ _ _ p (n+m));lia|];apply Nat.mul_le_mono_l;exact bound.
Qed.
Print Assumptions key_size.
