(** On the physical claim array, the arithmetic recognizer agrees in both
    directions with the Gen arm of the original line checker. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
From Hw Require Syntax Theories SyntaxCodec Hilbert BinaryCodec BitAccess ProofCode.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ClosedLine Require Wire Graph.
Import ListNotations.
Local Abbreviation sat := Validation.holds.
Local Abbreviation code := Wire.code.
Local Abbreviation fcode p := (Wire.body p).
Local Abbreviation gen i := (code(Wire.reason i)).
Local Abbreviation lcode a i := (code(SyntaxCodec.enc_line(Wire.line a i))).
Definition digits (d:Hilbert.proof_data Theories.axiom_tag) :=
 map (fun l=>BitAccess.word_code(BinaryCodec.tree_bits(SyntaxCodec.enc_formula(Hilbert.claim l)))) d.
Definition pack D d := N.to_nat(BitAccess.pack_fields D(digits d)).
Definition fits D d := BitAccess.digits_bounded (BitAccess.field_base D)(digits d).
Lemma field D d i p (paid:fits D d) (hit:nth_error(map Hilbert.claim d)i=Some p) :
 N.to_nat(BitAccess.field_at D (N.of_nat(pack D d))i)=fcode p.
Proof.
 unfold pack;rewrite N2Nat.id,BitAccess.field_at_pack by exact paid.
 enough(E:nth_error(digits d)i=Some(BitAccess.word_code(BinaryCodec.tree_bits(SyntaxCodec.enc_formula p))))
 by (rewrite(nth_error_nth _ _ _ E);reflexivity).
 unfold digits. rewrite nth_error_map in hit|-*. destruct(nth_error d i);cbn in *;congruence.
Qed.
Lemma paid_body D d i p (paid:fits D d)(hit:nth_error(map Hilbert.claim d)i=Some p):
 fcode p < 2^D.
Proof.
 rewrite <- (field D d i p paid hit),<-Wire.exponent.
 pose proof(BitAccess.field_at_bound D (N.of_nat(pack D d)) i);unfold BitAccess.field_base in *;lia.
Qed.
Lemma unique_formula p q : fcode p=fcode q -> p=q.
Proof.
 unfold Wire.body,Wire.code,BitAccess.word_code. intro E;apply N2Nat.inj in E.
 injection E as E. apply BinaryCodec.tree_code_injective in E.
 apply (f_equal SyntaxCodec.dec_formula) in E;rewrite !SyntaxCodec.formula_decode_encode in E;congruence.
Qed.
Lemma shape_value v i k p (body:v 3=fcode p) :
 sat v (Graph.shape i k) <->
 k=Wire.width(SyntaxCodec.enc_formula p) /\ v 5=gen i /\
 v 4=fcode(Syntax.All p) /\ v 6=lcode(Syntax.All p)i.
Proof.
 change ((2^k<=v 3 /\ S(v 3)<=2^S k /\ v 5=gen i /\
 v 4+2^k=(code Graph.all_head+2*2^Wire.width Graph.all_head)*2^k+v 3 /\
 v 6+2^Wire.width(Wire.reason i)=(v 4+2*2^S(Wire.width Graph.all_head+k))*
 2^Wire.width(Wire.reason i)+v 5) <-> k=Wire.width(SyntaxCodec.enc_formula p) /\ v 5=gen i /\ v 4=fcode(Syntax.All p) /\ v 6=lcode(Syntax.All p)i).
 split.
 - intros [lo [hi [r [a l]]]].
   assert(K:k=Wire.width(SyntaxCodec.enc_formula p)) by (apply Wire.width_ident;unfold Wire.body in body;lia).
   subst k. split;[reflexivity|]. split;[exact r|].
   pose proof(Wire.fork Graph.all_head (SyntaxCodec.enc_formula p))as A.
   fold (Wire.body (Syntax.All p)) in A.
   assert(C:v 4=fcode(Syntax.All p)) by
    (apply (proj1(Nat.add_cancel_r _ _ (2^Wire.width(SyntaxCodec.enc_formula p))));
     rewrite a,body;exact(eq_sym A)).
   split;[exact C|]. pose proof(Wire.fork (SyntaxCodec.enc_formula(Syntax.All p))(Wire.reason i))as L.
   fold (SyntaxCodec.enc_line(Wire.line(Syntax.All p)i)) in L.
   apply (proj1(Nat.add_cancel_r _ _ (2^Wire.width(Wire.reason i)))).
   rewrite l,C,r,<-Wire.all_width;exact(eq_sym L).
 - intros [-> [-> [-> ->]]]. rewrite body. pose proof(Wire.range(SyntaxCodec.enc_formula p))as rng.
   split;[apply rng|]. split;[apply rng|]. split;[reflexivity|].
   split;[apply Wire.fork|]. rewrite <-Wire.all_width;apply Wire.fork.
Qed.

Definition data (previous:Hilbert.proof_data Theories.axiom_tag) v :=
 exists p,nth_error(map Hilbert.claim previous)(v 2)=Some p /\
 v 3=fcode p /\ v 4=fcode(Syntax.All p) /\ v 5=gen(v 2) /\ v 6=lcode(Syntax.All p)(v 2).

Theorem at_prefix D slots previous v (capacity:length previous<=slots)
 (paid:fits D previous)(array:v 0=pack D previous)(count:v 1=length previous) :
 sat v(Graph.manifest D slots) <-> data previous v.
Proof.
 change ((S(v 2)<=v 1 /\ v 1<=slots /\ sat v(Graph.cases slots(Graph.reference D))) <-> data previous v).
 rewrite Graph.cases_holds. split.
 - intros [lt [_ [j [_ [same [read hit]]]]]].
   change(v 2=j)in same;subst j. apply Graph.digit_at in read.
   destruct(nth_error(map Hilbert.claim previous)(v 2))as[p|]eqn:row.
   2:{ apply nth_error_None in row;rewrite length_map in row;lia. }
   rewrite array,(field _ _ _ _ paid row)in read.
   apply Graph.cases_holds in hit as[k [_ shape]].
   destruct(proj1(shape_value v (v 2) k p read) shape)as[_ [r [c l]]].
   exists p;auto.
 - intros [p [row [read [c [r l]]]]]. pose proof(proj1(nth_error_Some _ _)
     ltac:(rewrite row;discriminate)) as inside. rewrite length_map in inside.
   split;[lia|]. split;[lia|]. exists(v 2);split;[lia|].
   split;[reflexivity|]. split;[apply Graph.digit_at;rewrite array,(field _ _ _ _ paid row);exact read|].
   apply Graph.cases_holds;exists(Wire.width(SyntaxCodec.enc_formula p));split.
   + pose proof(paid_body D previous (v 2)p paid row)as B. pose proof(Wire.range(SyntaxCodec.enc_formula p))as P.
     destruct(Nat.lt_ge_cases (Wire.width(SyntaxCodec.enc_formula p)) D);auto.
     assert(2^D<=2^Wire.width(SyntaxCodec.enc_formula p))by(apply Nat.pow_le_mono_r;lia).
     unfold Wire.body in B;lia.
   + apply(shape_value _ _ _ _ read);auto.
Qed.
Print Assumptions at_prefix.
