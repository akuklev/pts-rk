(** Hw v1 words retain their leading-one sentinel. The exponent in a fork
    is the payload length of the child, excluding that sentinel. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
From Hw Require Syntax Theories Hilbert BinaryCodec SyntaxCodec ProofCode BitAccess.
Import ListNotations.
Module B := BinaryCodec.
Module C := SyntaxCodec.
Module H := Hilbert.

Definition code t := N.to_nat (BitAccess.word_code (B.tree_bits t)).
Definition width t := length (B.tree_bits t).
Definition body p := code (C.enc_formula p).
Definition reason i := C.enc_justification (H.Gen i).
Definition line claim i := @H.Line Theories.axiom_tag claim (H.Gen i).

Lemma exponent k : N.to_nat (BitAccess.pow2 k)=2^k.
Proof. unfold BitAccess.pow2;rewrite N2Nat.inj_pow,Nat2N.id;reflexivity. Qed.

Local Lemma append_equation l r :
 (BitAccess.word_code(l++r)+BitAccess.pow2(length r) =
 BitAccess.word_code l * BitAccess.pow2(length r)+BitAccess.word_code r)%N.
Proof.
 induction r using rev_ind.
 - rewrite app_nil_r. change (BitAccess.word_code l + 1 = BitAccess.word_code l * 1 + 1)%N. ring.
 - rewrite app_assoc,!BitAccess.word_code_snoc,length_app.
   cbn [length];rewrite Nat.add_1_r. unfold BitAccess.pow2 in *. rewrite Nat2N.inj_succ,N.pow_succ_r'. nia.
Qed.
Local Lemma start_true r : BitAccess.word_code(true::r) =
 (BitAccess.word_code r + 2 * BitAccess.pow2(length r))%N.
Proof.
 pose proof(append_equation [true] r)as eqn.
 change (BitAccess.word_code(true::r)+BitAccess.pow2(length r) =
 3*BitAccess.pow2(length r)+BitAccess.word_code r)%N in eqn. lia.
Qed.
Theorem fork a b :
 code (B.Fork a b) + 2^width b =
 (code a + 2 * 2^width a) * 2^width b + code b.
Proof.
 pose proof (append_equation (true::B.tree_bits a) (B.tree_bits b)) as E.
 rewrite start_true in E.
 apply (f_equal N.to_nat) in E. repeat rewrite ?N2Nat.inj_add,?N2Nat.inj_mul,?exponent in E.
 exact E.
Qed.

Lemma range t : 2^width t <= code t < 2^(S(width t)).
Proof. apply B.bits_code_bounds. Qed.

Lemma width_ident t k : 2^k <= code t < 2^(S k) -> k=width t.
Proof.
 pose proof(range t). intro r;destruct(Nat.lt_trichotomy k(width t)) as [L|[E|L]];auto.
 - assert(2^S k<=2^width t) by(apply Nat.pow_le_mono_r;lia). lia.
 - assert(2^S(width t)<=2^k) by(apply Nat.pow_le_mono_r;lia). lia.
Qed.

Lemma all_width p : width(C.enc_formula(Syntax.All p)) =
 S(width(B.Atom 6)+width(C.enc_formula p)).
Proof. unfold width;cbn [C.enc_formula B.tree_bits length];now rewrite length_app. Qed.

Theorem packet_word T target d : N.to_nat(ProofCode.encode_packet_code(ProofCode.Packet T target d)) =
 code(ProofCode.enc_packet(ProofCode.Packet T target d)).
Proof. reflexivity. Qed.

(** The selected line occurs at the actual chronological position, even when
    there are later lines and the packet target differs from its claim. *)
Fixpoint history_bits (d:H.proof_data Theories.axiom_tag) : list bool :=
 match d with []=>[] | l::rest=>true::(B.tree_bits(C.enc_line l)++history_bits rest) end.
Lemma proof_middle d l tail :
 B.tree_bits(C.enc_proof(d++l::tail)) =
 history_bits d ++ true::(B.tree_bits(C.enc_line l)++B.tree_bits(C.enc_proof tail)).
Proof. induction d as [|a d IH];[reflexivity|]. cbn [app C.enc_proof B.tree_bits history_bits].
 rewrite IH,app_assoc;reflexivity. Qed.
Definition header T target :=
 true::(B.tree_bits(B.Atom ProofCode.wire_version)++
 true::(B.tree_bits(C.enc_theory T)++true::B.tree_bits(C.enc_formula target))).
Theorem packet_position T target d l tail :
 ProofCode.encode_packet_bits (ProofCode.Packet T target (d++l::tail)) =
 header T target ++ (history_bits d ++ true::(B.tree_bits(C.enc_line l)++B.tree_bits(C.enc_proof tail))).
Proof.
 unfold ProofCode.encode_packet_bits,ProofCode.enc_packet,header.
 cbn [ProofCode.packet_theory ProofCode.packet_target ProofCode.packet_proof B.tree_bits app].
 rewrite proof_middle;repeat (rewrite <-app_assoc;cbn [app]);reflexivity.
Qed.
Print Assumptions fork.
Print Assumptions packet_position.
