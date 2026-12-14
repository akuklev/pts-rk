(** Chronological Hilbert lines expanded into sequent proofs. MP uses one
    implication-left, one identity and one cut on the actual earlier
    implication. Axiom leaves retain the full original axiom line. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec ProofCode.
Import ListNotations.
Local Open Scope nat_scope.
Unset Implicit Arguments.

Fixpoint depth p := match p with
 | Imp a b=>S(Nat.max (depth a)(depth b))
 | Not a | All a=>S(depth a)
 | _=>0 end.
Lemma rank_nodes p : S(depth p)<=formula_size p.
Proof. induction p;cbn [depth formula_size];lia. Qed.

Definition bits t:=length(tree_bits t).
Definition unary op t:=Fork (Atom op) t.
Definition binary op t u:=unary op (Fork t u).
Definition ax_leaf a p:=unary 0 (enc_line(Line p (Ax a))).
Definition identity:=Atom 1.
Definition imp_left:=binary 2.
Definition cut A t u:=unary 3 (Fork (enc_formula A)(Fork t u)).
Definition generalize:=unary 4.

(** Only the rules used by the embedding are needed. The natural index is
    the maximum positive cut rank, with zero reserved for a cut-free tree. *)
Inductive sequent (af:axiom_tag->option formula) : list formula -> formula -> code_tree -> nat -> Prop :=
| axiom a p : af a=Some p -> sequent af [] p (ax_leaf a p) 0
| initial p : sequent af [p] p identity 0
| left_rule a b p t u r s : sequent af [] a t r -> sequent af [b] p u s ->
   sequent af [Imp a b] p (imp_left t u) (Nat.max r s)
| cut_rule a p t u r s : sequent af [] a t r -> sequent af [a] p u s ->
   sequent af [] p (cut a t u) (Nat.max (S(depth a))(Nat.max r s))
| all_rule a t r : sequent af [] a t r -> sequent af [] (All a) (generalize t) r.

Lemma fork_bits t u : bits(Fork t u)=1+bits t+bits u.
Proof. unfold bits;cbn [tree_bits length];rewrite length_app;lia. Qed.
Lemma mp_bits a b t u :
 bits(cut (Imp a b) t (imp_left u identity)) <= bits t + bits u + formula_bit_length(Imp a b) + 32.
Proof. unfold cut,imp_left,binary,unary;rewrite !fork_bits. unfold formula_bit_length;fold(bits(enc_formula(Imp a b))).
 change (bits (Atom 3)) with 5. change (bits (Atom 2)) with 5. change (bits identity) with 3. lia.
Qed.
Lemma line_fits d l : In l d -> bits(enc_line l)<=bits(enc_proof d).
Proof.
 induction d as [|a d ih];[contradiction|]. intros [->|hin];cbn [enc_proof];rewrite fork_bits;[lia|].
 specialize(ih hin);lia.
Qed.
Lemma claim_fits l : formula_bit_length(claim l)<=bits(enc_line l).
Proof. unfold enc_line;rewrite fork_bits;unfold formula_bit_length,bits;lia. Qed.

Section Entry.
Variable af:axiom_tag->option formula.
Variable L:nat.
Definition held h p := formula_bit_length p<=L /\ exists t r, sequent af [] p t r /\
 r<=L /\ bits t + (L+32) <= 2^h*(L+32).

Lemma later h p : held h p -> held(S h)p.
Proof.
 intros [hp [t [r [tree [rfit fit]]]]]. split;[exact hp|]. exists t,r;repeat split;try assumption.
 cbn [Nat.pow];nia.
Qed.

Lemma line_step h prev l (before:Forall (held h) prev)
 (cost:bits(enc_line l)<=L)(valid:check_line af prev l=true): held(S h)(claim l).
Proof.
 split;[exact(Nat.le_trans _ _ _ (claim_fits l) cost)|].
 pose proof (pow2_ge_succ h) as pow.
 destruct l as [target why]. destruct why as [a|i j|i];cbn [claim check_line reason] in *.
 - destruct(af a) as [p|] eqn:ok;[|discriminate]. apply formula_eqb_eq in valid;subst target.
   exists(ax_leaf a p),0;split;[exact(axiom af a p ok)|]. split;[lia|].
   unfold ax_leaf,unary;rewrite fork_bits;change (bits(Atom 0)) with 2.
   cbn [Nat.pow];nia.
 - destruct(nth_error prev i) as [f|] eqn:fi;[|discriminate].
   destruct f as [x y|v x|v x y|v x y z|a b|f|f];try discriminate.
   destruct(nth_error prev j) as [p|] eqn:fj;[|discriminate].
   apply andb_true_iff in valid as [ap eq]. apply formula_eqb_eq in ap,eq;subst p target.
   destruct(@forall_nth_error _ (held h) prev i _ before fi) as [ab [t [r [fn [rf tf]]]]].
   destruct(@forall_nth_error _ (held h) prev j _ before fj) as [_ [u [s [arg [sf uf]]]]].
   eexists; eexists;split.
   + eapply cut_rule;[exact fn|]. eapply left_rule;[exact arg|apply initial].
   + split.
     * pose proof(rank_nodes(Imp a b));pose proof(formula_nodes_le_bits(Imp a b));lia.
     * pose proof(mp_bits a b t u);cbn [Nat.pow];nia.
 - destruct(nth_error prev i) as [p|] eqn:fi;[|discriminate].
   apply formula_eqb_eq in valid;subst target.
   destruct(@forall_nth_error _ (held h) prev i _ before fi) as [_ [t [r [tree [rf fit]]]]].
   exists(generalize t),r;split;[now apply all_rule|]. split;[exact rf|].
   unfold generalize,unary;rewrite fork_bits;change(bits(Atom 4)) with 7.
   cbn [Nat.pow];nia.
Qed.

Lemma lines rest : forall h prev, Forall(held h)prev ->
 Forall(fun l=>bits(enc_line l)<=L)rest -> check_lines af prev rest=true ->
 Forall (held(h+length rest)) (prev++map claim rest).
Proof.
 induction rest as [|l rest ih];intros h prev old small valid.
 - now rewrite Nat.add_0_r,app_nil_r.
 - inversion small as [|? ? fee tail];subst. apply andb_true_iff in valid as [v vs].
   specialize(ih (S h)(prev++[claim l])).
   assert (pre:Forall (held(S h))(prev++[claim l])).
   { apply Forall_app;split;[eapply Forall_impl;[apply later|exact old]|].
     constructor;[eapply line_step;eassumption|constructor]. }
   specialize(ih pre tail vs). rewrite <-app_assoc in ih.
   cbn [map length];replace(h+S(length rest)) with (S h+length rest) by lia. exact ih.
Qed.
End Entry.

Theorem packet af c pkt (decoded:decode_packet_code c=Some pkt)
 (checked:check af (packet_proof pkt)(packet_target pkt)=true):
 exists tree rank, sequent af [] (packet_target pkt) tree rank /\
   rank <= Nat.div2(N.to_nat c) /\
   Pos.to_nat(tree_code tree) < 2 ^ S(N.to_nat c * (N.to_nat c+32)).
Proof.
 apply packet_code_canonical in decoded;subst c. set(d:=packet_proof pkt). set(L:=packet_bit_length pkt).
 assert (all:Forall (fun l=>bits(enc_line l)<=L) d).
 { apply Forall_forall;intros l inside. exact(Nat.le_trans _ _ _ (line_fits d l inside)(packet_proof_bit_bound pkt)). }
 pose proof(lines af L d 0 [] (Forall_nil _) all (check_valid af _ _ checked)) as rows.
 destruct(@forall_nth_error _ (held af L (length d)) (map claim d) (length d-1) _ rows
   (check_last af _ _ checked)) as [_ [tree [r [proof [rank fee]]]]].
 exists tree,r;split;[exact proof|]. set(p:=N.to_nat(encode_packet_code pkt)).
 pose proof(packet_code_twice_bits pkt) as lb;fold p L in lb. split.
 - apply Nat.le_trans with L;[exact rank|].
   rewrite <-Nat.div2_double at 1. apply Nat.div2_le_mono;lia.
 - pose proof(bits_code_bounds(tree_bits tree)) as [_ end_size].
   apply(Nat.lt_le_trans _ _ _ end_size). apply Nat.pow_le_mono_r;[lia|].
   pose proof(proof_length_bound d) as len. pose proof(tree_nodes_le_bits(enc_proof d)).
   pose proof(packet_proof_bit_bound pkt) as cap;fold d L in cap.
   assert(dl:length d<=L) by lia.
   pose proof(Nat.pow_le_mono_r 2 (length d) L ltac:(lia) dl).
   destruct(packet_code_bounds pkt) as [pow _];fold p L in pow.
   fold(bits tree);lia || nia.
Qed.
Lemma quadratic n : 16<=n -> S(n*(n+32))<=2^n.
Proof.
 intros size. replace n with (16+(n-16)) by lia. generalize(n-16);clear n size;intro d.
 induction d as [|d ih].
 - apply (Nat.le_trans _ (2^10));[change (769<=1024);lia|apply Nat.pow_le_mono_r;lia].
 - replace (16+S d) with (S(16+d)) by lia. rewrite Nat.pow_succ_r';nia.
Qed.

(** Reserve two tower edges for converting the original line sequence.
    Both inequalities are on the original binary number. *)
Theorem entry af c pkt (decoded:decode_packet_code c=Some pkt)
 (checked:check af (packet_proof pkt)(packet_target pkt)=true):
 let p:=N.to_nat c in exists tree r, sequent af [] (packet_target pkt) tree r /\
   4*r+2<=4*p /\ Pos.to_nat(tree_code tree)<=2^(2^p).
Proof.
 intros p. destruct(packet af c pkt decoded checked) as (tree & r & seq & rank & code).
 pose proof(packet_code_canonical c decoded) as raw.
 assert (len:4<=packet_bit_length pkt).
 { change (4<=bits(enc_packet pkt)). unfold enc_packet;rewrite fork_bits.
   change (bits(Atom wire_version)) with 3. lia. }
 assert (size:16<=p).
 { unfold p;rewrite raw. destruct(packet_code_bounds pkt) as [lo _].
   exact(Nat.le_trans _ _ _ (Nat.pow_le_mono_r 2 4 _ ltac:(lia) len) lo). }
 exists tree,r;split;[exact seq|]. split.
 - pose proof(Nat.lt_div2 p ltac:(lia)). fold p in rank. lia.
 - apply(Nat.le_trans _ _ _ (Nat.lt_le_incl _ _ code)).
   apply Nat.pow_le_mono_r;[lia|now apply quadratic].
Qed.
Print Assumptions packet.
Print Assumptions entry.
