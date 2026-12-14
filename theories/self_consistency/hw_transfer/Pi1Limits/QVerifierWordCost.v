(** Conventional re-encoding cost against the bit length of the *old*
    binary trace, independently of any choice of CRT witnesses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import BinaryCodec.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierCode QVerifierDigits
 QVerifierPointers QVerifierExecution.
Import ListNotations.
Unset Implicit Arguments.

Definition power n:=(2^N.of_nat n)%N.
Lemma power_one:power 0=1%N. Proof. reflexivity. Qed.
Lemma power_next n:power(S n)=(2*power n)%N.
Proof. unfold power;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity. Qed.
Lemma power_sum n m:power(n+m)=(power n*power m)%N.
Proof. unfold power;rewrite Nat2N.inj_add,N.pow_add_r;reflexivity. Qed.
Lemma power_grows n m:n<=m -> (power n<=power m)%N.
Proof. intro h;unfold power;apply N.pow_le_mono_r;lia. Qed.
Lemma dominates n:(N.of_nat n<power n)%N.
Proof. induction n;[reflexivity|rewrite power_next,Nat2N.inj_succ;lia]. Qed.
Lemma paired h a b : (a<=power h)%N -> (b<=power h)%N ->
 (QVerifierPrefix.pairing a b<=power(2*h+3))%N.
Proof.
 intros ha hb;replace (2*h+3) with (h+h+3) by lia;rewrite !power_sum.
 change (power 3) with 8%N;unfold QVerifierPrefix.pairing;pose proof(dominates h);nia.
Qed.
Fixpoint weight p := match p with
 | reg _=>1 | digit i=>S i | next a=>S(weight a)
 | pair a b=>2*Nat.max(weight a)(weight b)+3 | tagged i a=>weight a+i+6 end.
Lemma pattern_fee env h p (pos:0<h)(cap:forall i,(env i<=power h)%N):
 (number env p<=power(weight p*h))%N.
Proof.
 induction p as [i|i|p IH|p IH q JH|i p IH];cbn [weight number].
 - replace (1*h) with h by lia;apply cap.
 - eapply N.le_trans;[apply N.lt_le_incl,dominates|apply power_grows;nia].
 - eapply N.le_trans with (power(S(weight p*h)));[rewrite power_next;pose proof(dominates(weight p*h));lia|
    apply power_grows;nia].
 - set(mx:=Nat.max(weight p)(weight q));eapply N.le_trans with (power(2*(mx*h)+3)).
   + apply paired;[eapply N.le_trans;[exact IH|]|eapply N.le_trans;[exact JH|]];
       apply power_grows, Nat.mul_le_mono_r;[apply Nat.le_max_l|apply Nat.le_max_r].
   + apply power_grows;nia.
 - eapply N.le_trans with (power(weight p*h+(i+6))).
   + rewrite power_sum,power_sum;change(power 6) with 64%N.
     pose proof(dominates i);pose proof(dominates(weight p*h));nia.
   + apply power_grows;nia.
Qed.
Definition literal_bounds c := (weight(head c)<=?4096) && (slots c<=?6) && (length(premises c)<=?4).
Lemma finite_cost qp : forallb literal_bounds (if qp:bool then target else source)=true.
Proof. destruct qp;vm_compute;reflexivity. Qed.

Fixpoint list_weight n := match n with O=>1|S k=>2*list_weight k+3 end.
Lemma list_fee h xs (positive:0<h) (bounds:Forall (fun n=>(n<=power h)%N) xs):
 (vector xs<=power(list_weight(length xs)*h))%N.
Proof.
 induction bounds as [|a xs ha bounds IH];[cbn;lia|].
 cbn [length list_weight vector fold_right];set(w:=list_weight(length xs)).
 assert(wh:1<=w) by (unfold w;destruct(length xs);cbn;lia).
 eapply N.le_trans;[apply(paired(w*h));[eapply N.le_trans;[exact ha|apply power_grows;nia]|exact IH]|].
 apply power_grows;nia.
Qed.
Lemma list_weight_mono n m : n<=m -> list_weight n<=list_weight m.
Proof. intro H;induction H;[lia|cbn;lia]. Qed.

Lemma word_positive_size p : (N.pos p<power(tree_nodes(bits p)))%N.
Proof.
 induction p;cbn [bits tree_nodes];try reflexivity;
 rewrite !power_next;change (N.pos (xI p)) with (N.succ_double(N.pos p)) || idtac;
 rewrite ?N.succ_double_spec,?N.double_spec;nia.
Qed.
Lemma arg_fee args a : In a args ->
 (a<=power(tree_nodes(seq word args)))%N.
Proof.
 induction args as [|b args IH];[intros []|intros [->|inside]].
 - eapply N.le_trans with (power(tree_nodes(word a)));[destruct a;[lia|apply N.lt_le_incl,word_positive_size]|].
   apply power_grows;cbn [seq tree_nodes];lia.
 - eapply N.le_trans;[apply IH,inside|apply power_grows;cbn [seq tree_nodes];lia].
Qed.
Definition budget ls:=length(code_bits(pack ls)).
Lemma source_bits ls : length ls<=budget ls /\
 Forall (fun l=>Forall (fun a=>(a<=power(budget ls))%N) (snd l)) ls.
Proof.
 unfold budget;rewrite packet_length;induction ls as [|l ls [lines IH]].
 { split;[cbn;lia|constructor]. }
 change (S(length ls)<=line_cost l+cost ls+2 /\
 Forall (fun r=>Forall (fun a=>(a<=power(line_cost l+cost ls+2))%N) (snd r)) (l::ls)).
 assert (one:0<line_cost l) by (unfold line_cost;lia).
 split;[lia|constructor].
 - apply Forall_forall;intros a member;eapply N.le_trans;[apply arg_fee,member|apply power_grows].
   pose proof(tree_nodes_le_bits (put_line l));unfold line_cost,put_line in *;cbn [tree_nodes] in *;lia.
 - eapply Forall_impl;[|exact IH];intros r small;eapply Forall_impl;[|exact small].
   intros a ha;eapply N.le_trans;[exact ha|apply power_grows;lia].
Qed.
Lemma hit_small prior f p : hit prior f p -> (p<N.of_nat(length prior))%N.
Proof.
 intros ok;assert (index:(N.to_nat p<length(history prior f))%nat) by (apply nth_error_Some;unfold hit in ok;congruence).
 unfold history in index;pose proof(filter_length_le (fun a=>Bool.eqb (is_assertion a)(is_assertion f)) (rev prior)).
 rewrite length_rev in *;lia.
Qed.
Lemma entry_fee qp h es e (ok:legal_entry (if qp:bool then target else source) es e)
 (space:length es<=h)(positive:0<h)
 (args:Forall (fun a=>(a<=power h)%N)(arguments e)):
 (digit_of e<=power((2*4096+8)*h))%N.
Proof.
 destruct ok as [c [whereat [arity [_ [out ptr]]]]].
 pose proof(finite_cost qp) as all.
 apply forallb_forall with (x:=c) in all;[|eapply nth_error_In;exact whereat].
 unfold literal_bounds in all;repeat rewrite andb_true_iff in all;destruct all as [[hw ha] hr].
 apply Nat.leb_le in hw,ha,hr.
 assert (id:(instruction e<length(if qp then target else source))%nat) by (apply nth_error_Some;congruence).
 assert (id_small:(N.of_nat(instruction e)<=power(6*h))%N).
 { eapply N.le_trans with (power 6);[change (power 6) with 64%N;destruct qp;cbn in id;lia|apply power_grows;lia]. }
 assert (ptr_fee:Forall (fun p=>(p<=power h)%N) (references e)).
 { induction ptr;constructor;[pose proof(hit_small _ _ _ H);pose proof(dominates h);lia|exact IHptr]. }
 assert (num:length(references e)<=4).
 { assert (eqn:length(map(actuals(arguments e))(premises c))=length(references e)) by (eapply Forall2_length;exact ptr).
   rewrite length_map in eqn;lia. }
 assert (fa:(vector(arguments e)<=power(253*h))%N).
 { eapply N.le_trans;[apply(list_fee h _ positive args)|apply power_grows,Nat.mul_le_mono_r].
   change (list_weight(length(arguments e))<=list_weight 6);apply list_weight_mono;lia. }
 assert (fp:(vector(references e)<=power(253*h))%N).
 { eapply N.le_trans;[apply(list_fee h _ positive ptr_fee)|apply power_grows,Nat.mul_le_mono_r].
   change (list_weight(length(references e))<=list_weight 6);apply list_weight_mono;lia. }
 assert (payload:(QVerifierPrefix.pairing (vector(arguments e))(vector(references e))<=power(509*h))%N).
 { eapply N.le_trans;[apply(paired(253*h));assumption|apply power_grows;lia]. }
 assert (just:(reason e<=power(1021*h))%N).
 { unfold reason;eapply N.le_trans;[apply(paired(509*h));[eapply N.le_trans;[exact id_small|apply power_grows;lia]|exact payload]|apply power_grows;lia]. }
 assert (claim:(assertion e<=power(4096*h))%N).
 { rewrite out;eapply N.le_trans;[apply(pattern_fee _ h _ positive)|apply power_grows,Nat.mul_le_mono_r,hw].
   intro i;destruct(nth_in_or_default i (arguments e) 0%N) as [inside|default].
   - exact(proj1(Forall_forall _ _)args _ inside).
   - rewrite default;lia. }
 unfold digit_of;eapply N.le_trans;[apply(paired(4096*h));[exact claim|eapply N.le_trans;[exact just|apply power_grows;lia]]|apply power_grows;lia].
Qed.
Lemma charged qp h prior es out (ok:checked (if qp:bool then target else source) prior es out)
 (space:length prior+length es<=h)(pos:0<h)
 (args:Forall (fun e=>Forall (fun a=>(a<=power h)%N)(arguments e)) es):
 Forall (fun e=>(digit_of e<=power((2*4096+8)*h))%N) es.
Proof. induction ok;[constructor|]. inversion args;subst;cbn in space.
 constructor;[eapply entry_fee;eauto;lia|apply IHok;[cbn;lia|assumption]].
Qed.
Lemma radix_fee es h : Forall (fun e=>(digit_of e<=power h)%N) es -> (radix es<=power(S h))%N.
Proof.
 unfold radix;rewrite power_next;intros bounds;pose proof(dominates h).
 assert ((fold_right (fun e d=>N.max(digit_of e)d) 1%N es<=power h)%N).
 { induction bounds;cbn [fold_right];[lia|apply N.max_lub;assumption]. }
 lia.
Qed.
Lemma stream_fee d es h : (d<=power h)%N -> fits d es -> (digits d es<power(S(h*length es)))%N.
Proof.
 intros base ok;induction ok;[cbn [digits length];rewrite Nat.mul_0_r;reflexivity|].
 cbn [digits length];replace (S(h*S(length l))) with (S(h*length l)+h) by lia.
 rewrite power_sum;pose proof(dominates(S(h*length l)));nia.
Qed.

(** A fixed quadratic bit bound, measured on the original binary proof,
    also for arbitrary repeated uses of a premise. *)
Theorem conventional_fee qp ls prior es
 (schedule:map erase es=ls)
 (ok:checked (if qp:bool then target else source) [] es prior):
 (conventional es<=power((8*4096)*S(budget ls)*S(budget ls)))%N.
Proof.
 set(h:=S(budget ls));assert(pos:0<h) by (unfold h;lia).
 destruct(source_bits ls) as [lines inputs].
 assert (size:length es<=budget ls) by (rewrite <-(length_map erase es),schedule;exact lines).
 assert (args:Forall (fun e=>Forall (fun a=>(a<=power h)%N)(arguments e)) es).
 { apply Forall_forall;intros e here. assert(In(erase e)ls) by (rewrite <-schedule;apply in_map,here).
   pose proof(proj1(Forall_forall _ _)inputs _ H) as cells.
   eapply Forall_impl;[|exact cells];intros a ha;eapply N.le_trans;[exact ha|apply power_grows;unfold h;lia]. }
 pose proof(charged qp h [] es prior ok ltac:(cbn;unfold h;lia) pos args) as all.
 set(rows:=proof_rows es).
 assert (short:length rows<=length es) by (unfold rows,proof_rows;apply filter_length_le).
 assert (all_rows:Forall (fun e=>(digit_of e<=power((2*4096+8)*h))%N) rows).
 { apply Forall_forall;intros e here;apply(proj1(Forall_forall _ _)all);apply filter_In in here;tauto. }
 pose proof(radix_fee rows _ all_rows) as radix_fit.
 pose proof(stream_fee (radix rows) rows _ radix_fit (proj1(radix_fits rows))) as stream.
 set(t:=S((2*4096+8)*h)). set(top:=S(t*h)).
 unfold conventional,packed;fold rows;eapply N.le_trans;[apply(paired top)|].
 - eapply N.le_trans;[exact radix_fit|apply power_grows;unfold top,t;nia].
 - eapply N.le_trans;[apply N.lt_le_incl,stream|apply power_grows;unfold top,t,h in *;nia].
 - apply power_grows;unfold top,t;nia.
Qed.
Print Assumptions conventional_fee.
Print Assumptions pattern_fee.
Print Assumptions source_bits.
