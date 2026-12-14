(** A total binary proof-code translator. All register values use their
    binary digits. The bit bound counts the sentinel-free payload of Hw's
    self-delimiting tree codec; the prefix contributes one fixed constant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat PArith.PArith NArith.NArith Bool.Bool Lia.
From Hw Require Import BinaryCodec.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierSplice.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Fixpoint bits (p:positive) := match p with xH=>Atom 1
 | xO q=>Fork (Atom 0)(bits q) | xI q=>Fork (Atom 1)(bits q) end.
Fixpoint read_bits t := match t with Atom 1=>Some xH
 | Fork (Atom 0) r=>option_map xO (read_bits r)
 | Fork (Atom 1) r=>option_map xI (read_bits r) | _=>None end.
Definition word (n:N):=match n with N0=>Atom 0 | Npos p=>bits p end.
Definition read_word t := match t with Atom 0=>Some N0 | _=>option_map Npos (read_bits t) end.
Lemma bits_ok p:read_bits(bits p)=Some p.
Proof. induction p;cbn;rewrite ?IHp;reflexivity. Qed.
Lemma bits_sound t p:read_bits t=Some p -> bits p=t.
Proof.
 revert p;induction t as [n|l IH r IR];intro p.
 - destruct n as [|[|n]];cbn;try discriminate;intros eqn;inversion eqn;reflexivity.
 - destruct l as [[|[|n]]|l u];cbn;try discriminate;
   destruct(read_bits r) as [q|] eqn:rr;cbn;try discriminate;
   intro eqn;injection eqn as eqn;subst p;cbn;rewrite(IR q eq_refl);reflexivity.
Qed.
Lemma word_ok n:read_word(word n)=Some n.
Proof. destruct n as [|[p|p|]];cbn;rewrite ?bits_ok;reflexivity. Qed.
Lemma word_sound t n:read_word t=Some n -> word n=t.
Proof.
 destruct t as [[|a]|l r];[intros eqn;inversion eqn;reflexivity| |].
 - change (option_map Npos (read_bits (Atom (S a)))=Some n -> word n=Atom(S a)).
   destruct(read_bits (Atom(S a))) as [p|] eqn:rr;cbn;[|discriminate].
   intro e;injection e as e;subst n;apply bits_sound,rr.
 - change (option_map Npos (read_bits (Fork l r))=Some n -> word n=Fork l r).
   destruct(read_bits (Fork l r)) as [p|] eqn:rr;cbn;[|discriminate].
   intro e;injection e as e;subst n;apply bits_sound,rr.
Qed.

Fixpoint seq {X} (put:X->code_tree) xs := match xs with []=>Atom 0
 | x::rest=>Fork (put x)(seq put rest) end.
Fixpoint parse {X} (get:code_tree->option X) t := match t with
 | Atom 0=>Some [] | Fork l r=>match get l,parse get r with
    Some x,Some xs=>Some(x::xs)|_,_=>None end | _=>None end.
Lemma seq_ok X put get (ok:forall x:X,get(put x)=Some x) xs:parse get(seq put xs)=Some xs.
Proof. induction xs;cbn;rewrite ?ok,?IHxs;reflexivity. Qed.
Lemma seq_sound X put get (sound:forall t (x:X),get t=Some x->put x=t) t xs:
 parse get t=Some xs -> seq put xs=t.
Proof. revert xs;induction t as [[|n]|a IA b IB];intros xs;cbn;try discriminate.
 - intro eqn;inversion eqn;reflexivity.
 - destruct(get a) as [x|] eqn:ea;[|discriminate].
   destruct(parse get b) as [ys|] eqn:eb;[|discriminate].
   intro eqn;injection eqn as eqn;subst xs;cbn;rewrite(sound a x ea),(IB ys eq_refl);reflexivity.
Qed.
Definition put_line (l:line):=Fork(Atom(fst l))(seq word (snd l)).
Definition get_line t:=match t with Fork (Atom i) xs=>option_map (fun args=>(i,args)) (parse read_word xs)
 | _=>None end.
Lemma line_ok l:get_line(put_line l)=Some l.
Proof. destruct l as [i args];cbn [put_line get_line fst snd];rewrite(seq_ok _ _ _ word_ok);reflexivity. Qed.
Lemma line_sound t l:get_line t=Some l -> put_line l=t.
Proof. destruct t as [n|[i|a b] args];try discriminate;cbn [get_line].
 destruct(parse read_word args) as [xs|] eqn:read;cbn;[|discriminate].
 intro eqn;injection eqn as eqn;subst l;unfold put_line;cbn [fst snd];rewrite(seq_sound _ _ _ word_sound _ _ read);reflexivity.
Qed.
Definition pack xs:=tree_code(seq put_line xs).
Definition unpack p:=match decode_code p with Some t=>parse get_line t|None=>None end.
Lemma roundtrip xs:unpack(pack xs)=Some xs.
Proof. unfold unpack,pack;rewrite tree_code_roundtrip;apply seq_ok,line_ok. Qed.
Lemma canonical p xs:unpack p=Some xs -> p=pack xs.
Proof. unfold unpack;destruct(decode_code p) as [t|] eqn:ok;[|discriminate].
 intro read;unfold pack;rewrite(seq_sound line put_line get_line line_sound t xs read);apply tree_code_decode_sound,ok. Qed.

Definition verify rules p goal:=match unpack p with
 Some xs=>accepted rules [] xs goal|None=>false end.
Definition compile p:=match unpack p with Some xs=>Some(pack(translate xs))|None=>None end.
Definition line_cost l:=S(length(tree_bits(put_line l))).
Definition cost xs:=fold_right (fun l n=>line_cost l+n) 0 xs.
Definition factor:=S(cost prefix).
Lemma cost_app xs ys:cost(xs++ys)=cost xs+cost ys.
Proof. induction xs;[reflexivity|]. change (line_cost a+cost(xs++ys)=(line_cost a+cost xs)+cost ys). rewrite IHxs;lia. Qed.
Lemma packet_length xs:length(code_bits(pack xs))=cost xs+2.
Proof.
 unfold pack,tree_code;rewrite code_bits_bits_code.
 induction xs;[reflexivity|]. cbn [seq cost fold_right tree_bits length];rewrite length_app,IHxs.
 change (S(length(tree_bits(put_line a)) + (cost xs+2)) =
   (S(length(tree_bits(put_line a)))+cost xs)+2). lia.
Qed.
Lemma cost_translate xs:cost(translate xs)<=factor*cost xs.
Proof.
 induction xs as [|l xs IH];[change(0<=factor*0);lia|].
 change (cost(replacement l++translate xs)<=factor*(line_cost l+cost xs)).
 rewrite cost_app,Nat.mul_add_distr_l. apply Nat.add_le_mono;[|exact IH].
 unfold replacement;destruct(fst l <? length common).
 - change (line_cost l+0 <= S(cost prefix)*line_cost l);nia.
 - change (cost prefix<=S(cost prefix)*S(length(tree_bits(put_line l))));nia.
Qed.
Theorem proof_code_translation p goal : verify source p goal=true ->
 exists q,compile p=Some q /\ verify target q goal=true /\
 length(code_bits q)<=factor*length(code_bits p).
Proof.
 unfold verify,compile;destruct(unpack p) as [xs|] eqn:decoded;[|discriminate].
 intro yes;exists(pack(translate xs));split;[reflexivity|]. rewrite roundtrip;split;[apply proof_translation,yes|].
 rewrite(canonical _ _ decoded),!packet_length,Nat.mul_add_distr_l.
 apply Nat.add_le_mono;[apply cost_translate|unfold factor;lia].
Qed.
Print Assumptions roundtrip.
Print Assumptions proof_code_translation.
