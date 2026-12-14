(** Recover the source cell from the very binary word supplied to the
    classifier. Ground specialization also runs this total program on bad
    words; acceptance is still decided by the original bounded trace. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec.
From DirectWitness Require Import Machine.
From DirectBinder Require Import Cursor.
From DirectBinary Require Import Dictionary Unpack.
Import ListNotations.
Module BC := ProofBinaryCodec.ProofBinaryCodec.
Definition bitcell b := num(encode_bool b).
Definition bits := sequence bitcell.
Lemma packed_digits xs : forall tail,digits_pos(BC.pack xs) tail=true::rev_append xs tail.
Proof. induction xs as [|b xs IH]; intro; [reflexivity|destruct b;apply IH]. Qed.
Lemma original c : number (BC.encode c)=bits(true::rev(BC.binary c)).
Proof. unfold number,digits,BC.encode. rewrite N2Nat.id,packed_digits,rev_append_rev,app_nil_r;reflexivity. Qed.
(* In the internal cursor both zero and one carry a presence marker, so
   lookahead inspects one bounded cell even at a leading zero bit. *)
Definition stream := sequence (fun b=>fork tip(bitcell b)).
Definition choose bit yes no := loop bit Id no (Then param yes).
Lemma choose_ok bit yes no input b : run bit input=bitcell b ->
 run (choose bit yes no)input=run(if b then yes else no)input.
Proof. intro H. unfold choose. rewrite (execute _ _ _ _ _ _ H);destruct b;reflexivity. Qed.
Local Ltac branch b := match goal with |- context[run (choose ?test ?yes ?no) ?x] =>
 rewrite (choose_ok test yes no x b eq_refl) end.
Fixpoint literal t := match t with tip=>Nil|fork s t=>Both(literal s)(literal t)end.
Lemma literal_ok t x : run(literal t)x=t.
Proof. induction t; cbn [literal run]; congruence. Qed.
Definition atom_value bs :=
 match bs with [a;b;c;d;e]=>match BC.read_tag a b c d e with Some t=>Cursor.raw(Atom t)|None=>tip end
 | _=>tip end.
Fixpoint lut depth prefix := match depth with 0=>literal(atom_value(rev prefix)) | S k=>
 choose (Then Head Tail) (Then Tail(lut k(true::prefix)))(Then Tail(lut k(false::prefix))) end.
Lemma lut_ok bs : forall pre rest, run(lut(length bs)pre)(stream(bs++rest))=atom_value(rev pre++bs).
Proof. induction bs; intros; cbn [length lut]; [rewrite app_nil_r;apply literal_ok|].
 branch a; destruct a; cbn [run stream sequence app right];
 rewrite IHbs; cbn [rev]; rewrite <-app_assoc; reflexivity.
Qed.
Fixpoint skip n := match n with 0=>Id|S k=>Then Tail(skip k) end.
Lemma skip_ok bs rest : run(skip(length bs))(stream(bs++rest))=stream rest.
Proof. induction bs; [reflexivity|apply IHbs]. Qed.
Definition pairmark := fork (num 1) tip.
Definition atommark v := fork tip v.
Definition keep_pair := Both (Then Head Tail)(Both(literal pairmark)Tail).
Definition keep_atom := Both (Then Head(Then Tail(skip 5)))
 (Both (Both Nil (Then Head(Then Tail(lut 5 [])))) Tail).
Definition take := choose (nonzero (Then Head Head)) (choose (Then Head(Then Head Tail))keep_pair keep_atom) Id.
Definition state (st:list bool*list tree) := fork(stream(fst st))(sequence (fun x=>x)(snd st)).
Lemma take_pair xs s : run take(state(true::xs,s))=state(xs,pairmark::s).
Proof. unfold take; branch true; branch true.
 unfold keep_pair; cbn [run]; rewrite literal_ok;reflexivity. Qed.
Lemma take_atom t xs s : run take(state(false::(BC.tag_bits t++xs),s))=
 state(xs,atommark(Cursor.raw(Atom t))::s).
Proof.
 unfold take; branch true; branch false.
 unfold keep_atom; cbn [run].
 change (fork (run(skip 5)(stream(BC.tag_bits t++xs)))
 (fork(atommark(run(lut 5 [])(stream(BC.tag_bits t++xs))))(sequence (fun x=>x)s))=state(xs,atommark(Cursor.raw(Atom t))::s)).
 rewrite <-(BC.tag_bits_length t),skip_ok,lut_ok. destruct t;reflexivity.
Qed.
Lemma finished s : run take(state([],s))=state([],s).
Proof. unfold take; branch false; reflexivity. Qed.
Fixpoint tokens c rest := match c with Atom t=>atommark(Cursor.raw(Atom t))::rest
 | Pair a b=>tokens b(tokens a(pairmark::rest))end.
Fixpoint nodes c := match c with Atom _=>1|Pair a b=>S(nodes a+nodes b)end.
Lemma tokenize c : forall xs s, Nat.iter (nodes c)(run take)(state(BC.binary c++xs,s))=
 state(xs,tokens c s).
Proof.
 induction c; intros; cbn [nodes tokens BC.binary].
 - apply take_atom.
 - cbn [app]; rewrite Nat.iter_succ_r,take_pair,<-app_assoc,Nat.add_comm,Nat.iter_add,IHc1,IHc2. reflexivity.
Qed.
Definition reduce := choose (Then Head Head)
 (Both (Both (Then Tail Head)(Then Tail(Then Tail Head))) (Then Tail(Then Tail Tail)))
 (Both (Then Head Tail) Tail).
Definition pop (s:list tree) := match s with []=>[]|_::xs=>xs end.
Definition merge (s:list tree) t :=
 if Nat.eqb (count(left t)) 0 then right t::s
 else fork(hd tip s)(hd tip(pop s))::pop(pop s).
Lemma reduces t s : run reduce(fork t(sequence (fun x=>x)s))=sequence (fun x=>x)(merge s t).
Proof.
 unfold reduce,merge,choose,loop; destruct t as [|[|a b] v]; destruct s as [|x [|y ys]];reflexivity.
Qed.
Lemma rebuild c : forall rest s,fold_left merge (tokens c rest) s=
 fold_left merge rest(Cursor.raw c::s).
Proof. induction c; intros; cbn [tokens];[reflexivity|now rewrite IHc2,IHc1]. Qed.
Definition tokenize_all := Then (Both Id (Both Id Nil))(Loop Id (Then prev take)).
Lemma bitcount bs : count(stream bs)=length bs.
Proof. induction bs;cbn [stream sequence count length];congruence. Qed.
Lemma full_tokens c : run tokenize_all(stream(BC.binary c))=state([],tokens c []).
Proof.
 unfold tokenize_all;cbn [run left right prev].
 change (iterate (state(BC.binary c,[]))(fun _ x=>run take x)(stream(BC.binary c))=state([],tokens c [])).
 rewrite iterate_const,bitcount.
 assert (L:nodes c<=length(BC.binary c)).
 { induction c; cbn [nodes BC.binary length];[rewrite BC.tag_bits_length|rewrite length_app];lia. }
 set (fuel:=length(BC.binary c)) in *.
 assert (F:fuel=(fuel-nodes c)+nodes c) by lia.
 generalize dependent fuel. intros fuel L F. rewrite F,Nat.iter_add.
 pose proof (tokenize c [] []) as H; rewrite app_nil_r in H;rewrite H.
 clear F L. induction (fuel-nodes c);[reflexivity|rewrite Nat.iter_succ_r,finished;assumption].
Qed.
Definition reverse_bits := Then (Both Tail Nil)(each(Both (succ Head) Tail)).
Definition parser := Then reverse_bits (Then tokenize_all
 (Then (Both Tail Nil)(Then(each reduce)Head))).
Theorem parse_encoded c : run parser(number(BC.encode c))=Cursor.raw c.
Proof.
 rewrite original; unfold parser,reverse_bits;cbn [run left right bits sequence].
 change (run (Then tokenize_all (Then(Both Tail Nil)(Then(each reduce)Head)))
 (run(each(Both (succ Head) Tail))(fork(bits(rev(BC.binary c)) )(stream [])))=Cursor.raw c).
 rewrite (each_ok bool _ bitcell (Both (succ Head) Tail)(fun s x=>x::s) stream (fun _ _=>eq_refl)).
 change (run (Then tokenize_all (Then(Both Tail Nil)(Then(each reduce)Head))) (stream(rev_append(rev(BC.binary c))[]))=Cursor.raw c).
 rewrite rev_append_rev,app_nil_r,rev_involutive;cbn [run];rewrite full_tokens.
 change (left(run(each reduce)(fork(sequence (fun x=>x)(tokens c []))(sequence (fun x=>x)[])))=Cursor.raw c).
 rewrite (each_ok _ _ _ reduce merge _ (fun t s=>reduces t s)),rebuild;reflexivity.
Qed.
Theorem parse_selected p c : BC.decode p=Some c -> run parser(number p)=Cursor.raw c.
Proof. intro H; rewrite <- (BC.decode_exact p c H);apply parse_encoded. Qed.
Print Assumptions parse_selected.
