(** A cut certificate includes the Hw encoding of its cut formula.  The
    output checker has no cut instruction. Both read the same end-sequent. *)
From Stdlib Require Import Arith.PeanoNat PArith.PArith Bool.Bool Lists.List Lia.
From Hw Require Import Syntax BinaryCodec SyntaxCodec.
From Pi1Limits Require RankExpansion GroundTableau.
Import ListNotations GroundTableau.
Unset Implicit Arguments.

Inductive derivation :=
 | Close | Advance (child:derivation) | Split (left right:derivation)
 | Cut (formula:formula) (left right:derivation).

Fixpoint parse t :=
 match t with
 | Atom 0=>Some Close
 | Fork (Atom 0) a=>option_map Advance (parse a)
 | Fork (Fork (Atom 1) a) b=>
     match parse a,parse b with Some p,Some q=>Some(Split p q) | _,_=>None end
 | Fork (Fork (Atom 2) f) (Fork a b)=>
     match dec_formula f,parse a,parse b with
     | Some c,Some p,Some q=>Some(Cut c p q) | _,_,_=>None end
 | _=>None end.

Definition assume s b a:=State (positive s) (negative s) ((b,a)::pending s).
Fixpoint check proof s :=
 match proof with
 | Close=>match next s with Done=>clash s | _=>false end
 | Advance child=>match next s with One t=>check child t | _=>false end
 | Split a b=>match next s with Both l r=>check a l && check b r | _=>false end
 | Cut a p q=>check p (assume s true a) && check q (assume s false a)
 end.

Lemma assume_spec v s b a : holds v (assume s b a) <-> eval v a=b /\ holds v s.
Proof. unfold assume,holds;cbn [positive negative pending];rewrite Forall_cons_iff;cbn;tauto. Qed.

Theorem sound proof : forall s,check proof s=true -> valid s.
Proof.
 induction proof as [|c ih|l il r ir|a l il r ir];intros s ok;cbn [check] in ok.
 - destruct(next s) eqn:step;[now apply(proj1(closed s step))|discriminate|discriminate].
 - destruct(next s) as [|t|] eqn:step;try discriminate.
   intros v sat;apply(ih t ok v);apply (proj1(local_semantics v s)) in sat;now rewrite step in sat.
 - destruct(next s) as [|t|u w] eqn:step;try discriminate. apply andb_true_iff in ok as [yes no].
   intros v sat;apply(proj1(local_semantics v s)) in sat;rewrite step in sat.
   destruct sat as [leftSat|rightSat];[exact(il u yes v leftSat)|exact(ir w no v rightSat)].
 - apply andb_true_iff in ok as [yes no];intros v sat;destruct(eval v a) eqn:value.
   + apply(il _ yes v),(proj2(assume_spec v s true a));auto.
   + apply(ir _ no v),(proj2(assume_spec v s false a));auto.
Qed.

Fixpoint encode_work (xs:list signed):code_tree :=
 match xs with []=>Atom 0 | (b,a)::rest=>Fork(Fork(Atom(if b then 1 else 0))(enc_formula a))(encode_work rest) end.
Fixpoint read_work t : option(list signed) :=
 match t with
 | Atom 0=>Some []
 | Fork(Fork(Atom b) a) rest=>
     match b,dec_formula a,read_work rest with
     | 0,Some f,Some xs=>Some((false,f)::xs)
     | 1,Some f,Some xs=>Some((true,f)::xs)
     | _,_,_=>None end
 | _=>None end.
Lemma read_back xs : read_work(encode_work xs)=Some xs.
Proof. induction xs as [|[b a] xs ih];[reflexivity|destruct b;cbn;now rewrite formula_decode_encode,ih]. Qed.

Lemma decoded_cost a : forall t,dec_formula t=Some a -> nodes a<=tree_nodes t.
Proof.
 induction a;intros encoded parsed;try solve[destruct encoded;cbn [nodes tree_nodes];lia].
 all: destruct encoded as [|[tag|] raw];try discriminate;
   destruct tag as [|[|[|[|[|[|[|tag]]]]]]];cbn [dec_formula] in parsed;
   repeat match type of parsed with
   | context[match ?t with Fork _ _=>_ | _=>_ end]=> destruct t
   | context[match ?d with Some _=>_ | _=>_ end]=> destruct d eqn:?
   end;inversion parsed;subst;cbn [nodes tree_nodes];
   repeat match goal with
    | H:forall t,dec_formula t=Some ?a -> _, E:dec_formula ?t=Some ?a |- _=>specialize(H t E)
   end;lia.
Qed.
Lemma read_cost t xs : read_work t=Some xs -> work(State [] [] xs)<=tree_nodes t.
Proof.
 revert xs;induction t as [i|head ih rest tail];intros xs decoded.
 - destruct i;inversion decoded;cbn;lia.
 - destruct head as [|label body];[discriminate|]. destruct label as [b|];[|discriminate].
   destruct b as [|[|b]];cbn [read_work] in decoded;try discriminate;
   destruct(dec_formula body) as [a|] eqn:fa;try discriminate;
   destruct(read_work rest) as [ys|] eqn:back;inversion decoded;subst.
   all: specialize(tail ys eq_refl);pose proof(decoded_cost a body fa) as cost;
        cbn [work pending snd fold_right tree_nodes] in *;lia.
Qed.

Definition initial xs:=State [] [] xs.
Definition normalize (p:BinNums.positive) : option BinNums.positive :=
 match decode_code p with
 | Some(Fork header proof)=>
    match read_work header,parse proof with
    | Some xs,Some d=>let s:=initial xs in
        if check d s then Some(tree_code(build(work s)s)) else None
    | _,_=>None end
 | _=>None end.
Definition replay (header:code_tree)(out:BinNums.positive) :=
 match read_work header,decode_code out with
 | Some xs,Some t=>verify t (initial xs) | _,_=>false end.

Theorem eliminate p header certificate xs d
 (packet:decode_code p=Some(Fork header certificate))
 (sequent:read_work header=Some xs)(tree:parse certificate=Some d)
 (accepted:check d (initial xs)=true):
 exists out, normalize p=Some out /\ replay header out=true /\ Pos.to_nat out<2^(2^(Pos.to_nat p)).
Proof.
 set(s:=initial xs);set(t:=build(work s)s);exists(tree_code t).
 unfold normalize;rewrite packet,sequent,tree,accepted;split;[reflexivity|].
 split.
 - unfold replay;rewrite sequent,tree_code_roundtrip.
   exact(complete (work s) s (Nat.le_refl _) (sound d s accepted)).
 - pose proof(bit_budget (work s) s) as bits;fold t in bits.
   pose proof(bits_code_bounds(tree_bits t)) as [_ upper].
   pose proof(read_cost _ _ sequent) as h.
   pose proof(tree_code_twice_nodes (Fork header certificate)) as full.
   apply tree_code_decode_sound in packet;rewrite <-packet in full.
   cbn [tree_nodes] in full.
   assert(0<tree_nodes certificate) by (destruct certificate;cbn;lia).
   assert(room:S(S(S(work s)))<=Pos.to_nat p) by (unfold s,initial;lia).
   pose proof(Nat.pow_le_mono_r 2 _ _ ltac:(lia) room) as padded.
   change (Pos.to_nat(tree_code t)<2^(S(RankExpansion.bits t))) in upper.
   apply(Nat.lt_le_trans _ _ _ upper),Nat.pow_le_mono_r;[lia|].
   cbn [Nat.pow] in padded,bits;lia.
Qed.
Print Assumptions sound.
Print Assumptions eliminate.
