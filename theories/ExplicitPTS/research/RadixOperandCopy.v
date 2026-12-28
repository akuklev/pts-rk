From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOperandPorts RadixBackendWire RadixReturnSlots.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixOperandPorts.
Module W:=RadixBackendWire.
Inductive cmd:Set:=Clone|Pair|BitBack(b:bool)|CNext|CLast.
Inductive symbol:Set:=Keep(k:P.symbol)|C(c:cmd).
Definition pos k:=match k with Keep s=>P.pos s|C Pair=>true|_=>false end.
Definition aux k:=match k with Keep s=>P.aux s|C Pair=>2|C CNext=>4|C CLast=>5|_=>1 end.
Definition v:=@var symbol nat.
Definition c {A:Set} k(xs:list(term symbol A)):=node(C k)xs.
Definition pair {A:Set}(a b o:term symbol A):=equation(c Pair[a;b])o.
(** Each field has two output slots.  The last frame holds both result
    roots.  All earlier frames carry only two slots, the next input and
    its continuation.  Only the request at the head can fire. *)
Fixpoint chain {A:Set} (todo:list(term symbol A))
 (slots:list(term symbol A*term symbol A)) l r o:term symbol A:=
 match todo,slots with
 |t::ts,(x,y)::rest=>c CNext[x;y;t;chain ts rest l r o]
 |[],(x,y)::_=>c CLast[x;y;l;r;o]
 |_,_=>o (* unused, since there is one more slot pair than children *)
 end.
Fixpoint paired {A:Set}(xs:list(term symbol A)):=
 match xs with x::y::xs'=>(x,y)::paired xs'|_=>[] end.
Fixpoint wires k:=match k with 0=>0|S n=>S(S(wires n))end.
Definition launch {A:Set} s d (arg:term symbol A) (ts:list(term symbol A)) o:graph symbol A:=
 RadixReturnSlots.slots (wires(S(T.width d))) (fun B lift holes =>
   let slots:=paired holes in
   let tree:=@node symbol B(Keep(P.Syn s d)) in
   equation(lift arg)(c Clone[chain(map lift ts) slots
     (tree(map fst slots)) (tree(map snd slots)) (lift o)])).
Definition prepare s d:graph symbol nat:=
 let k:=T.width d in launch s d (v 0) (map v (seq 1 k)) (v(S k)).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Keep P.End,C Clone=>Some(pair(node(Keep P.End)[])(node(Keep P.End)[])(v 0))
 |Keep(P.Bit b),C Clone=>Some(equation(v 0)(c Clone[c(BitBack b)[v 1]]))
 |C Pair,C(BitBack b)=>Some(pair(node(Keep(P.Bit b))[v 0])(node(Keep(P.Bit b))[v 1])(v 2))
 |Keep(P.Syn s d),C Clone=>Some(prepare s d)
 |C Pair,C CNext=>Some(beside(equation(v 2)(v 0))(beside(equation(v 3)(v 1))
    (equation(v 4)(c Clone[v 5]))))
 |C Pair,C CLast=>Some(beside(equation(v 2)(v 0))(beside(equation(v 3)(v 1))
    (pair(v 4)(v 5)(v 6))))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];destruct p,n;try reflexivity;
 repeat match goal with d:T.degree|-_=>destruct d end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 8.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P0 N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition raw {A:Set}(t:term P.symbol A):=rename Keep t.
Definition cloning {A:Set}(t:term P.symbol A)(o:term symbol A):=equation(raw t)(c Clone[o]).
Definition outcome {A:Set}(t:term P.symbol A)(o:term symbol A):=pair(raw t)(raw t)o.
Definition charge(bs:list bool):=2*length bs+1.
Lemma word {A:Set} bs(o:term symbol A):W.path pos table(cloning(P.word bs)o)(charge bs)(charge bs)(outcome(P.word bs)o).
Proof. revert o;induction bs as [|b bs IH];intro o.
 - apply W.one,W.firing;reflexivity.
 - replace (charge(b::bs))with(1+(charge bs+1))by(unfold charge;cbn;lia).
   eapply W.step;[apply W.firing;reflexivity|]. eapply W.link;[apply IH|apply W.one,W.firing;reflexivity].
Qed.
Fixpoint fee(x:ast):=match x with N0 _ v=>1+(charge v+1)|N1 _ v a=>1+(charge v+(1+(fee a+1)))
 |N2 _ v a b=>1+(charge v+(1+(fee a+(1+(fee b+1)))))
 |N3 _ v a b c=>1+(charge v+(1+(fee a+(1+(fee b+(1+(fee c+1)))))))
 |N4 _ v a b c d=>1+(charge v+(1+(fee a+(1+(fee b+(1+(fee c+(1+(fee d+1)))))))))end.

Lemma word_sub {A B:Set}(f:A->term symbol B) bs:
 sub_term f(raw(P.word bs))=raw(P.word bs).
Proof. induction bs;[reflexivity|]. cbn [P.word raw rename sub_term map];unfold raw in IHbs;now rewrite IHbs. Qed.
Lemma tree_sub {A B:Set}(f:A->term symbol B) t:
 sub_term f(raw(P.tree t))=raw(P.tree t).
Proof. unfold raw;induction t;cbn [P.tree rename sub_term map];rewrite word_sub,?IHt,?IHt1,?IHt2,?IHt3,?IHt4;reflexivity. Qed.
Lemma word_names {A:Set} bs:names(@raw A(P.word bs))=[].
Proof. unfold raw;rewrite free_port;induction bs;[reflexivity|cbn [P.word names flat_map];now rewrite IHbs]. Qed.
Lemma tree_names {A:Set} t:names(@raw A(P.tree t))=[].
Proof. unfold raw;rewrite free_port;induction t;cbn [P.tree names flat_map];
 rewrite <- (free_port Keep (P.word _)),word_names,?IHt,?IHt1,?IHt2,?IHt3,?IHt4;reflexivity. Qed.

Lemma raise_word {A:Set} bs:raise(@raw A(P.word bs))=raw(P.word bs).
Proof. apply word_sub. Qed.
Lemma raise_tree {A:Set} t:raise(@raw A(P.tree t))=raw(P.tree t).
Proof. apply tree_sub. Qed.
Lemma start {A:Set} x(o:term symbol A):
 let d:=match x with N0 _ _=>T.Zero|N1 _ _ _=>T.One|N2 _ _ _ _=>T.Two
  |N3 _ _ _ _ _=>T.Three|N4 _ _ _ _ _ _=>T.Four end in
 let s:=match x with N0 s _|N1 s _ _|N2 s _ _ _|N3 s _ _ _ _|N4 s _ _ _ _ _=>s end in
 W.hit pos table(cloning(P.tree x)o)1
   (launch s d (raw(P.word(arg x))) (map(fun t=>raw(P.tree t))(kids x)) o).
Proof. destruct x;apply W.firing;reflexivity. Qed.
Lemma forward_word {A:Set} bs(g:graph symbol(option A))(h:graph symbol A):
 occurrences(free_names g)=1 ->
 equivalent (sub_graph (lower (raw(P.word bs))) g) h ->
 equivalent (fresh (beside (equation (var None) (raw(P.word bs))) g)) h.
Proof.
 intros U E;rewrite <-(@raise_word A bs);eapply across;[apply forward,U|exact E].
Qed.
Lemma forward_tree {A:Set} x(g:graph symbol(option A))(h:graph symbol A):
 occurrences(free_names g)=1 ->
 equivalent (sub_graph (lower (raw(P.tree x))) g) h ->
 equivalent (fresh (beside (equation (var None) (raw(P.tree x))) g)) h.
Proof.
 intros U E;rewrite <-(@raise_tree A x);eapply across;[apply forward,U|exact E].
Qed.
Local Ltac fill :=
 first [eapply forward_word|eapply forward_tree];
 [cbn [free_names names flat_map c pair];rewrite ?tree_names,?word_names,?none_app,?wires_raised,?none_raised;reflexivity
 |cbn [sub_graph sub_term lower c pair map];rewrite ?word_sub,?tree_sub,?lowered;apply same].
Local Ltac copy_one IH :=
 eapply W.link;
 [repeat apply W.bind_path;apply IH
 |first [apply W.one|eapply W.step]];
 [repeat lazymatch goal with
 | |- W.hit _ _ (fresh (fresh (fresh _))) _ _ => apply W.bind_hit end;
 eapply W.finish_hit;
 [apply W.bind_hit,W.bind_hit,W.firing;reflexivity
 |cbn [sub_graph sub_term c pair v map load nth List.app];
  eapply across;[apply under_wire;fill|fill]]|..].
Theorem copy {A:Set} x:forall(o:term symbol A),W.path pos table(cloning(P.tree x)o)(fee x)(fee x)(outcome(P.tree x)o).
Proof.
 revert A; induction x;intros A o;cbn [fee].
 all:eapply W.step;[apply start|].
 all:cbn [launch RadixReturnSlots.slots chain paired arg kids T.width map fst snd List.app wires].
 all:rewrite ?raise_word,?raise_tree.
 all:copy_one (@word).
 - copy_one IHx.
 - copy_one IHx1. copy_one IHx2.
 - copy_one IHx1. copy_one IHx2. copy_one IHx3.
 - copy_one IHx1. copy_one IHx2. copy_one IHx3. copy_one IHx4.
Qed.
Lemma budget {A:Set} x:fee x+1=2*agents(@drawing A x).
Proof. induction x;unfold charge in *;cbn [fee drawing T.make agents map fold_right];unfold charge;rewrite T.word_agents;lia. Qed.
Print Assumptions copy.
