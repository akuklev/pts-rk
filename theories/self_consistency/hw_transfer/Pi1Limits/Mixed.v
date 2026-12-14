(** The same two input names work for all Boolean rows: use (1,0).
    The sum and the power then name 1, the product names 0, and the interval
    distinguishes the two possible outputs. This works at every NAT margin. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax ArithmeticSemantics FullNATInterpretation
 HSetoidSemantics HSetoidScopedSemantics HFullNatGraphs HFiniteMarginSemantics EAInterpretation.
From FiniteArithmetic Require GraphTable ZeroGraphs Quantifiers.
From Pi1Comparison Require Graphs Reflection Diagram.
From CutTransfer Require Transfer.
From Pi1Limits Require Named.
Import ListNotations.
Module F:=Named.F.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition output (k:Graphs.kind) (bit:bool) :=
 if bit then match k with Graphs.multiplication=>0|_=>1 end
 else match k with Graphs.multiplication=>1|_=>0 end.
Definition values ks bits n i :=
 match i with 0=>1|1=>0|S(S j)=>if j<?n then output(ks j)(bits j) else 0 end.
Lemma small ks bits n i : values ks bits n i<=1.
Proof. destruct i as [|[|i]];cbn [values];try lia;destruct(i<?n),(bits i),(ks i);cbn;lia. Qed.

Lemma field m ks bits n i (inside:i<n):
 let k:=1+m in let v:=values ks bits n in
 hs_formula_denote(F.model k)(fun j=>GraphTable.slot k(v j))
   (full_nat_translation m (Graphs.field ks n i)) <-> bits i=true.
Proof.
 intros k v. assert(test:(i<?n)=true) by(now apply Nat.ltb_lt).
 assert(out:v(2+i)=output(ks i)(bits i)) by(unfold v;cbn [values Nat.add];now rewrite test).
 set(rho:=fun j=>GraphTable.slot k(v j)).
 assert(room:forall j,v j+m<=k) by(intro j;unfold k,v;pose proof(small ks bits n j);lia).
 assert(named:forall j,Atoms.names k(rho j)(v j)) by(intro j;apply GraphTable.named;specialize(room j);lia).
 unfold Graphs.field;rewrite test;destruct(ks i)eqn:op.
 - change(hs_formula_denote(F.model k)rho(full_nat_translation m(GraphTable.field GraphTable.plus 0 1 (2+i))) <-> bits i=true).
   rewrite GraphTable.physical. change(hs_template_denote (F.model k)
     [GraphTable.slot k 1;GraphTable.slot k 0;GraphTable.slot k(v(2+i))] (GraphTable.template GraphTable.plus) <-> bits i=true).
   rewrite ZeroGraphs.plus by (unfold k;pose proof(room (2+i));unfold k in *;lia).
   rewrite out;destruct(bits i);cbn;intuition discriminate.
 - change(hs_formula_denote(F.model k)rho(full_nat_translation m(GraphTable.field GraphTable.times 0 1 (2+i))) <-> bits i=true).
   rewrite GraphTable.physical. change(hs_template_denote (F.model k)
     [GraphTable.slot k 1;GraphTable.slot k 0;GraphTable.slot k(v(2+i))] (GraphTable.template GraphTable.times) <-> bits i=true).
   rewrite ZeroGraphs.times by (unfold k;pose proof(room (2+i));unfold k in *;lia).
   rewrite out;destruct(bits i);cbn;intuition discriminate.
 - change(hs_formula_denote(F.model k)rho(full_nat_translation m(GraphTable.field GraphTable.power 1 1 (2+i))) <-> bits i=true).
   rewrite GraphTable.physical. change(hs_template_denote (F.model k)
     [GraphTable.slot k 0;GraphTable.slot k(v(2+i))] (GraphTable.template GraphTable.power) <-> bits i=true).
   rewrite ZeroGraphs.power by (unfold k;pose proof(room (2+i));unfold k in *;lia).
   rewrite out;destruct(bits i);cbn;intuition discriminate.
 - assert(core:Quantifiers.core(Graphs.atom Graphs.interval (2+i)))
      by (apply (Quantifiers.universal _ 0),Quantifiers.order).
   rewrite (Quantifiers.correspondence k m _ core v rho room named).
   change ((forall y:N, (y<=1)%N -> (y<=N.of_nat(v((2+i)%nat)))%N) <-> bits i=true).
   rewrite out;destruct(bits i);cbn;split;try reflexivity;try discriminate;intros h.
   + intros;assumption.
   + specialize(h 1%N ltac:(lia));lia.
Qed.

Lemma body k m atoms bits (rho:hs_valuation(F.model k)) p :
 (forall i,i<Diagram.width p -> (hs_formula_denote(F.model k)rho
    (full_nat_translation m(atoms i)) <-> bits i=true)) ->
 (hs_formula_denote(F.model k)rho(full_nat_translation m(Diagram.body atoms p)) <->
   Diagram.eval bits p=true).
Proof.
 induction p as [i|p ih|p ih q jh];intro rows.
 - apply rows;cbn;lia.
 - specialize(ih rows);change((~hs_formula_denote _ rho(full_nat_translation m(Diagram.body atoms p))) <-> negb(Diagram.eval bits p)=true).
   rewrite ih;destruct(Diagram.eval bits p);intuition discriminate.
 - specialize(ih ltac:(intros;apply rows;cbn;lia));specialize(jh ltac:(intros;apply rows;cbn;lia)).
   change((hs_formula_denote _ rho(full_nat_translation m(Diagram.body atoms p)) ->
      hs_formula_denote _ rho(full_nat_translation m(Diagram.body atoms q))) <-> Diagram.eval bits (Diagram.arrow p q)=true).
   rewrite ih,jh;cbn [Diagram.eval];destruct(Diagram.eval bits p),(Diagram.eval bits q);intuition discriminate.
Qed.

Theorem every_row ks p m b
 (typed:Transfer.closed_at(Transfer.classifier(Reflection.proposition (2+Diagram.width p)
       (Graphs.field ks(Diagram.width p))p)m b)) : forall bits,Diagram.eval bits p=true.
Proof.
 intro bits;set(n:=Diagram.width p);set(v:=values ks bits n);set(k:=1+m).
 apply(proj1(body k m _ bits (fun i=>GraphTable.slot k(v i))p (field m ks bits n))).
 apply(Named.tuple (2+n) _ m b k v).
 - intro i;unfold k,v;pose proof(small ks bits n i);lia.
 - intro i;unfold v;cbn [values Nat.add];rewrite (proj2(Nat.ltb_ge (n+i) n) ltac:(lia));reflexivity.
 - apply Reflection.scoped_body,Graphs.scope_fields.
 - exact typed.
Qed.

Definition reverse ks p m b typed := Reflection.proofs (2+Diagram.width p)
 (Graphs.field ks(Diagram.width p))p (Graphs.language_fields ks(Diagram.width p))
 (@every_row ks p m b typed).
Print Assumptions every_row.
Print Assumptions reverse.
