(** Boolean combinations of graph and equality tests on shared output slots.
    Addition and multiplication can each be read in either operand order.
    All three operations observe the same inputs x,y; exponentiation uses x. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics
 HSetSemantics HFiniteMarginSemantics EARelationalSemantics EARelationalModelLaws
 EASumAdditionLaws EASumMultiplicationLaws SumRelationalSemantics.
From OrderReflection Require Matrix FiniteRanks.
From Pi1Reflection Require StandardPart Predicate Ordinary.
From Pi1Reification Require Cuts.
From Pi1Comparison Require Diagram Reflection.
From CutTransfer Require Ground Transfer.
From Pi1Limits Require ReverseNames ReverseRows.
Import ListNotations.
Local Open Scope nat_scope.
Unset Implicit Arguments.

Definition index n := {i:nat | i<n}.
Inductive column (n:nat) :=
 | sum (swap:bool)(out:index n)
 | product (swap:bool)(out:index n)
 | power (out:index n)
 | equal (left right:index n).
Arguments sum {n}. Arguments product {n}. Arguments power {n}. Arguments equal {n}.

Definition slot {n} (j:index n) := Var (2+proj1_sig j).
Definition atom {n} (c:column n) := match c with
 | sum false j=>Rel3 0 (Var 0)(Var 1)(slot j)
 | sum true j=>Rel3 0 (Var 1)(Var 0)(slot j)
 | product false j=>Rel3 1 (Var 0)(Var 1)(slot j)
 | product true j=>Rel3 1 (Var 1)(Var 0)(slot j)
 | power j=>Rel2 2 (Var 0)(slot j)
 | equal i j=>Eq(slot i)(slot j)
 end.
Lemma bounded_atom n (c:column n):bounded(atom c).
Proof. destruct c as [[] j|[] j|j|i j];constructor. Qed.
Lemma language_atom n (c:column n):formula_wf TPred(atom c)=true.
Proof. destruct c as [[] j|[] j|j|i j];reflexivity. Qed.
Lemma scoped_atom n (c:column n):scoped(2+n)(atom c)=true.
Proof.
 destruct c as [[] [j hj]|[] [j hj]|[j hj]|[i hi] [j hj]];
 cbn [atom slot scoped scoped_term proj1_sig];
 repeat rewrite andb_true_iff;repeat split;try reflexivity;apply Nat.ltb_lt;lia.
Qed.

Definition inputs x y n (labels:nat->nat) := x::y::map labels (seq 0 n).
Definition sample n (xs:list nat) := exists x y zs, In(x,y)ReverseNames.samples /\
 length zs=n /\ Forall (fun t=>t<=4+n) zs /\ xs=x::y::zs.

Lemma arity n xs (small:sample n xs):length xs=2+n.
Proof. destruct small as (x & y & zs & _ & len & _ & ->);cbn;lia. Qed.

Section Model.
Variable classic:h_classical.
Variable M:ea_rel_structure.
Variable hm:er_model M.
Let alg:=er_model_algebra M hm.
Local Abbreviation E := (er_equality M).

Lemma binary_name f x y z u (value:er_binary M f x y z):
 er_binary M f x y u <-> E z u.
Proof.
 split;[apply (er_binary_unique M alg f x y z u value)|intro eq].
 apply(proj1(er_binary_proper M alg f x x y y z u
      (er_eq_refl M alg _) (er_eq_refl M alg _) eq)),value.
Qed.
Lemma power_name x z u (value:er_exponent M x z):
 er_exponent M x u <-> E z u.
Proof.
 split;[apply (er_unary_unique M alg 1 x z u value)|intro eq].
 apply(proj1(er_unary_proper M alg 1 x x z u (er_eq_refl M alg _) eq)),value.
Qed.

Theorem small_row n rho : exists xs, sample n xs /\
 forall c:column n,ReverseRows.reading M rho (atom c) <->
 predicate_arithmetic_denote(Ground.assignment xs)(atom c).
Proof.
 destruct(er_binary_total M alg 0 (rho 0)(rho 1)) as [s hs].
 destruct(er_binary_total M alg 1 (rho 0)(rho 1)) as [p hp].
 destruct(er_unary_total M alg 1 (rho 0)) as [e he].
 destruct(ReverseNames.calibration M alg classic s p e) as (x & y & pair & names).
 set(initial:=[(s,x+y);(p,x*y);(e,2^x)]) in *.
 assert(cap:ReverseNames.ceiling M initial 4).
 { unfold ReverseNames.samples in pair. cbn [In] in pair.
   unfold ReverseNames.ceiling,initial. intros a i member;cbn [In] in member.
   repeat match goal with H : _ \/ _ |- _ => destruct H end;try contradiction;
   repeat match goal with H : (_,_) = (_,_) |- _ => injection H;clear H;intros;subst end;cbn;lia. }
 destruct(ReverseNames.outputs M alg classic n (fun j=>rho(2+j)) initial 4 names cap)
  as (label & book & faithful & kept & issued & size).
 assert(sum_name: In(s,x+y)book) by (apply kept;left;reflexivity).
 assert(prod_name: In(p,x*y)book) by (apply kept;right;left;reflexivity).
 assert(exp_name: In(e,2^x)book) by (apply kept;right;right;left;reflexivity).
 exists(inputs x y n label);split.
 - exists x,y,(map label(seq 0 n));repeat split;auto. now rewrite length_map,length_seq.
   apply Forall_forall;intros t member;apply in_map_iff in member as [j [<- member]].
   apply in_seq in member;apply(size _ _ (issued j ltac:(lia))).
 - assert(first:Ground.assignment(inputs x y n label)0=N.of_nat x)by reflexivity.
   assert(second:Ground.assignment(inputs x y n label)1=N.of_nat y)by reflexivity.
   assert(out:forall j,j<n -> Ground.assignment(inputs x y n label)(2+j)=N.of_nat(label j)).
   { intros j fit;unfold Ground.assignment,inputs;cbn [nth Nat.add].
     now rewrite Matrix.read_index by assumption. }
   intro c. destruct c as [swap [j hj]|swap [j hj]|[j hj]|[i hi] [j hj]].
   + assert (graph:er_addition M (rho 0)(rho 1)(rho(2+j)) <-> x+y=label j).
     { rewrite <- (faithful _ _ _ _ sum_name (issued _ hj));apply(binary_name 0);exact hs. }
     destruct swap;cbn [ReverseRows.reading atom slot sum_rel_denote sum_rel_term er_binary
                         predicate_arithmetic_denote term_denote proj1_sig];
       rewrite first,second,out by assumption.
     * rewrite <- (eas_add_commutative M classic hm (rho 0)(rho 1)),N.add_comm.
       rewrite graph,<-Nat2N.inj_add;lia.
     * rewrite graph,<-Nat2N.inj_add;lia.
   + assert (graph:er_multiplication M (rho 0)(rho 1)(rho(2+j)) <-> x*y=label j).
     { rewrite <- (faithful _ _ _ _ prod_name (issued _ hj));apply(binary_name 1);exact hp. }
     destruct swap;cbn [ReverseRows.reading atom slot sum_rel_denote sum_rel_term er_binary
                          predicate_arithmetic_denote term_denote proj1_sig];
       rewrite first,second,out by assumption.
     * rewrite <- (eas_mul_commutative M classic hm (rho 0)(rho 1)),N.mul_comm.
       rewrite graph,<-Nat2N.inj_mul;split;[apply f_equal|apply Nat2N.inj].
     * rewrite graph,<-Nat2N.inj_mul;split;[apply f_equal|apply Nat2N.inj].
   + cbn [ReverseRows.reading atom slot sum_rel_denote sum_rel_term predicate_arithmetic_denote
           term_denote proj1_sig]. rewrite first,out by assumption.
     rewrite (power_name _ _ _ he), (faithful _ _ _ _ exp_name (issued _ hj)).
     change (2^x=label j <-> (N.of_nat 2 ^ N.of_nat x = N.of_nat(label j))%N).
     rewrite <- Nat2N.inj_pow;split;[apply f_equal|apply Nat2N.inj].
   + cbn [ReverseRows.reading atom slot sum_rel_denote sum_rel_term predicate_arithmetic_denote
           term_denote proj1_sig]. rewrite !out by assumption.
     rewrite (faithful _ _ _ _ (issued _ hi)(issued _ hj));split;[apply f_equal|apply Nat2N.inj].
Qed.
End Model.

Print Assumptions small_row.

Section Decision.
Variable classic:h_classical.
Variable n:nat.
Variable columns:nat->column n.
Variable p:Diagram.circuit.
Let fields i:=atom(columns i).
Let q:=Diagram.body fields p.
Definition sentence := hfm_prefix (2+n) q.

Definition test := forallb (fun xy=>forallb (fun zs=>
 Predicate.characteristic q (Ground.assignment(fst xy::snd xy::zs)))
 (FiniteRanks.tuples n (4+n))) ReverseNames.samples.

Lemma test_spec : test=true <-> forall xs,sample n xs ->
 predicate_arithmetic_denote(Ground.assignment xs)q.
Proof.
 unfold test;rewrite forallb_forall. split.
 - intros all xs (x & y & zs & pair & len & cap & ->).
   specialize(all _ pair);apply forallb_forall with (x:=zs) in all.
   + apply (proj1(Predicate.correct q (Reflection.bounded_body _ p (fun i=>bounded_atom n (columns i))) _) all).
   + apply FiniteRanks.issued;auto.
 - intros holds [x y] pair;apply forallb_forall. intros zs member.
   apply FiniteRanks.issued in member as [len cap].
   apply Predicate.correct;[apply Reflection.bounded_body;intro;apply bounded_atom|].
   apply holds. exists x,y,zs;auto.
Qed.

Lemma accepted : pi1_pred_sentenceb sentence=true.
Proof.
 apply ReverseRows.syntax.
 - apply Reflection.bounded_body;intro;apply bounded_atom.
 - apply Reflection.language;intro;apply language_atom.
 - apply Reflection.scoped_body;intro;apply scoped_atom.
Qed.

Theorem stage_test m b (term:Transfer.closed_at(Transfer.classifier sentence m b)):test=true.
Proof.
 apply test_spec;intros xs small.
 exact(ReverseRows.standard_row classic (2+n) fields p m b
  (fun i=>bounded_atom n (columns i))(fun i=>language_atom n (columns i))
  (fun i=>scoped_atom n (columns i)) term xs (arity _ _ small)).
Qed.

Theorem test_ordinary (yes:test=true): Provable TEA(StandardPart.flat sentence).
Proof.
 apply (ReverseRows.ordinary_valid classic (2+n) q).
 - apply Reflection.language;intro;apply language_atom.
 - apply Reflection.scoped_body;intro;apply scoped_atom.
 - intros M hm rho. destruct(small_row classic M hm n rho)as [xs [small same]].
   apply(proj2(ReverseRows.agreement M rho fields p xs (fun i _=>same(columns i)))).
   now apply(proj1 test_spec).
Qed.

Theorem reverse m b (term:Transfer.closed_at(Transfer.classifier sentence m b)):
 Provable TEA(StandardPart.flat sentence) /\
 Provable TEA(ea_superexp_translation sentence) /\ Provable TEA(ea_double_superexp_translation sentence).
Proof.
 pose proof(test_ordinary(stage_test m b term)) as ordinary;split;[exact ordinary|].
 exact(Ordinary.both_cuts classic sentence accepted ordinary).
Qed.

Definition stages m := exists b,inhabited(Transfer.closed_at(Transfer.classifier sentence m b)).
Theorem exact_test :
 (Provable TEA(StandardPart.flat sentence) <-> test=true) /\
 (forall two,Provable TEA(Cuts.on_cut two sentence) <-> test=true) /\
 (stages 0 <-> test=true).
Proof.
 assert (canonical:Provable TEA(ea_double_superexp_translation sentence) -> stages 0).
 { intro h;destruct(@Transfer.double_cut classic sentence accepted h) as [first later].
   exists first;constructor;apply later;lia. }
 assert (stage:forall m,stages m->test=true) by (intros m [b [term]];exact(stage_test m b term)).
 split.
 - split;[intro h;apply(stage 0),canonical;exact(proj2(Ordinary.both_cuts classic sentence accepted h))|apply test_ordinary].
 - split.
   + intro two;split.
     * destruct two;[intro h;apply(stage 0),canonical,h|intro h].
       destruct(@Transfer.single_cut classic sentence accepted h)as [m [first later]].
       apply(stage m);exists first;constructor;apply later;lia.
     * intro yes;destruct(Ordinary.both_cuts classic sentence accepted(test_ordinary yes));
       destruct two;assumption.
   + split;[apply stage|intro yes;apply canonical;exact(proj2(Ordinary.both_cuts classic sentence accepted(test_ordinary yes)))].
Qed.
End Decision.
Print Assumptions reverse.
Print Assumptions exact_test.

(** Functionality across swapped operands forces equality between two free
    output slots.  The implication from a common sum and power to the same
    product has the standard countertuple (x,y,z)=(0,1,1). *)
Definition j0:index 2 := exist (fun i=>i<2) 0 (Nat.lt_0_succ 1).
Definition j1:index 2 := exist (fun i=>i<2) 1 (Nat.lt_succ_diag_r 1).
Definition functional i := match i with
 | 0=>sum false j0 | 1=>sum true j1 | _=>equal j0 j1 end.
Definition collision i := match i with
 | 0=>sum false j0 | 1=>power j0 | _=>product true j0 end.
Definition consequence:=Diagram.arrow(Diagram.input 0)(Diagram.arrow(Diagram.input 1)(Diagram.input 2)).

Example functional_test : test 2 functional consequence=true.
Proof. vm_compute;reflexivity. Qed.
Example collision_test : test 2 collision consequence=false.
Proof. vm_compute;reflexivity. Qed.
Lemma dependent : ~Reflection.independent 4 (fun i=>atom(functional i)) consequence.
Proof.
 intro ind;destruct(ind(fun i=>i<?2))as [xs [_ row]].
 pose proof(row 0 ltac:(cbv;lia)) as h0;pose proof(row 1 ltac:(cbv;lia)) as h1;
 pose proof(row 2 ltac:(cbv;lia)) as h2.
 change (N.eqb(Ground.assignment xs 0+Ground.assignment xs 1)(Ground.assignment xs 2)=true) in h0.
 change (N.eqb(Ground.assignment xs 1+Ground.assignment xs 0)(Ground.assignment xs 3)=true) in h1.
 change (N.eqb(Ground.assignment xs 2)(Ground.assignment xs 3)=false) in h2.
 apply N.eqb_eq in h0;apply N.eqb_eq in h1;apply N.eqb_neq in h2;lia.
Qed.
Print Assumptions dependent.
