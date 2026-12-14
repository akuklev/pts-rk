From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From DirectWindow Require Import Window Ladder Replay Observer Sequent Rule Proposition Sheet Ports GroundTerms Specialize Example.
Import E ListNotations.
Local Open Scope bool_scope.

Definition test (values : list bool) (w : wire) :=
  negb (forallb (bits_entry values) (fst w)) || bits_entry values (snd w).
Definition shared L names ws := forallb (test (bits L names)) ws.

Lemma one L names inputs out :
 eval L zero_env (spec names (inputs,out)) = test (bits L names) (inputs,out).
Proof.
 unfold spec, clause, test; cbn [fst snd]. induction inputs as [|i rest ih].
 - cbn. now rewrite refers.
 - cbn [forallb map fold_right eval]. rewrite ih, <- (refers L names i).
   destruct (bits_entry (bits L names) i), (forallb (bits_entry (bits L names)) rest); reflexivity.
Qed.
Theorem same_verdict L names ws :
 eval L zero_env (ledger names ws) = shared L names ws.
Proof.
 induction ws as [|[ins out] ws ih]; [reflexivity|].
 change ((eval L zero_env (spec names (ins,out)) && eval L zero_env (ledger names ws)) =
         (test (bits L names) (ins,out) && shared L names ws)).
 now rewrite one, ih.
Qed.

Definition names : list sequent := [([],And law law);([],law)].
Definition axiom_wire : wire := ([],1).
Definition join_wire : wire := ([1;1],0).
Definition project_wire : wire := ([0],1).
Fixpoint rounds n := match n with
 | 0 => [axiom_wire] | S k => project_wire :: join_wire :: rounds k end.
Lemma issued n : writable names (rounds n).
Proof.
 intros w inside; induction n as [|n ih].
 - destruct inside as [<-|[]]. constructor; exact (ax [] _ (A.addition_zero (Var 0))).
 - destruct inside as [<-|[<-|rest]].
   + constructor; exact (al [] law law).
   + constructor; exact (ai [] law law).
   + exact (ih rest).
Qed.
Fixpoint derivation n : A.derives [] law :=
 match n with
 | 0 => A.arithmetic [] _ (A.addition_zero (Var 0))
 | S k => let previous := derivation k in
          A.and_left [] law law (A.and_intro [] law law previous previous)
 end.
Definition raw_bench r n := eval [r] zero_env (ledger names (rounds n)).
Definition share_bench r n := shared [r] names (rounds n).
Example corrupt : shared [7] (names ++ [([],Bot)]) [([1],2)]=false.
Proof. reflexivity. Qed.
Print Assumptions same_verdict.
Print Assumptions issued.
Print Assumptions corrupt.
