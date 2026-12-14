(** The connected all-elimination and its two consumers in the physical
    pass induction. The strict comparison is a boundary premise of the slice. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWindow Require Import Window Replay Sequent Rule Ports Ground Ladder Observer.
From DirectDiagramTests Require GroundFragment.
From DirectDiagramGoals Require Import FiniteSequent.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptOuterWalk Require Schema.
From PTSrk.SelfConsistency Require ArithmeticInductionSyntax ArithmeticFormulaActions.
Import E ListNotations.
Local Abbreviation before := ArithmeticInductionSyntax.ArithmeticInductionSyntax.before.
Definition guard k P := Imp (Le (Var 0)(shift_term (Var k)))
  (Imp (Le (Succ(Var 0))(shift_term(Var k))) P).
Definition names G k t P : list sequent :=
 let a:=inst t P in let low:=Le t (Var k) in let strict:=Le(Succ t)(Var k) in
 [(G,a);(G,Imp strict a);(G,Imp low (Imp strict a));(G,before P (Var k));(G,low);(G,strict)].
Definition wires : list wire := [([1;5],0);([2;4],1);([3],2)].
Lemma instance_form k t P : inst t (guard k P) =
 Imp (Le t (Var k))(Imp (Le(Succ t)(Var k))(inst t P)).
Proof. reflexivity. Qed.
Lemma physical G k t P : writable (names G k t P) wires.
Proof.
 intros w [<-|[<-|[<-|[]]]];constructor;unfold local;cbn [names label fst snd map nth];
 [apply ie|apply ie|rewrite <-instance_form;apply (ue G (guard k P) t)].
Qed.
Lemma modus r G a b :
 read r zero_env (clause [(G,Imp a b);(G,a)] (G,b))=true.
Proof.
 change (read r zero_env (Imp(sentence(G,Imp a b))(Imp(sentence(G,a))(sentence(G,b))))=true).
 rewrite !imp_read,!closed_row;intros f x v fits H.
 exact ((proj1(imp_read _ _ _ _)(f v fits H))(x v fits H)).
Qed.
Lemma bounded_instance r G k t P :
 read r zero_env(clause [(G,before P (Var k))] (G,inst t(guard k P)))=true.
Proof.
 change(read r zero_env(Imp(sentence(G,All(guard k P)))(sentence(G,inst t(guard k P))))=true).
 rewrite imp_read,!closed_row;intros h v fits ctx.
 rewrite instance_read;destruct (Nat.leb_spec0 (term_value v t) r) as [yes|no].
 - exact ((proj1(all_read _ _ _)(h v fits ctx)) _ yes).
 - apply imp_read;intro low. apply bound_read in low. cbn in low;exfalso;specialize(fits k);lia.
Qed.
Theorem finite_slice G k t P r : read r zero_env(ledger(names G k t P)wires)=true.
Proof.
 change(read r zero_env (And(clause [(G,Imp (Le(Succ t)(Var k))(inst t P));(G,Le(Succ t)(Var k))](G,inst t P))
  (And(clause [(G,Imp (Le t(Var k))(Imp(Le(Succ t)(Var k))(inst t P)));(G,Le t(Var k))]
     (G,Imp(Le(Succ t)(Var k))(inst t P))) (And (clause [(G,before P(Var k))](G,inst t(guard k P))) unit)))=true).
 repeat rewrite and_read;repeat split;try apply modus;try apply bounded_instance;reflexivity.
Qed.
Definition parent_body e := BoundedWalk.prop (BoundedWalk.both 10 Schema.schema) e.
Definition pass_ledger e G k t := ledger(names G k t(parent_body e))wires.
Lemma parent_port e k : Schema.past e (Var k)=before(parent_body e)(Var k).
Proof. reflexivity. Qed.
Lemma child_port e t : inst t(parent_body e)=BoundedWalk.at_index (BoundedWalk.both 10 Schema.schema)e t.
Proof. apply BoundedWalk.prop_inst. Qed.
Theorem verified_pass e G k t f p w :
 verify (pass_ledger e G k t) f p w (GroundFragment.levels (pass_ledger e G k t) f p w)=true.
Proof.
 rewrite GroundFragment.only_ledger;unfold GroundFragment.levels.
 rewrite GroundFragment.constant_range by lia;apply finite_slice.
Qed.
Print Assumptions physical.
Print Assumptions verified_pass.
