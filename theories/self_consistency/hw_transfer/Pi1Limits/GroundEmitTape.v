(** Compact proof instructions for a fixed query or guard. A universal
    contains one child tape per numeral, in order. Factor leaves carry the
    two actual Euclidean witnesses. The decoder expands the original R
    rules after checking the data. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From FiniteReflection Require Import Reading.
From ModelData Require Lookup.
From ModelTruth Require Table.
From Pi1Limits Require GroundEmitRules GroundEmitFold GroundEmitDiagram GroundEmitFactor.
Import FirstOrder FunctionalSyntax ListNotations GroundEmitRules GroundEmitFold.
Unset Implicit Arguments.
Module E := GroundEmitDiagram.
Module F := GroundEmitFactor.

Inductive program := factor (id:nat) | bottom | arr (a b:program) | both (a b:program) | all (a:program).
Fixpoint query p := match p with
 | H.Not a => arr (query a) bottom | H.Imp a b => arr (query a) (query b)
 | H.All a => all (query a) | a => factor (Table.id a) end.
Fixpoint guard g := match g with
 | leaf p => query p | fork l r => both (guard l) (guard r) | bind l => all (guard l) end.

Fixpoint source {n} (top c b e:term n) a := match a with
 | factor id => Lookup.row c b (numeral id) e | bottom => falsity
 | arr l r => implication (source top c b e l) (source top c b e r)
 | both l r => conjunction (source top c b e l) (source top c b e r)
 | all l => universal (implication (less_equal (variable fzero) (raise top))
   (source (raise top) (raise c) (raise b) (push (raise top) (variable fzero) (raise e)) l))
 end.
Lemma query_type p : forall n (top c b e:term n),
 source top c b e (query p) = read top c b e p.
Proof. induction p;intros;cbn [query source read neg];unfold neg; now repeat first [rewrite IHp1|rewrite IHp2|rewrite IHp]. Qed.
Lemma guard_type g : forall n (top c b e:term n),
 source top c b e (guard g) = test top c b e g.
Proof. induction g;intros;cbn [guard source test]; try apply query_type; now repeat first [rewrite IHg1|rewrite IHg2|rewrite IHg]. Qed.
Lemma source_sub a : forall m n (s:Fin m->term n) top c b e,
 fsubst s (source top c b e a) = source (tsubst s top) (tsubst s c) (tsubst s b) (tsubst s e) a.
Proof.
 induction a;intros;cbn [source fsubst];try (rewrite Lookup.row_sub, subst_numeral;reflexivity);
 try reflexivity;try (rewrite IHa1,IHa2;reflexivity).
 rewrite IHa;unfold push;cbn [tsubst];now rewrite !lift_term.
Qed.

Fixpoint tape a : Type := match a with
 | factor _ => (nat*nat)%type | bottom => unit
 | arr l r | both l r => (tape l * tape r)%type | all l => list (tape l) end.
Fixpoint blank a : tape a := match a with
 | factor _ => (0,0) | bottom => tt | arr l r | both l r => (blank l, blank r) | all _ => [] end.
Definition branch a i (ts:list (tape a)) := nth i ts (blank a).

Fixpoint write top c b a e : tape a := match a with
 | factor id => (F.quotient c b id e,F.remainder c b id e)
 | bottom => tt
 | arr l r | both l r => (write top c b l e,write top c b r e)
 | all l => map (fun i=>write top c b l (i+e*S top)) (seq 0 (S top)) end.

Fixpoint result top a : tape a -> bool := match a return tape a -> bool with
 | factor _ => fun t=>snd t =? 0 | bottom => fun _=>false
 | arr l r => fun t=>implb (result top l (fst t)) (result top r (snd t))
 | both l r => fun t=>andb (result top l (fst t)) (result top r (snd t))
 | all l => fun ts=>E.every top (fun i=>result top l (branch l i ts)) end.

Fixpoint check top c b a e : tape a -> bool := match a return tape a -> bool with
 | factor id => fun t=>
     (b =? fst t * F.factor_at c id e + snd t) && (snd t <? F.factor_at c id e)
 | bottom => fun _=>true
 | arr l r | both l r => fun t=>check top c b l e (fst t) && check top c b r e (snd t)
 | all l => fun ts=>(length ts =? S top) && forallb
    (fun i=>check top c b l (i+e*S top) (branch l i ts)) (seq 0 (S top))
 end.

Lemma at_position {X} (f:nat->X) d k i (hi:i<k) :
 nth i (map f (seq 0 k)) d=f i.
Proof.
 assert (at_start:forall n j start, j<n -> nth j (map f (seq start n)) d=f(start+j)).
 { induction n as [|n ih];intros [|j] start small;try lia;cbn [seq map nth].
   - now rewrite Nat.add_0_r.
   - rewrite ih by lia. f_equal;lia. }
 exact (at_start k i 0 hi).
Qed.

Lemma write_check top c b a : forall e, check top c b a e (write top c b a e)=true.
Proof.
 induction a; intro e;cbn [write check fst snd].
 - apply andb_true_iff;split;[apply Nat.eqb_eq|apply Nat.ltb_lt];apply F.division.
 - reflexivity.
 - now rewrite IHa1,IHa2.
 - now rewrite IHa1,IHa2.
 - apply andb_true_iff;split.
   + rewrite length_map,length_seq;apply Nat.eqb_refl.
   + apply forallb_forall;intros i hi;apply in_seq in hi;unfold branch.
     rewrite at_position by lia;apply IHa.
Qed.

Lemma join {n} G (P Q:formula n) a b :
 derives G (Lookup.literal a P) -> derives G (Lookup.literal b Q) ->
 derives G (Lookup.literal (a && b) (conjunction P Q)).
Proof.
 intros l r;destruct a,b;cbn [andb Lookup.literal] in *.
 - exact (conjunction_intro _ _ _ _ l r).
 - apply implication_intro; eapply implication_elim; [apply under,r|apply conjunction_right with P,here_rule].
 - apply implication_intro; eapply implication_elim; [apply under,l|apply conjunction_left with Q,here_rule].
 - apply implication_intro; eapply implication_elim; [apply under,l|apply conjunction_left with Q,here_rule].
Defined.

Definition decode top c b a : forall e (t:tape a), check top c b a e t=true -> forall n G,
 @derives n G (Lookup.literal (result top a t)
   (source (numeral top) (numeral c) (numeral b) (numeral e) a)).
Proof.
 induction a as [id| |l ih r jh|l ih r jh|l ih];intros e t ok n G.
 - destruct t as [q rem]. cbn [check fst snd] in ok. apply andb_true_iff in ok as [eqn small].
   exact (F.from_division G c b id e q rem (proj1 (Nat.eqb_eq _ _) eqn) (proj1 (Nat.ltb_lt _ _) small)).
 - apply implication_intro,here_rule.
 - apply andb_true_iff in ok as [x y]. exact (E.arrow G _ _ _ _ (ih _ _ x n G) (jh _ _ y n G)).
 - apply andb_true_iff in ok as [x y]. exact (join G _ _ _ _ (ih _ _ x n G) (jh _ _ y n G)).
 - cbn [source];unfold raise;rewrite !rename_numeral.
   apply (@E.bounded_all top (fun n e=> @source n (numeral top) (numeral c) (numeral b) e l)).
   + intros m j s env;now rewrite source_sub,!subst_numeral.
   + intros i small m J. apply ih.
     cbn [check] in ok. apply andb_true_iff in ok as [_ ok].
     rewrite forallb_forall in ok. apply ok,in_seq;lia.
Defined.

Print Assumptions write_check.
Print Assumptions decode.
