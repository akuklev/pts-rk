From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From PTSrk.SelfConsistency Require ArithmeticInductionSyntax ArithmeticDiscreteOrder.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Fold Prefix.
Module I := ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import E Core CommonCodes Structural ListNotations.
Definition rows a r v i := read r (extend i v) a.
Lemma history_spec f d : history f d=true <-> forall x,x<d -> f x=true.
Proof.
 induction d as [|d ih];cbn [history];[intuition lia|].
 rewrite Bool.andb_true_iff,ih;split.
 - intros [old now] x hx;destruct(Nat.eq_dec x d);[congruence|apply old;lia].
 - intros all;split;[intros|];apply all;lia.
Qed.
Lemma insert_read r a v d x :
 read r (extend x (extend d v)) (I.insert a) = rows a r v x.
Proof. unfold I.insert,rows;apply read_renamed;intros [|i];reflexivity. Qed.
Lemma past_read r v a d (fit:d<=r) :
 read r (extend d v) (I.past a) = history (rows a r v) d.
Proof.
 apply Bool.eq_true_iff_eq. unfold I.past,I.before,BAll;rewrite all_read,history_spec.
 split.
 - intros all x hx;specialize(all x ltac:(lia));rewrite !imp_read,insert_read in all.
   apply all;apply Nat.leb_le;cbn [term_value shift_term rename_term extend];lia.
 - intros all x hx;rewrite !imp_read,insert_read. intros lo hi;apply all.
   apply Nat.leb_le in hi;cbn [term_value shift_term rename_term extend] in hi;lia.
Qed.
Lemma progressive_read r a v :
 read r v (I.progressive a) = good (rows a r v) (S r).
Proof.
 unfold I.progressive;cbn [read];rewrite <-scanned. apply scan_ext;intros x hx.
 unfold step,progress,implb;rewrite (past_read r v a x hx);destruct (history (rows a r v) x);reflexivity.
Qed.
Definition specialize_row r a v i (fit:i<=r) :
 certified(read r v (I.progressive a),rows a r v i).
Proof. rewrite progressive_read;exact(select (rows a r v) r i fit). Defined.
Theorem selected r a v i (fit:i<=r) :
 Typed ε (run (read r v (I.progressive a)) (rows a r v i) (proj1_sig(specialize_row r a v i fit)))
 (Arrow(truth(read r v (I.progressive a)))(truth(rows a r v i))).
Proof. apply run_typed,proj2_sig. Qed.

(** [reflects_all] at the endpoint of the quantifier window, then used at
    its successor in an enlarged window. Both argument positions stay free. *)
Definition reflects s := All (Imp (Le (Succ (shift_term s)) (Succ (Var 0)))
                                   (Le (shift_term s) (Var 0))).
Lemma reflects_issued s : ElementaryArithmetic.ElementaryArithmetic.derives [] (reflects s).
Proof. apply ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.reflects_all. Qed.
Theorem reflects_window r s v : read r v (reflects s)=true.
Proof.
 unfold reflects;apply all_read;intros x hx;rewrite imp_read;intros h.
 apply Nat.leb_le in h;apply Nat.leb_le;cbn [term_value extend] in *;lia.
Qed.
Definition handoff r s v := read (S r) (extend(S r)v)
 (Imp (Le (Succ (shift_term s)) (Succ (Var 0))) (Le (shift_term s) (Var 0))).
Theorem successor_use r s v : handoff r s v=true.
Proof. unfold handoff;apply (proj1(all_read _ _ _) (reflects_window (S r) s v));lia. Qed.
Print Assumptions selected.
Print Assumptions successor_use.
