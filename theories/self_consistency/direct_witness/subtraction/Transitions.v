(** Open beta equations of the generated register. The recursive calls
    here use the actual previous operation, with arbitrary register
    contents and arbitrary remaining arguments. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRFiniteTables.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Laws AddressLaws.
From DirectSubtraction Require Import Threshold.
Import Core CommonCodes FiniteTables.
Local Abbreviation r := (slot 0).
Local Abbreviation g := (slot 1).
Local Abbreviation x := (slot 2).
Local Abbreviation y := (slot 3).
Local Abbreviation d := (slot 4).
Local Abbreviation m := (slot 5).
Local Abbreviation b := (slot 6).
Definition flag (v:bool) := literal(point 2 (if v then 0 else 1)).
Local Abbreviation N := (Run.node_term · Run.empty · r).
Local Abbreviation G := (Shape.branch · Run.empty · r · Shape.leaf · g).
Definition dispatch op s a c := op · s · flag true · a · c.
Definition tick op a := op · flag false · flag false · a · a.
Lemma base_op : law (operation · Run.empty · Shape.leaf · d · m · x · y · b)
 (d · (x · b) · (m · (y · b) · Top)).
Proof. calc. Qed.
Lemma next_op : let op:=operation · r · g in
 law (operation · N · G · d · m · x · y · b)
 (dispatch op d (x · b)
  (dispatch op m (y · b) (dispatch op b (tick op (x · flag true))(x · flag true)))).
Proof. calc. Qed.
Lemma start0 : law(origin · Run.empty · Shape.leaf · b) Bottom. Proof. calc. Qed.
Lemma startS : law(origin · N · G · b)(origin · r · g). Proof. calc. Qed.
Lemma read0 : law(observe · Run.empty · Shape.leaf · x)(x · flag true). Proof. calc. Qed.
Lemma readS : law(observe · N · G · x)(observe · r · g · (x · flag false)). Proof. calc. Qed.
Lemma choose d : law(flag d · x · y)(if d then x else y). Proof. destruct d;calc. Qed.
Print Assumptions next_op.
Print Assumptions readS.
