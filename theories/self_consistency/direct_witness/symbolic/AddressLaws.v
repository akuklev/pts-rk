From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Address Laws.
Import Core CommonCodes ListNotations.
Local Abbreviation v := NVar.
Definition first_op := close(nlams[(10,NSort 0);(0,Run.C);(20,constants(v 0))](constant_head(v 20)))eq_refl.
Definition narrow_op := close(nlams[(10,NSort 0);(11,X);(0,Run.C);(20,constants(Run.nodeN(NClosed Run.empty)(v 0)))](smaller(v 20)))eq_refl.
Definition tail_op := close(nlams[(10,NSort 0);(0,Run.C);(25,vec(Run.nodeN(NClosed Run.empty)(v 0)))](suffix(v 0)(v 25)))eq_refl.
Definition skip_op := close(nlams[(10,NSort 0);(0,Run.C);(27,idx(v 0));(24,X)](v 27))eq_refl.
Definition truebit b := literal(Run.quote(num(encode_bool b))).
Definition proofbit b := literal(Shape.provide(num(encode_bool b))).
Fixpoint position n : nat->Fin (S n) := match n with
 |0=>fun _=>fzero|S k=>fun i=>match i with 0=>fzero|S j=>fsucc(position k j)end end.
Definition slot i := hole(position 11 i).
Local Abbreviation node l r := (Run.node_term · l · r).
Local Abbreviation gen l r p q := (Shape.branch · l · r · p · q).
Local Abbreviation x := (slot 0).
Local Abbreviation z := (slot 1).
Local Abbreviation h := (slot 2).
Local Abbreviation r := (slot 3).
Local Abbreviation g := (slot 4).
Local Abbreviation c := (slot 5).
Local Abbreviation l := (slot 6).
Local Abbreviation t := (slot 7).
Local Abbreviation i := (slot 8).
Lemma rep0 : law (repeated · x · Run.empty · Shape.leaf · z · t) z. Proof. calc. Qed.
Lemma repS b : law (repeated · x · (node (truebit b) r) · (gen (truebit b) r (proofbit b) g) · z · t)
 (repeated · x · r · g · z).
Proof. destruct b;calc. Qed.
Lemma init0 : law (zeros · x · z · h · Run.empty · Shape.leaf · i) (i · z · z). Proof. calc. Qed.
Lemma initS b : law (zeros · x · z · h · (node (truebit b) r) · (gen (truebit b) r (proofbit b) g) · i)
 (zeros · x · z · h · r · g · (i · z)).
Proof. destruct b;calc. Qed.
Lemma next0 : let hd:=first_op · x · Run.empty · c in let v:=h · (l · hd) · (t · hd) in
 law (Address.fork · x · z · h · Run.empty · Shape.leaf · c · l · t · i) (i · v · v).
Proof. calc. Qed.
Lemma nextS b : let small:=narrow_op · x · z · r · c in
 let lv:=tail_op · x · r · l in let rv:=tail_op · x · r · t in
 let hd:=first_op · x · r · small in
 law (Address.fork · x · z · h · (node (truebit b) r) · (gen (truebit b) r (proofbit b) g) · c · l · t · i)
 (Address.fork · x · z · h · r · g · small · lv · rv · (i · ((if b then rv else lv) · hd))).
Proof. destruct b;calc. Qed.
Lemma cut_index : law (narrow_op · x · z · r · c · t) (c · t · z). Proof. calc. Qed.
Lemma head_index : law (first_op · x · r · c · t) (c · t). Proof. calc. Qed.
Lemma cut_vector : law (tail_op · x · r · l · i) (l · (skip_op · x · r · i)). Proof. calc. Qed.
Lemma skip_index : law (skip_op · x · r · i · t) i. Proof. calc. Qed.
Definition params := (Address.carrier · x · r, zeros · x · z · h · r · g,
 Address.fork · x · z · h · r · g · (repeated · x · r · g)).
Definition observe j := let '(A,a,f):=params in j · A · a · f.
Lemma observe0 : law (observe Algebra.empty) (zeros · x · z · h · r · g). Proof. calc. Qed.
Lemma observeS : law (observe(Algebra.fork_term · l · t))
 ((snd params) · (observe l) · (observe t)). Proof. calc. Qed.
Lemma final : law (read · r · g · l · x · z · h) (observe l · (first_op · x · r · (repeated · x · r · g))).
Proof. calc. Qed.
Print Assumptions nextS.
Print Assumptions final.
