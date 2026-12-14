(** Check finite open beta equations once and substitute arbitrary closed
    arguments. No conversion fuel depends on an input word. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectSymbolic Require Import Window Compare.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition first_op := close(nlams[(0,Run.C);(20,repeat_type(v 0))](first(v 20)))eq_refl.
Definition narrow_op := close(nlams[(0,Run.C);(20,repeat_type(Run.nodeN(NClosed Run.empty)(v 0)))](narrow(v 20)))eq_refl.
Definition tail_op := close(nlams[(0,Run.C);(25,vector(Run.nodeN(NClosed Run.empty)(v 0)))](tail(v 0)(v 25)))eq_refl.
Definition skip_op := close(nlams[(0,Run.C);(27,index(v 0));(24,B)](v 27))eq_refl.
Inductive expr := hole (i:Fin 12) | literal(t:closed_term) | call(f a:expr).
Coercion literal : closed_term >-> expr.
Infix "·" := call (at level 29, left associativity).
Fixpoint interpret {n} (rho:Fin 12->Term nat n)(e:expr) : Term nat n :=
 match e with hole i=>rho i|literal t=>lift_closed t|call f x=>app(interpret rho f)(interpret rho x) end.
Lemma natural {n} e f (H:interpret (@var nat 12) e =ᵝ interpret (@var nat 12) f) rho :
 interpret rho e =ᵝ @interpret n rho f.
Proof.
 pose proof(replace_equiv rho _ _ H) as E.
 assert(K:forall a,replace rho(interpret (@var nat 12)a)=interpret rho a).
 { induction a;cbn [interpret];[reflexivity|apply replace_lift_closed|rewrite replace_application,IHa1,IHa2;reflexivity]. }
 now rewrite !K in E.
Qed.
Definition law e f := forall {n} rho,interpret rho e =ᵝ @interpret n rho f.
Arguments law _ _ : clear implicits.
Ltac calc := cbv zeta;intros n rho;apply natural;apply(HeadConversionCheck.compare_sound 512);vm_compute;reflexivity.
Local Notation a := (hole fzero).
Local Notation b := (hole (fsucc fzero)).
Local Notation c := (hole (fsucc(fsucc fzero))).
Local Notation d := (hole (fsucc(fsucc(fsucc fzero)))).
Local Notation x := (hole (fsucc(fsucc(fsucc(fsucc fzero))))).
Local Notation y := (hole (fsucc(fsucc(fsucc(fsucc(fsucc fzero)))))).
Local Notation z := (hole (fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero))))))).
Local Notation u := (hole (fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero)))))))).
Local Notation node l r := (Run.node_term · l · r) (only parsing).
Local Notation gen l r p q := (Shape.branch · l · r · p · q) (only parsing).
Lemma rep0 : law (repeats · Run.empty · Shape.leaf · a · b) a. Proof. calc. Qed.
Lemma repS : law (repeats · (node a b) · (gen a b c d) · x · y) (repeats · b · d · x).
Proof. calc. Qed.
Lemma init0 : law (empty · Run.empty · Shape.leaf · a) (a · (point 4 2) · (point 4 2)).
Proof. calc. Qed.
Lemma initS : law (empty · (node a b) · (gen a b c d) · x) (empty · b · d · (x · (point 4 0))).
Proof. calc. Qed.
Lemma next0 : law (delta · Run.empty · Shape.leaf · a · b · c · d) (d · (point 4 1) · (point 4 1)).
Proof. calc. Qed.
Lemma nextS :
 let small:=narrow_op · b · x in let vec:=tail_op · b · z in
 law (delta · (node a b) · (gen a b c d) · x · y · z · u)
 (delta · b · d · small · y · vec · (u · (update · y · a · (vec · (first_op · b · small))))).
Proof. calc. Qed.
Lemma cut_index : law (narrow_op · a · b · c) (b · c · (point 4 0)). Proof. calc. Qed.
Lemma head_index : law (first_op · a · b · c) (b · c). Proof. calc. Qed.
Lemma cut_vector : law (tail_op · a · b · c) (b · (skip_op · a · c)). Proof. calc. Qed.
Lemma skip_index : law (skip_op · a · b · c) b. Proof. calc. Qed.
Lemma scan0 : law (scan · a · b · Run.empty · Shape.leaf) (empty · a · b).
Proof. calc. Qed.
Lemma scanS : law (scan · a · b · (node c d) · (gen c d x y))
 (delta · a · b · (repeats · a · b) · c · (scan · a · b · d · y)).
Proof. calc. Qed.
Lemma final : law (Compare.term · a · b · c · d)
 (scan · a · b · c · d · (first_op · a · (repeats · a · b)) · Top · Bottom · Top · Bottom).
Proof. calc. Qed.
Definition bit b := Run.quote(num(encode_bool b)).
Inductive order := shorter | longer | same_le | same_gt.
Definition position s := match s with shorter=>0|longer=>1|same_le=>2|same_gt=>3 end.
Definition represent s := point 4(position s).
Definition advance a b s := match s with shorter|longer=>s | _=>
 if Bool.eqb a b then s else if b then same_le else same_gt end.
Lemma updated a b s : app(app(app update(bit a))(bit b))(represent s) =ᵝ represent(advance a b s).
Proof. destruct a,b,s;apply(HeadConversionCheck.compare_sound 128);vm_compute;reflexivity. Qed.
Print Assumptions nextS.
Print Assumptions updated.
