(** A standard witness bound suffices to carry an existential polynomial
    presentation into the chosen nonstandard model. The same intrinsic
    equation compiles to the rank-nine PTS graph in EquationalGraph. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require DirectRFirstOrder.
From Hw Require Import Theories Syntax Hilbert HSetSemantics ArithmeticGraphs ArithmeticSemantics
 EARelationalSemantics SuperexponentialCut.
From Pi1Models Require Arithmetic Model Bounded Streams Filter Product.
From Pi1Reflection Require Guard.
From Pi1Stages Require EquationalGraph TowerMotive.
Module F := DirectRFirstOrder.FirstOrder.
Module E := EquationalGraph.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Fixpoint slot {k}(i:Fin k) : nat := match i with fzero=>0|fsucc j=>S(slot j) end.
Fixpoint term {k}(t:F.term k) : Hw.Syntax.term := match t with
 | F.variable i=>Var(slot i) | F.zero=>zero | F.successor a=>succ(term a)
 | F.addition a b=>add(term a)(term b) | F.multiplication a b=>mul(term a)(term b)
 end.
Lemma term_ok {k}(t:F.term k):term_wf TEA(term t)=true.
Proof. induction t;cbn;now rewrite ?IHt,?IHt1,?IHt2. Qed.

Fixpoint unbounded {k}(e:E.equation k) : formula := match e with
 | E.equal a b=>Eq(term a)(term b)
 | E.exists_number q=>Ex(unbounded q)
 end.
Fixpoint bounded_by {k}(e:E.equation k) cap : formula := match e with
 | E.equal a b=>Eq(term a)(term b)
 | E.exists_number q=>bounded_exists cap (bounded_by q (ren_term S cap))
 end.
Lemma small {k}(e:E.equation k):forall cap,bounded(bounded_by e cap).
Proof. induction e;intro cap;[constructor|apply bounded_exists_bounded,IHe]. Qed.
Lemma language {k}(e:E.equation k):forall cap,term_wf TEA cap=true->formula_wf TEA(bounded_by e cap)=true.
Proof.
 induction e;intros cap ok;cbn [bounded_by].
 - cbn;now rewrite !term_ok.
 - apply bounded_exists_language;[exact ok|apply IHe;now rewrite term_wf_ren].
Qed.

Local Abbreviation M := Arithmetic.model.
Lemma forget_bounds {k}(e:E.equation k)(classic:h_classical) : forall rho cap,
 er_formula_denote M rho(bounded_by e cap)->er_formula_denote M rho(unbounded e).
Proof.
 induction e;intros rho cap h;[exact h|].
 apply(proj2(er_ex_denote M classic rho _)),classic. intros no.
 apply h;intros x within yes;apply no;exists x;eapply IHe;apply yes.
Qed.

Lemma coordinates {k}(e:E.equation k)(classic:h_classical):forall rho,
 er_formula_denote M rho(unbounded e)-> Streams.large(Bounded.holds rho(unbounded e)).
Proof.
 induction e;intros rho h.
 - exact(proj1(Bounded.eq_truth rho _ _ (term_ok t)(term_ok t0)) h).
 - destruct(proj1(er_ex_denote M classic rho _) h) as [x yes].
   refine(Filter.map Streams.tests _ _ _ (IHe _ yes));intros i at_x.
   change (~forall v, ~formula_denote (extend_valuation v (Bounded.env rho i))(unbounded e)).
   intro none;apply(none (Arithmetic.val x i));exact (proj1(Bounded.extend_at rho x i _) at_x).
Qed.

(** In the graph applied to h and then y the most recent variable is y. *)
Definition tower := bounded_tower_formula (Var 1)(Var 0).
Definition sound_equation (e:E.equation 2) := forall rho,
 formula_denote rho(unbounded e)->formula_denote rho tower.
Definition bounded_witnesses (e:E.equation 2) cap := forall rho,
 formula_denote rho tower->formula_denote rho(bounded_by e cap).

Theorem agreement (classic:h_classical) e cap (legal:term_wf TEA cap=true)
 (sound:sound_equation e)(witnesses:bounded_witnesses e cap) rho :
 er_formula_denote M rho(unbounded e) <-> er_formula_denote M rho tower.
Proof.
 pose proof (Bounded.transfer classic tower (bounded_tower_formula_bounded _ _) rho
   (bounded_tower_formula_language (Var 1)(Var 0) eq_refl eq_refl)) as tower_truth.
 split.
 - intro h;apply tower_truth.
   exact(Filter.map Streams.tests _ _ (fun i=>sound (Bounded.env rho i))(coordinates e classic rho h)).
 - intro h;apply (forget_bounds e classic rho cap).
   apply(proj2(Bounded.transfer classic _ (small e cap) rho(language e cap legal))).
   exact(Filter.map Streams.tests _ _ (fun i=>witnesses (Bounded.env rho i))(proj1 tower_truth h)).
Qed.

Print Assumptions coordinates.
Print Assumptions agreement.

Lemma from_ea (classic:h_classical) (e:E.equation 2)
 (found:Provable TEA(Iff(unbounded e)tower)) N (laws:er_model N) rho:
 er_formula_denote N rho(unbounded e) <-> er_formula_denote N rho tower.
Proof. apply(proj1(er_iff_denote N classic rho _ _)),er_provable_sound;assumption. Qed.

Definition swap i := match i with 0=>1|1=>0|S(S j)=>S(S j) end.
Definition shell g :=
 All(All(TowerMotive.tests le add (fun _ _=>ren swap g) Imp Not
    (Var 3)(Var 2)(Var 1)(Var 0))).

Lemma concrete : shell tower = Product.motive.
Proof.
 unfold shell,tower,TowerMotive.tests.
 now rewrite bounded_tower_formula_ren.
Qed.

Lemma swap_agreement g (equiv:forall rho,er_formula_denote M rho g <-> er_formula_denote M rho tower) rho:
 er_formula_denote M rho(ren swap g) <-> er_formula_denote M rho(ren swap tower).
Proof. rewrite !er_formula_denote_ren by exact Arithmetic.algebra; apply equiv. Qed.

Theorem selects_standard (classic:h_classical) (e:E.equation 2)
 (equiv:forall rho,er_formula_denote M rho(unbounded e) <-> er_formula_denote M rho tower) x :
 er_formula_denote M (er_extend M x(fun _=>Arithmetic.diagonal)) (shell(unbounded e)) <->
 Guard.standard M x.
Proof.
 rewrite <-Product.defines_standard by exact classic;unfold Product.selected;rewrite <-concrete.
 unfold shell,TowerMotive.tests.
 split;intros holds y h small crosses.
 - intro hit;apply (holds y h small crosses). apply (proj2(swap_agreement _ equiv _));exact hit.
 - intro hit;apply (holds y h small crosses). apply (proj1(swap_agreement _ equiv _));exact hit.
Qed.
Print Assumptions from_ea.
Print Assumptions selects_standard.
