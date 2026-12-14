(** The same four numbers encode the variable part of the proof for either
    theory. The QP reader checks its fixed earlier segment before exporting
    Q7. In particular the EA implication quantifies over nonstandard codes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories Hilbert HSetSemantics EARelationalSemantics
 EARelationalModelLaws EAModelCompleteness EAPredicateCut EAPredicateNormalization
 EAInterpretation EASumSemantics SuperexponentialCut.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierMatrix QVerifierSegment.
From Pi1Limits Require ShortcutTuple.
From Pi1Reflection Require StandardPart.
From Pi1Reification Require Cuts.
Import ListNotations.
Unset Implicit Arguments.

Lemma shape qp : formula_wf TEA (refutes qp)=true /\ scoped 4 (refutes qp)=true /\ pure(refutes qp)=true.
Proof. destruct qp;vm_compute;auto. Qed.
Lemma delta qp : delta0b TEA (refutes qp)=true.
Proof. apply delta0b_correct;split;[exact(proj1(shape qp))|apply bounded_refutes]. Qed.

Section Model.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M).
Let A:=er_model_algebra M hm.

Lemma any_rule cs rho : er_formula_denote M rho (options cs) <->
 exists c,In c cs /\ er_formula_denote M rho (application c).
Proof.
 induction cs as [|c cs IH].
 - split;[intro false;exfalso;apply false|intros [r [[] _]]].
   destruct(er_zero_total M A) as [z hz];exists z,z;repeat split;try assumption;apply er_eq_refl,A.
 - change (er_formula_denote M rho (Or (application c) (options cs)) <->
    exists r,In r (c::cs) /\ er_formula_denote M rho (application r)).
   rewrite(er_or_denote M classic),IH. split.
   + intros [first|[r [hr yes]]];[exists c;split;[left|];auto|exists r;split;[right|];assumption].
   + intros [r [[<-|later] ok]];[left;exact ok|right;exists r;auto].
Qed.

Lemma line_simulation rho : er_formula_denote M rho source_line -> er_formula_denote M rho target_line.
Proof.
 intros source_ok;apply(proj1(any_rule source rho)) in source_ok as [c [present ok]].
 unfold target_line;rewrite predecessor_proof,(er_or_denote M classic).
 apply in_app_iff in present as [shared|[<-|[]]].
 - left;apply(proj2(any_rule target rho));exists c;split;[now apply in_or_app;left|exact ok].
 - right;exact(proj1(proj1(er_and_denote M classic _ _ _)ok)).
Qed.

Theorem same_table rho : er_formula_denote M rho (refutes false) -> er_formula_denote M rho (refutes true).
Proof.
 unfold refutes,trace. rewrite !er_and_denote by exact classic.
 intros [last checked];split;[exact last|].
 intros i hi;apply line_simulation,(checked i hi).
Qed.

Definition finite_slot i:= if i <? 4 then i else 0.
Lemma finite_slot_lt i:finite_slot i<4.
Proof. unfold finite_slot;destruct(i<?4)eqn:fit;[now apply Nat.ltb_lt|lia]. Qed.
Lemma restrict_env f rho (sc:scoped 4 f=true) :
 er_formula_denote M rho f <-> er_formula_denote M (fun i=>rho(finite_slot i)) f.
Proof.
 assert(eqf:ren finite_slot f=f).
 { rewrite ren_as_subst. rewrite <-(subst_id f) at 2;apply(subst_ext_scoped 4);[|exact sc].
   intros i hi;unfold finite_slot;now rewrite(proj2(Nat.ltb_lt _ _)hi). }
 pose proof(er_formula_denote_ren M A rho finite_slot f) as E;now rewrite eqf in E.
Qed.

Theorem read_in_cut D (cut:semiring M D) rho (fit:epn_values_in M D 4 rho)
 (base:{x|D x}) :
 exists sigma:er_valuation (segment M D base),
 (forall i,i<4 -> proj1_sig(sigma i)=rho i) /\
 (er_formula_denote (segment M D base) sigma (refutes true) <-> er_formula_denote M rho (refutes true)).
Proof.
 set(sigma:=fun i=>exist D (rho(finite_slot i)) (fit _ (finite_slot_lt i))).
 exists sigma;split.
 - intros i hi;change (rho(finite_slot i)=rho i). unfold finite_slot;now rewrite(proj2(Nat.ltb_lt _ _)hi).
 - destruct(shape true) as [_ [sc polynomial]].
   eapply iff_trans;[apply(agreement M classic hm D cut base _ (bounded_refutes true) polynomial
      sigma (fun i=>rho(finite_slot i)));intro i;reflexivity|].
   symmetry;exact(restrict_env _ rho sc).
Qed.
End Model.

Theorem ordinary_implication (classic:h_classical) :
 Provable TEA (Imp (ordinary true) (ordinary false)).
Proof.
 apply(@ea_model_semantic_completeness classic).
 - change (formula_wf TEA (refutes true) && formula_wf TEA (refutes false)=true).
   now rewrite(proj1(shape true)),(proj1(shape false)).
 - change (scoped 4 (refutes true) && scoped 4 (refutes false)=true).
   now rewrite(proj1(proj2(shape true))),(proj1(proj2(shape false))).
 - intros M hm rho all b i d c yes.
   apply(all b i d c),(same_table M classic hm _ yes).
Qed.

Definition padded:=ShortcutTuple.sentence 4 (refutes false).
Theorem ordinary_read (classic:h_classical):
 Provable TEA (Iff (StandardPart.flat padded) (ordinary false)).
Proof. apply(ShortcutTuple.ordinary classic 4 _ (delta false) (proj1(proj2(shape false)))). Qed.

Theorem guarded (classic:h_classical)
 (local:forall M,er_model M -> forall b a,
   er_exponent M b a -> eas_domain M superexp_cut_template a ->
   exists (D:er_carrier M->Prop) (cut:semiring M D) (live:D b),
    forall sigma:er_valuation (segment M D (exist D b live)),
      ~er_formula_denote (segment M D (exist D b live)) sigma (refutes true))
 two : Provable TEA (Cuts.on_cut two padded).
Proof.
 apply(ShortcutTuple.guarded classic 4 _ (delta false)(proj1(proj2(shape false)))).
 intros M hm b a power height;destruct(local M hm b a power height) as (D & cut & live & safe).
 exists D;split;[apply(initial M D cut)|]. split;[exact live|].
 intros rho fit old;destruct(read_in_cut M classic hm D cut rho fit (exist D b live)) as [sigma [_ eqv]].
 apply(safe sigma),(proj2 eqv),(same_table M classic hm rho old).
Qed.

Print Assumptions same_table.
Print Assumptions read_in_cut.
Print Assumptions ordinary_implication.
Print Assumptions ordinary_read.
Print Assumptions guarded.
