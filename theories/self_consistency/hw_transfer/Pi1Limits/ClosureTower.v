(** Least closure among parameterized, bounded-definable binary predicates
    in the original EA model. Slot zero is the value; slot one is the index. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas SuperexponentialCut
 EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers EARelationalRecurrences
 EANativeInduction EANativeModelLaws EANativeAddition EANativeOrder EANativeCodingSyntax
 EANativeFieldSemantics EANativeFields EANativeTowerSemantics EANativeTower
 EANativeEvalTactics EAAckermannComprehensionAlgebra EAAckermannNumerals
 EASumAdditionLaws EABoundedReverseInduction.
Unset Implicit Arguments.

Definition bounded_binary M (P:er_carrier M -> er_carrier M -> Prop) :=
 exists f rho, delta0b TEA f=true /\ forall i x,
  er_formula_denote M (er_extend M x (er_extend M i rho)) f <-> P i x.

Definition intersection M n y := forall P, bounded_binary M P ->
 (forall z, er_zero M z -> P z z) ->
 (forall i si x ex, P i x -> er_successor M i si -> er_exponent M x ex -> P si ex) -> P n y.

Definition slots j := match j with 0=>0 | 1=>1 | S(S i)=>S(S(S(S(S(S i))))) end.
Definition prefix_formula f := bounded_exists (Var 1) (bounded_exists (Var 3)
 (And (Eq (Var 3)(add (Var 2)(Var 1)))
   (And (field_formula (Var 4)(Var 5)(Var 2)(Var 0)) (ren slots f)))).

Lemma prefix_bounded f : delta0b TEA f=true -> delta0b TEA(prefix_formula f)=true.
Proof.
 intros [wf bounded]%delta0b_correct;apply delta0b_correct;split.
 - unfold prefix_formula,bounded_exists,Ex,And;cbn [formula_wf];now rewrite formula_wf_ren,wf.
 - apply bounded_exists_bounded,bounded_exists_bounded,arithmetic_bounded_and;[constructor|].
   apply arithmetic_bounded_and;[apply field_formula_bounded|now apply bounded_ren].
Qed.

Section Model.
Context (M:ea_rel_structure) (classic:forall A:Prop, ~~A -> A) (hm:er_model M).
Let A:=er_model_algebra M hm.

Lemma binary_proper P (def:bounded_binary M P) i j x y :
 er_equality M i j -> er_equality M x y -> P i x -> P j y.
Proof.
 intros indices values. destruct def as (f & rho & _ & read).
 rewrite <-(read i x),<-(read j y). apply(proj1(er_formula_valuation_proper M A f
   (er_extend M x (er_extend M i rho)) (er_extend M y (er_extend M j rho))
   ltac:(intros [|[|k]];[exact values|exact indices|apply er_eq_refl,A]))).
Qed.

Definition prefix P n c w j := exists k x, er_addition M j k n /\ ean_field M c w j x /\ P k x.

Lemma definable P (def:bounded_binary M P) n c w : ean_bounded_definable M (prefix P n c w).
Proof.
 destruct def as (f & rho & bd & read).
 set(params:=er_extend M n (er_extend M c (er_extend M w rho))).
 exists(prefix_formula f),params;split;[now apply prefix_bounded|].
 intro j;set(tau:=er_extend M j params).
 unfold prefix_formula;rewrite(enc_bounded_exists_denote M classic A tau (Var 1) _ n (er_var_eval M A tau 1)).
 assert (inner:forall k, er_formula_denote M (er_extend M k tau) (bounded_exists (Var 3)
  (And (Eq (Var 3)(add (Var 2)(Var 1))) (And (field_formula (Var 4)(Var 5)(Var 2)(Var 0))
        (ren slots f)))) <->
    exists x,er_order M x c /\ er_addition M j k n /\ ean_field M c w j x /\ P k x).
 { intro k;rewrite(enc_bounded_exists_denote M classic A (er_extend M k tau) (Var 3) _ c
     (er_var_eval M A (er_extend M k tau) 3)).
   assert (body:forall x, let env:=er_extend M x (er_extend M k tau) in
     er_formula_denote M env (And (Eq (Var 3)(add (Var 2)(Var 1)))
       (And (field_formula (Var 4)(Var 5)(Var 2)(Var 0)) (ren slots f))) <->
     er_addition M j k n /\ ean_field M c w j x /\ P k x).
   { intros x env;rewrite !(er_and_denote M classic),
       (enc_eq_value M A env (Var 3) _ n (er_var_eval M A env 3)),
       (erv_binary M A env 0 (Var 2)(Var 1) j k n (er_var_eval M A env 2)(er_var_eval M A env 1)),
       (ean_field_denote M classic A env (Var 4) (Var 5) (Var 2) (Var 0) c w j x
         (er_var_eval M A env 4) (er_var_eval M A env 5) (er_var_eval M A env 2) (er_var_eval M A env 0)),
       (er_formula_denote_ren M A), <-(read k x).
     do 2 apply and_iff_compat_l. apply er_formula_valuation_proper;[exact A|].
     intros [|[|l]];apply er_eq_refl,A. }
   split; intros [x [bound hx]];exists x;split;[exact bound|apply(proj1(body x)),hx|
       exact bound|apply(proj2(body x)),hx]. }
 split.
 - intros [k [_ pk]]. destruct(proj1(inner k)pk) as (x & _ & sum & field & at_x).
   exists k,x;auto.
 - intros (k & x & sum & field & at_x). exists k;split;[exact(proj2(eas_add_bounds M classic hm j k n sum))|].
   apply(proj2(inner k));exists x;split;[exact(ean_field_bound M classic hm c w j x field)|auto].
Qed.

Theorem forward n y : ent_bounded_tower M n y -> intersection M n y.
Proof.
 intros (c & (z & sn & hz & _ & _ & start & _ & edges) & last & last_zero & finish) P def base step.
 assert (all:forall j, er_order M j n -> prefix P n c y j).
 { apply(ean_bounded_reverse_induction M classic hm _ n).
   - apply definable,def.
   - exists z,z;split.
     + exact(proj2(er_add_zero_iff M A (ean_model_base_laws M classic hm) n z n hz)(er_eq_refl M A n)).
     + split;[exact start|exact(base z hz)].
   - intros j sj inside next next_inside (k & x & sum & field & at_x).
     destruct(er_unary_total M A 0 k) as [sk succ_k].
     destruct(edges j sj inside next next_inside) as (u & v & _ & _ & fu & fv & exp).
     exists sk,v;split;[exact(proj1(eaa_add_shift M classic hm j sj k sk n next succ_k)sum)|].
     split;[exact fv|]. apply(step k sk x v at_x succ_k).
     exact(eaa_trace_edge_values M classic hm c y n y j sj x v edges inside next next_inside fv field). }
 destruct(all last (ean_zero_le M classic hm last n last_zero)) as (k & x & sum & field & prop).
 pose proof(proj1(er_add_zero_iff M A (ean_model_base_laws M classic hm) k last n last_zero)
   (ean_add_commutative M classic hm last k n sum)) as nk.
 exact(binary_proper P def k n x y (er_eq_sym M A n k nk)
   (ean_field_unique M classic hm c y last x y field finish) prop).
Qed.

Lemma tower_definable : bounded_binary M (ent_bounded_tower M).
Proof.
 exists(bounded_tower_formula (Var 1)(Var 0)),(fun _=>er_default M).
 split;[apply bounded_tower_formula_delta0;reflexivity|].
 intros i x;apply ent_bounded_tower_denote;try assumption;apply er_var_eval,A.
Qed.
Theorem agreement n y : ent_bounded_tower M n y <-> intersection M n y.
Proof.
 split;[apply forward|]. intro all;apply(all _ tower_definable).
 - apply ent_bounded_tower_zero;assumption.
 - intros i si x ex seen succ_i exp.
   exact(ent_bounded_tower_successor M classic hm i si x ex succ_i exp seen).
Qed.
End Model.
Print Assumptions forward.
Print Assumptions agreement.
