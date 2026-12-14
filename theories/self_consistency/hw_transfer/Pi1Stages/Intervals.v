(** A standard upper bound written using only the actual predicate language.
    Every new quantifier is bounded by the variable whose bound is tested. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax HSetSemantics EARelationalSemantics EARelationalModelLaws
 EARelationalRecurrences EANativeAddition EANativeOrder EANativeModelLaws EAAckermannNumerals
 EAProofNativeAtomsValues EANativeFiniteSemantics SumRelationalSemantics.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Fixpoint interval k i :=
 match k with
 | 0 => Rel1 0 (Var i)
 | S j => All(Imp(le(Var 0)(Var(S i)))
                (Imp(Not(Eq(Var 0)(Var(S i))))(interval j 0)))
 end.
Lemma bounded_interval k : forall i,bounded(interval k i).
Proof. induction k;intro i;cbn [interval];repeat constructor;auto. Qed.
Lemma language k : forall i,formula_wf TPred(interval k i)=true.
Proof. induction k;intro i;cbn [interval formula_wf term_wf];try rewrite IHk;reflexivity. Qed.
Lemma scope k : forall i n,i<n -> scoped n(interval k i)=true.
Proof.
 induction k;intros i n hi;cbn [interval scoped scoped_term le];repeat rewrite andb_true_iff;
 repeat split;try reflexivity;try(apply Nat.ltb_lt;lia);try(apply IHk;lia).
Qed.

Section Meaning.
Variable M : ea_rel_structure.
Variable classic : h_classical.
Variable HM : er_model M.
Let A:=er_model_algebra M HM.
Lemma meaning k : forall i rho,
 sum_rel_denote M(fun _=>True)rho(interval k i) <->
 exists j,j<=k /\ eaa_index_value M j(rho i).
Proof.
 induction k;intros i rho.
 - split;[intro z;exists 0;auto|intros [j [h z]];assert(j=0)by lia;now subst].
 - change((forall y:er_carrier M,True->er_order M y(rho i)-> ~er_equality M y(rho i)->
     sum_rel_denote M(fun _=>True)(er_extend M y rho)(interval k 0)) <-> exists j,j<=S k /\ eaa_index_value M j(rho i)).
   split.
   + intro guard;destruct(eaa_index_value_total M HM (S k))as [z hz].
     destruct(ean_order_total M classic HM (rho i) z)as [inside|outside].
     * exact(enfs_below_index M classic HM (S k) z (rho i) hz inside).
     * apply classic;intro absent.
       assert(ne:~er_equality M z(rho i)).
       { intro eq;apply absent;exists(S k);split;[lia|].
         apply(proj1 (eana_small_denote M rho (S k) (rho i))).
         apply(proj1(er_term_output_proper M A rho _ z (rho i) eq)).
         apply (proj2(eana_small_denote M rho (S k) z));exact hz. }
       destruct(proj1(IHk 0 (er_extend M z rho))(guard z I outside ne))as [j [small hj]].
       change(eaa_index_value M j z)in hj.
       pose proof(proj1(enfs_index_equal M HM j (S k) z z hj hz)(er_eq_refl M A z));lia.
   + intros [j [small hj]] y _ below ne.
     destruct(enfs_below_index M classic HM j (rho i)y hj below)as [l [lj hl]].
     apply(proj2(IHk 0 (er_extend M y rho)));exists l;split;[|exact hl].
     assert(l<>j)by(intro same;apply ne;apply(proj2(enfs_index_equal M HM l j y (rho i) hl hj));exact same).
     lia.
Qed.
End Meaning.
Print Assumptions meaning.
