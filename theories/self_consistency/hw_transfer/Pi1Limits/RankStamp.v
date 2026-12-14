(** In the outer matrix slot 0 is the proof and slot 1 the stamped code.
    The local rank binder opens exactly the supplied rank graph at that proof. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
 EARelationalSemantics EARelationalModelLaws EARelationalRecurrences EANativeModelLaws
 EANativeCodingSyntax EAAckermannNumerals.
From Pi1Limits Require RankIteration RankPadding.
Unset Implicit Arguments.

Definition height stride overhead proof rank :=
 add (add (mul (RankPadding.coefficient stride) rank) proof) (RankPadding.coefficient overhead).
Definition stamp stride overhead proof rank :=
 let h:=height stride overhead proof rank in add h h.
Definition rank_slots i :=
 match i with 0=>1 | 1=>0 | S(S j)=>S(S(S j)) end.
Definition rank_witness stride overhead graph :=
 And (ren rank_slots graph) (Eq (Var 2) (stamp stride overhead (Var 1) (Var 0))).
Definition matrix stride overhead refutes graph :=
 And (ren RankPadding.skip refutes)
     (bounded_exists (Var 0) (rank_witness stride overhead graph)).

Lemma syntax stride overhead refutes graph
 (ref_bd:delta0b TEA refutes=true) (ref_sc:scoped 1 refutes=true)
 (rank_bd:delta0b TEA graph=true) (rank_sc:scoped 2 graph=true):
 delta0b TEA (matrix stride overhead refutes graph)=true /\
 scoped 2 (matrix stride overhead refutes graph)=true.
Proof.
 destruct(proj1(delta0b_correct TEA _) ref_bd) as [wf body].
 destruct(proj1(delta0b_correct TEA _) rank_bd) as [wg rg].
 assert (nw:forall n,term_wf TEA(RankPadding.coefficient n)=true) by (induction n;cbn;auto).
 assert (ns:forall n,scoped_term 3(RankPadding.coefficient n)=true) by (induction n;cbn;auto).
 assert (rs:scoped 3(ren rank_slots graph)=true).
 { apply(scoped_ren 2);[intros [|[|i]] fit;cbn;lia|exact rank_sc]. }
 assert (bs:scoped 2(ren RankPadding.skip refutes)=true).
 { apply(scoped_ren 1);[intros [|i] fit;cbn;lia|exact ref_sc]. }
 split.
 - apply delta0b_correct;split.
   + unfold matrix,rank_witness,And,bounded_exists,Ex,stamp,height;
       cbn [formula_wf term_wf add mul le];now rewrite !formula_wf_ren,wf,wg,!nw.
   + apply arithmetic_bounded_and;[now apply bounded_ren|].
     apply bounded_exists_bounded,arithmetic_bounded_and;[now apply bounded_ren|constructor].
 - unfold matrix,And;cbn [scoped];rewrite bs;cbn [andb].
   apply bounded_exists_scoped;[reflexivity|]. unfold rank_witness,And,stamp,height;
     cbn [scoped scoped_term add mul];now rewrite rs,!ns.
Qed.

Definition figures M stride overhead p r n y := exists k c j s,
 eaa_index_value M stride k /\ eaa_index_value M overhead c /\
 er_multiplication M k r j /\ er_addition M j p s /\ er_addition M s c n /\ er_addition M n n y.

Section Meaning.
Context (M:ea_rel_structure) (classic:forall P:Prop, ~~P -> P) (hm:er_model M).
Let A:=er_model_algebra M hm.

Lemma total stride overhead p r : exists n y, figures M stride overhead p r n y.
Proof.
 destruct(eaa_index_value_total M hm stride) as [k hk].
 destruct(eaa_index_value_total M hm overhead) as [c hc].
 destruct(er_binary_total M A 1 k r) as [j prod].
 destruct(er_binary_total M A 0 j p) as [s sum].
 destruct(er_binary_total M A 0 s c) as [n size].
 destruct(er_binary_total M A 0 n n) as [y dbl].
 exists n,y,k,c,j,s;auto 8.
Qed.

Lemma numeral rho k v : eaa_index_value M k v -> er_term_denote M rho (RankPadding.coefficient k) v.
Proof.
 revert v;induction k;intros v value;[exact value|].
 destruct value as [u [prev next]]. exact(er_fn1_eval M rho 0 _ u v (IHk u prev) next).
Qed.

Lemma stamp_value stride overhead rho tp tr p r n y
 (pp:er_term_denote M rho tp p)(rr:er_term_denote M rho tr r)
 (data:figures M stride overhead p r n y):
 er_term_denote M rho (stamp stride overhead tp tr) y.
Proof.
 destruct data as (k & c & j & s & hk & hc & prod & sum & size & twice).
 pose proof(er_fn2_eval M rho 1 _ _ k r j (numeral rho stride k hk) rr prod) as a.
 pose proof(er_fn2_eval M rho 0 _ _ j p s a pp sum) as b.
 pose proof(er_fn2_eval M rho 0 _ _ s c n b (numeral rho overhead c hc) size) as h.
 exact(er_fn2_eval M rho 0 _ _ n n y h h twice).
Qed.

Lemma decode stride overhead refutes graph rho p y :
 er_formula_denote M (er_extend M p (er_extend M y rho)) (matrix stride overhead refutes graph) <->
 er_formula_denote M (er_extend M p rho) refutes /\
 exists r n, er_order M r p /\ RankIteration.row M graph rho r p /\ figures M stride overhead p r n y.
Proof.
 set(tau:=er_extend M p (er_extend M y rho)).
 unfold matrix;rewrite(er_and_denote M classic),(er_formula_denote_ren M A).
 assert (test:er_formula_denote M (fun i=>tau (RankPadding.skip i)) refutes <->
              er_formula_denote M (er_extend M p rho) refutes).
 { apply er_formula_valuation_proper;[exact A|]. intros [|i];apply er_eq_refl,A. }
 rewrite test,(enc_bounded_exists_denote M classic A tau (Var 0) _ p (er_var_eval M A tau 0)).
 assert (row:forall r,er_formula_denote M (er_extend M r tau)(rank_witness stride overhead graph) <->
    RankIteration.row M graph rho r p /\ exists n,figures M stride overhead p r n y).
 { intro r;set(env:=er_extend M r tau). unfold rank_witness;rewrite(er_and_denote M classic),(er_formula_denote_ren M A).
   assert (gr:er_formula_denote M (fun i=>env(rank_slots i)) graph <-> RankIteration.row M graph rho r p).
   { apply er_formula_valuation_proper;[exact A|]. intros [|[|i]];apply er_eq_refl,A. }
   rewrite gr. destruct(total stride overhead p r) as (n & y' & fig).
   rewrite(er_eq_values M A env _ _ y y' (er_var_eval M A env 2)
      (stamp_value stride overhead env _ _ p r n y' (er_var_eval M A env 1)(er_var_eval M A env 0) fig)).
   split.
   - intros [g eq]. split;[exact g|]. exists n.
     destruct fig as (k & c & j & s & hk & hc & prod & sum & size & twice).
     exists k,c,j,s;repeat split;try assumption.
     exact(proj2(er_binary_proper M A 0 n n n n y y' (er_eq_refl M A n)(er_eq_refl M A n)eq) twice).
   - intros [g [v chosen]]. split;[exact g|].
     exact(er_term_unique M A env _ y y'
       (stamp_value stride overhead env _ _ p r v y (er_var_eval M A env 1)(er_var_eval M A env 0) chosen)
       (stamp_value stride overhead env _ _ p r n y' (er_var_eval M A env 1)(er_var_eval M A env 0) fig)). }
 split.
 - intros [bad [r [small seen]]]. destruct(proj1(row r)seen) as [g [n fig]].
   split;[exact bad|exists r,n;auto].
 - intros [bad (r & n & small & g & fig)]. split;[exact bad|].
   exists r;split;[exact small|]. apply(proj2(row r));split;[exact g|now exists n].
Qed.
End Meaning.
Print Assumptions syntax.
Print Assumptions decode.
