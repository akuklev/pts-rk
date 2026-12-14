(** The same rank used by the entry proof pays for all recursive steps.
    The fixed overhead counts exponentiations needed to open the input. *)
From Hw Require Import Theories Syntax HSetSemantics EARelationalSemantics EARelationalModelLaws
 EANativeOrder EANativeAddition EANativeFieldSemantics EANativeFields EANativeTowerSemantics
 EAAckermannNumerals EASumAdditionLaws EASumSemantics.
From Pi1Reification Require Cuts.
From Pi1Limits Require RankBudget RankIteration RankPadding RankStamp.
Unset Implicit Arguments.

Definition entry M check rho overhead p r := exists q cap,
 RankBudget.powers M overhead p cap /\ er_order M q cap /\ RankIteration.row M check rho r q.

Theorem on_tower M (classic:h_classical)(hm:er_model M) stride overhead check rho p r n y z top
 (small:delta0b TEA check=true)(fig:RankStamp.figures M stride overhead p r n y)
 (tower:ent_bounded_tower M n top)(input:entry M check rho overhead p r)
 (step:RankIteration.one_rank M check rho stride)(zero:er_zero M z):
 exists out,er_order M out top /\ RankIteration.row M check rho z out.
Proof.
 destruct fig as (k & c & j & s & hk & hc & index & sum & size & half).
 destruct input as (q & cap & cost & qfit & seen).
 destruct(ean_add_associative M classic hm p j c s n (ean_add_commutative M classic hm j p s sum) size)
    as [offset [jo po]].
 pose proof(ean_add_commutative M classic hm p offset n po) as gap.
 pose proof(proj1(eas_add_bounds M classic hm offset p n gap)) as on.
 pose proof(ean_order_transitive M classic hm j offset n (proj1(eas_add_bounds M classic hm j c offset jo)) on) as jn.
 assert (open_at:forall table, ent_tower_edges M table top n top ->
    exists v q,ean_field M table top j v /\ er_order M q v /\ RankIteration.row M check rho r q).
 { intros table edges.
   destruct(ean_field_total M classic hm table top offset) as [base [_ fb]].
   destruct(ean_field_total M classic hm table top j) as [v [_ fv]].
   pose proof(RankBudget.remaining M classic hm table top n top edges offset p base gap fb) as seed.
   pose proof(RankBudget.block M classic hm table top n top edges overhead j offset base v
      (eaa_index_span_add M classic hm overhead c j offset hc jo) on fb fv) as block.
   exists v,q;split;[exact fv|]. split;[|exact seen].
   exact(ean_order_transitive M classic hm q cap v qfit
     (RankBudget.powers_order M classic hm overhead p base cap v seed cost block)). }
 exact(RankIteration.descend M classic hm check rho small stride k r j n top z hk index jn tower zero open_at step).
Qed.
Print Assumptions on_tower.
