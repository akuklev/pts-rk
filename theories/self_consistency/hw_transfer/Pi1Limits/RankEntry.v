(** Allow a Hilbert-to-sequent expansion before the rank walk. Two tower
    edges pay for the expansion. The padding stays 10*p when the stride
    is four and the expansion satisfies the two bounds in RankExpansion.entry. *)
From Hw Require Import Syntax Theories Hilbert HSetSemantics EARelationalSemantics
 EARelationalModelLaws EARelationalRecurrences EANativeModelLaws EANativeOrder
 EANativeAddition EANativeDivision EANativeCodingAlgebra EANativeFields
 EANativeTowerSemantics EAAckermannNumerals EASumAdditionLaws EASumSemantics.
From Pi1Reification Require Cuts.
From Pi1Limits Require RankBudget RankIteration RankPadding RankDenial.
Unset Implicit Arguments.

Definition opened M check rho p k jp := exists rank jr first second q e ee,
 er_multiplication M k rank jr /\ er_successor M jr first /\ er_successor M first second /\
 er_order M second jp /\ er_exponent M p e /\ er_exponent M e ee /\ er_order M q ee /\
 RankIteration.row M check rho rank q.

Section Entry.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M).
Let A:=er_model_algebra M hm.

Theorem run stride check rho p k jp n y z (bd:delta0b TEA check=true)
 (fig:RankPadding.figures M stride p k jp n y) two (inside:eas_domain M (Cuts.domain two)y)
 (entry:opened M check rho p k jp)(step:RankIteration.one_rank M check rho stride)
 (zero:er_zero M z):
 exists top q,ent_bounded_tower M n top /\ er_order M q top /\ RankIteration.row M check rho z q.
Proof.
 destruct fig as [digit [prod [sum half]]].
 destruct entry as (rank & jr & first & second & q & e & ee & prod_r & s1 & s2 & space & e1 & e2 & size & row).
 destruct(RankPadding.tower_on_half M classic hm two n y half inside) as [top tower].
 pose proof(proj1(eas_add_bounds M classic hm jp p n sum)) as jpn.
 pose proof(ean_order_transitive M classic hm second jp n space jpn) as second_n.
 pose proof(ean_order_transitive M classic hm first second n (ean_successor_le M classic hm first second s2) second_n) as first_n.
 pose proof(ean_order_transitive M classic hm jr first n (ean_successor_le M classic hm jr first s1) first_n) as jr_n.
 assert(start:forall c,ent_tower_edges M c top n top ->
    exists v q, EANativeFieldSemantics.ean_field M c top jr v /\ er_order M q v /\ RankIteration.row M check rho rank q).
 { intros c edges.
   destruct(ean_field_total M classic hm c top second) as [base [_ fb]].
   destruct(ean_field_total M classic hm c top first) as [middle [_ fm]].
   destruct(ean_field_total M classic hm c top jr) as [last [_ fl]].
   destruct(ean_add_interval M classic hm second n second_n) as [avail gap].
   destruct(er_binary_total M A 0 second p) as [need pay].
   assert (need_n:er_order M need n).
   { exact(proj1(eas_add_order M classic hm p second need jp n
       (ean_add_commutative M classic hm second p need pay)
       (ean_add_commutative M classic hm jp p n sum)) space). }
   pose proof(ean_order_transitive M classic hm p avail base
      (proj2(eas_add_order M classic hm second p need avail n pay gap) need_n)
      (RankBudget.remaining M classic hm c top n top edges second avail base gap fb)) as paid.
   pose proof(eaa_trace_edge_values M classic hm c top n top first second base middle edges first_n s2 second_n fm fb) as exp1.
   pose proof(eaa_trace_edge_values M classic hm c top n top jr first middle last edges jr_n s1 first_n fl fm) as exp2.
   exists last,q;split;[exact fl|]. split;[|exact row].
   exact(ean_order_transitive M classic hm q ee last size
     (ean_exponent_monotone M classic hm e middle ee last e2 exp2
       (ean_exponent_monotone M classic hm p base e middle e1 exp1 paid))). }
 destruct(RankIteration.descend M classic hm check rho bd stride k rank jr n top z
   digit prod_r jr_n tower zero start step) as [out [fee result]].
 exists top,out;auto.
Qed.
End Entry.

Theorem guarded (classic:h_classical) stride check bad (bc:delta0b TEA check=true)
 (bd:delta0b TEA bad=true)(sc:scoped 1 bad=true)
 (expand:forall M,er_model M -> forall rho p k jp, er_formula_denote M (er_extend M p rho) bad ->
    eaa_index_value M stride k -> er_multiplication M k p jp -> opened M check rho p k jp)
 (step:forall M,er_model M -> forall rho,RankIteration.one_rank M check rho stride)
 (cut_free:forall M,er_model M -> forall rho z q, er_zero M z -> ~RankIteration.row M check rho z q)
 two : Provable TEA(Cuts.on_cut two (RankDenial.sentence stride bad)).
Proof.
 apply(RankDenial.guarded_by classic stride bad bd sc two);intros M hm y rho inside counter.
 destruct(proj1(RankPadding.decode M classic hm stride bad y rho) counter) as (p & k & jp & n & fig & seen).
 destruct(er_zero_total M (er_model_algebra M hm)) as [z hz].
 destruct(run M classic hm stride check rho p k jp n y z bc fig two inside
    (expand M hm rho p k jp seen (proj1 fig)(proj1(proj2 fig))) (step M hm rho) hz)
    as (top & q & tower & size & row). exact(cut_free M hm rho z q hz row).
Qed.
Print Assumptions run.
Print Assumptions guarded.
