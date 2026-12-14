(** Rule 12's literal original guard vector suffices to construct the full
    right-codomain site at a uniform height. *)
From SubstitutionBinders Require Import Ops.
From BinderConstruction Require Sites Names RawRows Geometry SourceTree PhysicalCut ChangedBinder RightCodomain.
From SignedPacket Require Graft.
From RetainedCut Require Seed Cut.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticOperationLeaves ArithmeticHornProofs ArithmeticCheckerRules
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticCallArguments ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation U:=(unary TSort).
Local Abbreviation one:=(Succ Zero).
Local Opaque Seed.pad Sites.booked.
Definition levels:=(Sites.levels+14)%nat.
Definition guards R Q z:=values (predicate R (Succ Q)) (map(subst_term z)(ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_product_equality)).
Definition data (z pd pb:nat->term) dd X Y K1 :=
 RightCodomain.slots (z 2)(z 0)(z 3) dd (z 1)(z 4)(z 5)(z 8)(z 10) X Y (z 7)(z 9) K1 pd pb.
Definition cap G Q : derives G(Le(Sites.booked(Seed.pad Q))(iterate levels Q)).
Proof. unfold levels;rewrite iterate_add;eapply transitive;[apply Sites.price|apply monotone,Seed.ceiling]. Qed.
Lemma guard_rows G R Q z (h:derives G(guards R Q z)) : derives G(Geometry.all_rows R Q
 [(Natural,[z 0;z 2]);(Context,[z 2;z 1]);(Scope,[z 2;z 4]);(Scope,[z 2;z 5]);
  (Scope,[Succ(z 2);z 6]);(Scope,[Succ(z 2);z 7]);(Natural,[z 8;z 10]);(Natural,[z 9;z 11]);
  (Natural,[z 3;Succ(z 2)]);(Maximum,[Succ(z 10);z 11;z 12]);(Natural,[z 13;z 12])]).
Proof. unfold guards in h;cbn [ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerProgram.make ArithmeticHornProofs.premises map] in h.
 unfold Geometry.all_rows;cbn[map fst snd formulas]. unfold values in h;cbn [formulas map] in h.
 rewrite !ArithmeticCallSyntax.invoke_subst,!predicate_inst in h;exact h.
Qed.
Lemma base G Q R T z pd pb (md:derives G(model Q R (Succ Q)))
 (mid:derives G(model(Seed.pad Q)T(Succ(Seed.pad Q)))) (h:derives G(guards R Q z)):
 derives G(Geometry.depths T (Seed.pad Q)(data z pd pb Zero Zero Zero Zero)).
Proof.
 pose(rows:=guard_rows _ _ _ _ h).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G Q (Seed.pad Q) R T op xs (Graft.width _ _) md mid).
 unfold Geometry.depths,Geometry.roots,Geometry.all_rows;cbn [map fst snd formulas].
 do 10(apply and_intro;[first[apply copy;first[slot 0 rows|slot 1 rows|slot 2 rows|slot 3 rows|slot 5 rows|slot 6 rows|slot 8 rows]|
   eapply (Seed.leaf G Q T (Succ(z 2))(z 9)(z 11));[exact mid|apply copy;slot 7 rows|
    exact(Graft.field _ _ _ _ _ 1 ltac:(slot 8 rows))|exact(Graft.field _ _ _ _ _ 0 ltac:(slot 7 rows))]]|]).
 apply eq_reflexivity.
Qed.
Lemma canonical G W S z pd pb a (md:derives G(model W S (Succ W)))
 (h:derives G(RawRows.site S W (Names.fill(data z pd pb Zero Zero Zero Zero)a))):
 derives G(RawRows.site S W (data z pd pb (a 0)(a 1)(a 2)(a 3))).
Proof.
 pose(first:=and_left _ _ _ h). pose(second:=and_right _ _ _ h).
 pose(sf:=ltac:(slot 12 first):derives G(fact S (Succ W) Shift[one;U(z 9);a 5])).
 pose(eq:=ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ md sf).
 pose(sub:=ltac:(slot 8 second):derives G(fact S (Succ W) Substitute[Zero;ChangedBinder.newest;a 5;U(z 9)])).
 assert(sh:derives G(fact S (Succ W) Shift[one;U(z 9);U(z 9)]))
  by (eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|exact eq|exact sf]).
 assert(can:derives G(fact S (Succ W) Substitute[Zero;ChangedBinder.newest;U(z 9);U(z 9)]))
  by (eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact eq|apply eq_reflexivity|exact sub]).
 apply and_intro.
 - unfold SourceTree.rows,SourceTree.syntax_rows;cbn [map fst snd formulas].
   Ltac first_rows rows := first[slot 0 rows|slot 1 rows|slot 2 rows|slot 3 rows|slot 4 rows|slot 5 rows|slot 6 rows|
     slot 7 rows|slot 8 rows|slot 9 rows|slot 10 rows|slot 11 rows|slot 12 rows|slot 13 rows|slot 14 rows|
     slot 15 rows|slot 16 rows|slot 17 rows|slot 18 rows|slot 19 rows|slot 20 rows].
   do 21(apply and_intro;[first[exact sh|first_rows first]|]);apply eq_reflexivity.
 - unfold PhysicalCut.guards,PhysicalCut.sites;cbn [map fst snd formulas].
   do 9(apply and_intro;[first[exact can|first_rows second]|]);apply eq_reflexivity.
Qed.
Lemma copy_site G V R W S v (md:derives G(model V R (Succ V))) (big:derives G(model W S (Succ W)))
 (le:derives G(Le V W)) (h:derives G(RawRows.site R V v)):derives G(RawRows.site S W v).
Proof. apply and_intro.
 - exact(Geometry.promote _ _ _ _ _ (SourceTree.syntax_rows v) le md big (and_left _ _ _ h)).
 - exact(PhysicalCut.copy_guards _ _ _ _ _ _ md big le (and_right _ _ _ h)).
Qed.
Lemma data_move z pd pb f i : acted f (data z pd pb Zero Zero Zero Zero) i =
 data (acted f z)(acted f pd)(acted f pb) Zero Zero Zero Zero i.
Proof.
 do 22 (destruct i as [|i];[first[reflexivity|apply ArithmeticArgumentPruning.unary_rename]|]).
 destruct i;reflexivity.
Qed.
Lemma filled_agree v u a i (eq:forall j,v j=u j):Names.fill v a i=Names.fill u a i.
Proof. do 19(destruct i as [|i];[first[reflexivity|apply eq]|]);destruct i;apply eq. Qed.
Lemma models G Q Z (use:forall J f T M,ext G J f->
 derives J(model(Seed.pad(rn f Q))T(Succ(Seed.pad(rn f Q))))->
 derives J(model(Sites.booked(Seed.pad(rn f Q)))M(Succ(Sites.booked(Seed.pad(rn f Q)))))->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply(Cut.open_model G (Seed.pad Q));intros J f T move mt;rewrite Seed.pad_ren in mt.
 eapply(Cut.open_model J (Sites.booked(Seed.pad(rn f Q))));intros K g M more mm.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ mt) as md;rewrite model_rename in md;cbn[rename_term] in md;rewrite Seed.pad_ren,ArithmeticEquality.rename_term_comp in md.
 rewrite Sites.booked_ren,Seed.pad_ren,ArithmeticEquality.rename_term_comp in mm.
 eapply use;[eapply ArithmeticSourceStageSelection.compose;eassumption|exact md|exact mm].
Qed.
Theorem collect G Q R S z pd pb Z (md:derives G(model Q R (Succ Q)))
 (destmodel:derives G(model(iterate levels Q)S(Succ(iterate levels Q)))) (h:derives G(guards R Q z))
 (use:forall J f dd X Y K1,ext G J f ->
   derives J(RawRows.site (rn f S)(iterate levels(rn f Q))(data(acted f z)(acted f pd)(acted f pb) dd X Y K1)) ->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(models G Q Z);intros J f T M mv mt mm.
 pose proof(mv _ md) as m;rewrite model_rename in m.
 pose(g:=guard_rows _ _ _ _ h).
 pose proof(mv _ g) as gg;unfold Geometry.all_rows in gg;cbn[map fst snd formulas rename_formula] in gg;
 rewrite !fact_rename in gg;cbn[map rename_term] in gg.
 assert(gr:derives J(guards (rn f R)(rn f Q)(acted f z))).
 { unfold guards;cbn [ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerProgram.make ArithmeticHornProofs.premises map values formulas].
   rewrite !ArithmeticCallSyntax.invoke_subst,!predicate_inst;exact gg. }
 pose(sz:=acted f z). pose(sd:=acted f pd). pose(sb:=acted f pb).
 pose(sc:=base _ _ _ _ sz sd sb m mt gr).
 eapply(Sites.collect J (Seed.pad(rn f Q)) T M (data sz sd sb Zero Zero Zero Zero) _ mt mm sc).
 intros K g0 a more geo;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ mm) as small;rewrite model_rename in small;cbn[rename_term] in small;rewrite Sites.booked_ren,Seed.pad_ren,ArithmeticEquality.rename_term_comp in small.
 rewrite Seed.pad_ren,ArithmeticEquality.rename_term_comp in geo.
 pose(mov:=ArithmeticSourceStageSelection.compose _ _ _ _ _ mv more).
 pose proof(mov _ destmodel) as big;rewrite model_rename in big;cbn[rename_term] in big;rewrite iterate_rename in big.
 eapply(use K (fun i=>g0(f i))(a 0)(a 1)(a 2)(a 3) mov).
 eapply copy_site;[exact small|exact big|apply cap|]. eapply canonical;[exact small|].
 erewrite <-RawRows.same;[exact geo|]. intros i;apply filled_agree;intros j.
 rewrite data_move. unfold data,RightCodomain.slots,SubstRules.assign.
 do 22 (destruct j as [|j];[cbn[nth];unfold sz,sd,sb,acted;rewrite ?ArithmeticEquality.rename_term_comp;reflexivity|]).
 destruct j;reflexivity.
Qed.
Eval vm_compute in levels.
Print Assumptions cap.
Print Assumptions collect.
