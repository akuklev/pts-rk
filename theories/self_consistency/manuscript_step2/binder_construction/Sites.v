(** An induction site supplies ordinary source scopes and numeral guards.
    Every newly introduced code, checker and syntax-operation row is constructed. *)
From SubstitutionBinders Require Import Ops.
From TreePilot Require Complete.
From OriginalCutAllocation Require Price.
From RetainedCut Require Seed Cut.
From SignedPacket Require Graft.
From BinderConstruction Require Names RawRows Geometry SourceTree PhysicalCut Induction.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticModelCarrier
 ArithmeticRawSubstitutionModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rel S W := (fact S (Succ W)).
Local Abbreviation dom:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Opaque Names.width Seed.pad.
Definition booked Q:=RawRows.carrier (Seed.pad(Names.width Q)).
Lemma booked_ren Q f : rn f(booked Q)=booked(rn f Q).
Proof. unfold booked;rewrite RawRows.carrier_ren,Seed.pad_ren,Names.width_ren;reflexivity. Qed.
Lemma grows G Q : derives G(Le Q (booked Q)).
Proof. eapply transitive;[apply Names.grow|]. eapply transitive;[apply Graft.width|].
 unfold booked,RawRows.carrier;apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma checkers G Q Z (use:forall J f I P,ext G J f ->
 derives J(model(Names.width(rn f Q)) I (Succ(Names.width(rn f Q)))) ->
 derives J(model(Seed.pad(Names.width(rn f Q))) P (Succ(Seed.pad(Names.width(rn f Q))))) ->
 derives J(rename_formula f Z)): derives G Z.
Proof. eapply (Cut.open_model G (Names.width Q));intros J f I mv md;rewrite Names.width_ren in md.
 eapply (Cut.open_model J (Seed.pad(Names.width(rn f Q))));intros K g P mw mid.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mw _ md) as m1;rewrite model_rename in m1;cbn [rename_term] in m1;
   rewrite Names.width_ren,ArithmeticEquality.rename_term_comp in m1.
 rewrite Seed.pad_ren,Names.width_ren,ArithmeticEquality.rename_term_comp in mid.
 eapply use;[eapply ArithmeticSourceStageSelection.compose;eassumption|exact m1|exact mid].
Qed.
Lemma installed G Q R I P S v Z (md:derives G(model Q R (Succ Q)))
 (m1:derives G(model(Names.width Q)I(Succ(Names.width Q))))
 (m2:derives G(model(Seed.pad(Names.width Q))P(Succ(Seed.pad(Names.width Q)))))
 (mw:derives G(model(booked Q)S(Succ(booked Q)))) (src:derives G(Geometry.depths R Q v))
 (use:forall J f a,ext G J f -> derives J(RawRows.site (rn f S)(booked(rn f Q))(Names.fill(acted f v)a)) ->
   derives J(rename_formula f Z)):derives G Z.
Proof. eapply (Names.collect G Q R I v Z md m1 src);intros J f a move ops.
 eapply (use J f a move).
 pose proof(move _ m1) as i1;rewrite model_rename in i1;cbn [rename_term] in i1;rewrite Names.width_ren in i1.
 pose proof(move _ m2) as i2;rewrite model_rename in i2;cbn [rename_term] in i2;rewrite Seed.pad_ren,Names.width_ren in i2.
 pose proof(move _ mw) as i3;rewrite model_rename in i3;cbn [rename_term] in i3;rewrite booked_ren in i3.
 pose proof(move _ md) as m0;rewrite model_rename in m0.
 pose proof(move _ src) as site0;rewrite Names.depths_ren in site0.
 rewrite Names.width_ren in ops.
 eapply (RawRows.named _ _ _ _ _ _ i1 i2 i3);[|exact ops].
 exact(Geometry.promote _ _ _ _ _ (Geometry.roots(acted f v)) (Names.grow _ _) m0 i1 site0).
Qed.
Theorem collect G Q R S v Z (md:derives G(model Q R (Succ Q)))
 (mw:derives G(model(booked Q)S(Succ(booked Q)))) (src:derives G(Geometry.depths R Q v))
 (use:forall J f a,ext G J f -> derives J(RawRows.site (rn f S)(booked(rn f Q))(Names.fill(acted f v)a)) ->
   derives J(rename_formula f Z)):derives G Z.
Proof. eapply (checkers G Q Z);intros J f I P mv mi mp.
 pose proof(mv _ md) as m;rewrite model_rename in m.
 pose proof(mv _ mw) as w;rewrite model_rename in w;cbn [rename_term] in w;rewrite booked_ren in w.
 pose proof(mv _ src) as sc;rewrite Names.depths_ren in sc.
 eapply(installed J (rn f Q)(rn f R)I P (rn f S)(acted f v) _ m mi mp w sc).
 intros K g a move facts;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !ArithmeticEquality.rename_term_comp in facts.
 eapply(use K (fun i=>g(f i)) a (ArithmeticSourceStageSelection.compose _ _ _ _ _ mv move)).
 erewrite <-RawRows.same;[exact facts|]. intros i;unfold Names.fill;destruct i as [|i];cbn[acted];try apply ArithmeticEquality.rename_term_comp.
 do 18 (destruct i as [|i];[first[reflexivity|apply ArithmeticEquality.rename_term_comp]|]).
 destruct i;apply ArithmeticEquality.rename_term_comp.
Qed.
Definition trees q R Q (v:nat->term) := formulas [rel R Q Tree[v 19;tj(v 1)(v 4)(v 6)(U(v 7))];
 rel R Q Tree[v 20;ej(v 1)(v 4)(v 5)(v 6)(U(v 9))];
 rel R Q Tree[v 21;CutConversion.Children.label q (v 2)(dom(v 4)(v 5))(v 13)(v 14)(v 15)]].
Lemma trees_ren q R Q v f : rename_formula f(trees q R Q v)=trees q (rn f R)(rn f Q)(acted f v).
Proof. unfold trees;cbn [formulas rename_formula];rewrite !fact_rename;cbn [map];rewrite
 ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticTypedSourceApplicationRules.ej_rename,CutConversion.Children.label_ren,
 ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Theorem construct G q Q R v (md:derives G(model Q R (Succ Q)))
 (src:derives G(Geometry.depths R Q v)) (three:derives G(trees q R Q v)):
 derives G(SourceTree.result q v (booked Q)).
Proof. eapply (Cut.open_model G (booked Q));intros J f S mv destmodel;rewrite booked_ren in destmodel.
 rewrite SourceTree.result_ren,booked_ren.
 pose proof(mv _ md) as m;rewrite model_rename in m.
 pose proof(mv _ src) as ds;rewrite Names.depths_ren in ds.
 pose proof(mv _ three) as tri;rewrite trees_ren in tri.
 eapply(collect J (rn f Q)(rn f R) S (acted f v) _ m destmodel ds).
 intros K g a mw geo;rewrite SourceTree.result_ren,booked_ren.
 pose proof(mw _ tri) as tr;rewrite trees_ren in tr.
 pose proof(mw _ m) as sm;rewrite model_rename in sm.
 pose proof(mw _ destmodel) as dm;rewrite model_rename in dm;cbn[rename_term] in dm;rewrite booked_ren in dm.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (grows _ _) sm dm).
 eapply(SourceTree.construct _ _ _ q (Names.fill(acted g(acted f v))a) dm).
 unfold SourceTree.evidence;cbn [formulas]. apply and_intro;[exact(and_left _ _ _ geo)|].
 apply and_intro;[exact(and_right _ _ _ geo)|].
 do 3(apply and_intro;[apply copy;first[slot 0 tr|slot 1 tr|slot 2 tr]|]);apply eq_reflexivity.
Qed.
Print Assumptions collect.
Print Assumptions construct.

Definition levels := (96 + (14 + Names.levels))%nat.
Theorem price G Q : derives G(Le (booked Q)(ArithmeticTermTowerBounds.iterate levels Q)).
Proof.
 pose(P:=Seed.pad(Names.width Q)).
 pose proof(ArithmeticTermTowerBounds.expression_bound(RawRows.carrier(Var 0)) G (fun _=>P) P(fun _=>reflexive G P)) as h.
 unfold RawRows.carrier in h;cbn[subst_term] in h;rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in h.
 unfold levels;rewrite !ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[exact h|]. apply ArithmeticTermTowerBounds.monotone.
 eapply transitive;[apply Seed.ceiling|]. apply ArithmeticTermTowerBounds.monotone,Names.price.
Qed.
Eval vm_compute in levels.
Print Assumptions price.
