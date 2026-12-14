(** The physical rule-14 site and a pair of adjacent, bounded comparison
    tables. All fields come from the original clause and its two children. *)
From SourceInduction Require Export BetaRule.
From LocalLookup Require AppGuards LogWidth RuleWidth ReplayWidth StoredRows ProjectionRows.
From ReturnedFormation Require Window.
From ParallelDigit Require Spine.
From RetainedCut Require Family.
From TreePilot Require Complete Storage.
From SignedPacket Require Graft.
From CutTransform Require Import SubstRules Projected.
From SourcePackets Require Application.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticBinaryConstructors
 ArithmeticAffineIterationEnvelope ArithmeticReplacementCodeBudget ArithmeticTermTowerBounds ArithmeticExponentLaws ArithmeticHornProofs
 ArithmeticGroundClauseConstruction ArithmeticClauseInvariant ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Local Abbreviation ap := (binary TApp).
Local Abbreviation pi := (binary TPi).
Local Abbreviation U := (unary TSort).
Local Abbreviation rw Q R := (fact R (Succ Q)).
Local Abbreviation mem Q P := (Projected.member P (Succ Q)).
Definition parent14 (z:nat->term) := ej (z 0) (z 1) (ap (z 6) (z 8)) (ap (z 7) (z 9)) (z 10).
Definition left14 (z:nat->term) := tj (z 0) (z 1) (ap (z 6) (z 8)) (z 10).
Definition right14 (z:nat->term) := tj (z 0) (z 1) (ap (z 7) (z 9)) (z 10).
Definition site14 Q R (z:nat->term) := AppGuards.packet Q R (z 0) (z 1) (z 6) (z 8) (z 10) (z 2) (z 4) (z 5).
Definition guards14 Q R z := And (site14 Q R z)
 (And (rw Q R Scope [z 2;z 7]) (rw Q R Scope [z 2;z 9])).
Definition labels14 (z:nat->term) g := [tj (z 0) (z 1) (z 6) (pi (z 4) (z 5));
 tj (z 0) (z 1) (z 7) (pi (z 4) (z 5)); tj (z 0) (z 1) (z 8) (z 4);
 tj (z 0) (z 1) (z 9) (z 4); ej (z 0) (z 1) (z 8) (z 9) (z 4);
 tj (z 0) (z 1) (pi (z 4) (z 5)) (U g)].
Definition inputs14 Q R P z g := And (guards14 Q R z)
 (ArithmeticClauseInvariant.formulas (map (mem Q P) (labels14 z g))).
Lemma guards14_ren Q R z f : rename_formula f (guards14 Q R z)=guards14 (rn f Q) (rn f R) (action f z).
Proof. unfold guards14,site14;cbn [rename_formula];rewrite AppGuards.packet_ren,!fact_rename;reflexivity. Qed.
Lemma inputs14_ren Q R P z g f : rename_formula f (inputs14 Q R P z g)=inputs14 (rn f Q)(rn f R)(rn f P)(action f z)(rn f g).
Proof. unfold inputs14,labels14;cbn [ArithmeticClauseInvariant.formulas map rename_formula];rewrite guards14_ren,!Complete.member_ren;
 reflexivity. Qed.
Lemma copy_guards14 G Q R V S z (M:derives G(model Q R(Succ Q)))(N:derives G(model V S(Succ V)))
 (le:derives G(Le Q V))(gd:derives G(guards14 Q R z)):derives G(guards14 V S z).
Proof.
 pose(cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs le M N).
 pose proof (and_left _ _ _ gd) as site. unfold guards14,site14,AppGuards.packet in *.
 cbn [ArithmeticClauseInvariant.formulas] in *. apply and_intro.
 - do 7 (apply and_intro;[apply cp;pull site|]);apply eq_reflexivity.
 - apply and_intro;apply cp;first [exact(and_left _ _ _(and_right _ _ _ gd))|exact(and_right _ _ _(and_right _ _ _ gd))].
Qed.
Definition base14 Q := it 400 Q.
Definition window14 Q i := LogWidth.wide (base14 Q) i.
Lemma win_ren Q i f : rn f (window14 Q i)=window14 (rn f Q) (rn f i).
Proof. unfold window14,base14;rewrite Spine.wide_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma base_floor G Q : derives G(Le(numeral 5)(base14 Q)).
Proof. eapply transitive;[exact (ArithmeticTermTowerBounds.expression_bound (numeral 5) G (fun _=>Zero) Q (fun _=>zero _ _))|
 apply ArithmeticTermTowerBounds.height_monotone;cbn;lia]. Qed.
Lemma window_floor G Q i : derives G(Le(base14 Q)(window14 Q i)).
Proof. eapply transitive;[apply ArithmeticReplacementCodeBudget.input_lower|apply Window.current]. Qed.
Lemma window_inc G Q : derives G(Le(window14 Q Zero)(window14 Q (Succ Zero))).
Proof. do 2 apply ArithmeticExponentLaws.monotone. apply ArithmeticAffineIterationEnvelope.monotone,zero. Qed.
Lemma window_cost G Q : derives G(Le(window14 Q (Succ Zero))(it 500 Q)).
Proof.
 eapply transitive with(t:=it 410 Q);[apply ArithmeticExponentLaws.monotone|apply ArithmeticTermTowerBounds.height_monotone;lia].
 apply (ReplayWidth.ceiling G 400);[lia|apply reflexive|].
 eapply transitive;[exact (ArithmeticTermTowerBounds.expression_bound (Succ Zero) G (fun _=>Zero) Q (fun _=>zero _ _))|
 apply ArithmeticTermTowerBounds.height_monotone;cbn;lia].
Qed.
Definition registers14 (z:nat->term) := SubstRules.assign [z 0;z 1;z 2;Zero;z 4;z 5;z 6;z 7;z 8;z 9;z 10].
Lemma register_bounds G Q R z (gd:derives G(guards14 Q R z)):
 forall i,derives G(Le(registers14 z i)Q).
Proof.
 pose proof(and_left _ _ _ gd) as s. pose proof(and_left _ _ _(and_right _ _ _ gd))as a.
 pose proof(and_right _ _ _(and_right _ _ _ gd))as b.
 unfold site14,AppGuards.packet in s;cbn [ArithmeticClauseInvariant.formulas] in s.
 let rec split_rows h:=lazymatch type of h with derives _ (And _ _) =>
 let p:=fresh in let q:=fresh in pose proof(and_left _ _ _ h)as p;pose proof(and_right _ _ _ h)as q;split_rows q|_=>idtac end in split_rows s.
 intro i; do 11 (destruct i as [|i];[unfold registers14,SubstRules.assign;cbn [nth];first [apply zero|
 multimatch goal with H:derives _ (fact _ _ _ _) |- _ =>first [exact(Graft.field _ _ _ _ _ 0 H)|exact(Graft.field _ _ _ _ _ 1 H)|exact(Graft.field _ _ _ _ _ 3 H)] end]|]).
 destruct i;apply zero.
Qed.
Local Ltac pay14 t z caps :=
 eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound t _ (registers14 z) _ caps)|];
 eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone _ 400);vm_compute;lia|apply window_floor].
Lemma application_size G Q R z (gd:derives G(guards14 Q R z)):
 derives G (Le (ap (z 7)(z 9)) (window14 Q Zero)).
Proof. pay14 (ap (Var 7)(Var 9)) z (register_bounds _ _ _ _ gd). Qed.
Lemma application_scope G Q R i T z (M:derives G(model Q R(Succ Q)))
 (N:derives G(model(window14 Q i)T(Succ(window14 Q i))))(gd:derives G(guards14 Q R z)):
 derives G(rw (window14 Q i) T Scope [z 2;ap (z 7)(z 9)]).
Proof.
 pose(le:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 400 G Q)(window_floor G Q i)).
 pose proof(copy_guards14 _ _ _ _ _ _ M N le gd)as rows.
 eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact N|
 exact(and_left _ _ _(and_right _ _ _ rows))|exact(and_right _ _ _(and_right _ _ _ rows))|
 pay14 (invoke Scope [Var 2;ap (Var 7)(Var 9)]) z (register_bounds _ _ _ _ gd)].
Qed.
Definition appkey14 (z:nat->term):=pair_term (nc 6) (codes [z 0;z 1;z 4;z 5;z 6;z 8]).
Lemma left_rule14 G Q R i S z (M:derives G(model Q R(Succ Q)))
 (N:derives G(model(window14 Q i)S(Succ(window14 Q i))))(gd:derives G(guards14 Q R z)):
 derives G(rw (window14 Q i) S Rule [appkey14 z;left14 z;AppGuards.labels (z 0)(z 1)(z 6)(z 8)(z 4)(z 5)]).
Proof.
 pose (caps:=register_bounds _ _ _ _ gd).
 pose (le:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 400 G Q)(window_floor G Q i)).
 pose proof (copy_guards14 _ _ _ _ _ _ M N le gd) as copied.
 eapply (ArithmeticGroundClauseConstruction.original_instance _ ArithmeticCheckerRules.rule_application 71 _ _
  (SubstRules.assign [z 0;z 1;z 2;Zero;z 4;z 5;z 6;z 8;z 10]));
  [reflexivity|exact N| |apply eq_reflexivity|apply eq_reflexivity| |].
 - intros i0 _. do 9 (destruct i0 as [|i0];[unfold SubstRules.assign;cbn [nth];first [apply zero|
    eapply transitive;[|exact le];first [exact(caps 0)|exact(caps 1)|exact(caps 2)|exact(caps 4)|exact(caps 5)|exact(caps 6)|exact(caps 8)|exact(caps 10)]]|]).
   destruct i0;apply zero.
 - change (derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate S (Succ (window14 Q i)))
      [invoke Natural [z 0;z 2];invoke Context [z 2;z 1];invoke Scope [z 2;z 4];invoke Scope [Succ (z 2);z 5];
       invoke Scope [z 2;z 6];invoke Scope [z 2;z 8];invoke Substitute [Zero;z 8;z 5;z 10]])).
   cbn [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map];rewrite !original_inst;exact(and_left _ _ _ copied).
 - pay14 (invoke Rule [appkey14 Var;left14 Var;AppGuards.labels (Var 0)(Var 1)(Var 6)(Var 8)(Var 4)(Var 5)]) z caps.
Qed.
Print Assumptions left_rule14.

