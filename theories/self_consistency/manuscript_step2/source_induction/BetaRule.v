(** Complete the literal beta equality in one physical output checker. *)
From SourceInduction Require Export LambdaRule.
From CutTransform Require Import SubstRules Projected.
From CutLocal Require CutProjection Payload.
From RetainedCut Require Strict Cut.
From SelectedOriginal Require Fields Forest Immediate.
From NormalEntry Require Schema.
From BinderConstruction Require PhysicalCut Induction.
From LocalLookup Require LeanReturn StoredRows ProjectedPair.
From OperandFrameWork Require Tables.
From TreePilot Require Complete Storage.
From SignedPacket Require Graft.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticBinaryConstructors
 ArithmeticGroundClauseConstruction ArithmeticHornProofs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rr R Q op xs := (fact R (Succ Q) op xs).
Local Abbreviation mem Q P j := (Projected.member P (Succ Q) j).
Local Abbreviation U := (unary TSort).
Local Abbreviation pi := (binary TPi).
Local Abbreviation lam := (binary TLam).
Local Abbreviation app := (binary TApp).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation red z := (app (lam (z 4) (z 6)) (z 7)).
Local Abbreviation parent z := (ej (z 0) (z 1) (red z) (z 13) (z 12)).
Local Abbreviation domain z := (tj (z 0) (z 1) (z 4) (U (z 8))).
Local Abbreviation family z := (tj (z 3) (ext (z 1) (z 4)) (z 5) (U (z 9))).
Local Abbreviation body z := (tj (z 3) (ext (z 1) (z 4)) (z 6) (z 5)).
Local Abbreviation arg z := (tj (z 0) (z 1) (z 7) (z 4)).
Local Abbreviation abstraction z := (tj (z 0) (z 1) (lam (z 4) (z 6)) (pi (z 4) (z 5))).
Local Abbreviation lhs z := (tj (z 0) (z 1) (red z) (z 12)).
Definition guards Q R (z:nat->term) :=
 And (Fields.nine Q R z) (And (rr R Q Substitute [Zero;z 7;z 5;z 12]) (rr R Q Substitute [Zero;z 7;z 6;z 13])).
Lemma guards_ren Q R z f:rename_formula f (guards Q R z)=guards (rn f Q) (rn f R) (action f z).
Proof. unfold guards;cbn [rename_formula];rewrite Fields.nine_ren,!fact_rename;reflexivity. Qed.
Definition width Q := it 500 Q.
Lemma width_ren Q f:rn f (width Q)=width (rn f Q).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.

(** The two physical Rule rows fit at one common width. The only fresh
    syntax guard is Scope[n;lambda A t], built from the two source scopes. *)
Definition lamkey z:=pair_term (nc 5) (codes [z 0;z 1;z 4;z 5;z 6;z 8;z 9]).
Definition appkey z:=pair_term (nc 6) (codes [z 0;z 1;z 4;z 5;lam (z 4) (z 6);z 7]).
Lemma redex_rules G Q R W T z (M:derives G (model Q R (Succ Q))) (N:derives G (model W T (Succ W)))
 (space:derives G (Le (width Q) W)) (gd:derives G (guards Q R z)):
 derives G (And (rr T W Rule [lamkey z;abstraction z;codes [domain z;family z;body z]])
  (rr T W Rule [appkey z;lhs z;codes [abstraction z;arg z]])).
Proof.
 pose (inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 500 G Q) space).
 pose (cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs inc M N).
 pose proof (and_left _ _ _ gd) as nine. pose proof (and_left _ _ _ (and_right _ _ _ gd)) as subB.
 pose proof (and_right _ _ _ (and_right _ _ _ gd)) as subt.
 Ltac parts H := lazymatch type of H with derives _ (And ?A ?B) =>
   let a:=fresh "field" in let b:=fresh "tail" in pose proof (and_left _ _ _ H) as a;
   pose proof (and_right _ _ _ H) as b; parts b | _=>idtac end.
 unfold Fields.nine in nine;cbn [ArithmeticClauseInvariant.formulas] in nine;parts nine.
 pose (a:=SubstRules.assign [z 0;z 1;z 2;z 3;z 4;z 5;z 6;z 7;z 8;z 9;z 10;z 11;z 12;z 13]).
 assert (caps:forall i,derives G (Le (a i) Q)).
 { intro i;do 14 (destruct i as [|i]; [unfold a,SubstRules.assign;cbn [nth];
   multimatch goal with H:derives _ (fact _ _ _ _) |- _ =>
   first [exact (Graft.field _ _ _ _ _ 0 H)|exact (Graft.field _ _ _ _ _ 1 H)|exact (Graft.field _ _ _ _ _ 3 H)] end|]).
   destruct i;apply zero. }
 Ltac charge t a caps space := eapply transitive;[exact (ArithmeticTermTowerBounds.expression_bound t _ a _ caps)|];
   eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone _ 500);vm_compute;lia|exact space].
 assert (ls:derives G (rr T W Scope [z 2;lam (z 4) (z 6)])).
 { eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.LamNode W T (z 2) (z 4) (z 6));
   [exact N|apply cp;assumption|apply cp;assumption|charge (invoke Scope [Var 2;lam (Var 4) (Var 6)]) a caps space]. }
 apply and_intro.
 - eapply (ArithmeticGroundClauseConstruction.original_instance _ ArithmeticCheckerRules.rule_lambda 70 _ _
    (SubstRules.assign [z 0;z 1;z 2;z 3;z 4;z 5;z 6;z 8;z 9;z 10;z 11]));
    [reflexivity|exact N| |apply eq_reflexivity|apply eq_reflexivity| |charge (invoke Rule [lamkey Var;abstraction Var;codes [domain Var;family Var;body Var]]) a caps space].
   + intros i _. do 11 (destruct i as [|i];[unfold SubstRules.assign;cbn [nth];eapply transitive;[|exact inc];
       multimatch goal with |- derives _ (Le (z ?j) _) => exact (caps j) end|]). destruct i;apply zero.
   + change (derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate T (Succ W))
      [invoke Natural [z 0;z 2];invoke Context [z 2;z 1];invoke Scope [z 2;z 4];invoke Scope [Succ (z 2);z 5];
       invoke Scope [Succ (z 2);z 6];invoke Natural [z 8;z 10];invoke Natural [z 9;z 11];invoke Natural [z 3;Succ (z 2)]])).
     cbn [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map];rewrite !original_inst;
       repeat (apply and_intro;[apply cp;assumption|]);apply eq_reflexivity.
 - eapply (ArithmeticGroundClauseConstruction.original_instance _ ArithmeticCheckerRules.rule_application 71 _ _
    (SubstRules.assign [z 0;z 1;z 2;Zero;z 4;z 5;lam (z 4) (z 6);z 7;z 12]));
    [reflexivity|exact N| |apply eq_reflexivity|apply eq_reflexivity| |charge (invoke Rule [appkey Var;lhs Var;codes [abstraction Var;arg Var]]) a caps space].
   + intros i _. do 9 (destruct i as [|i];[unfold SubstRules.assign;cbn [nth];first [apply zero|exact (Graft.field _ _ _ _ _ 1 ls)|
       multimatch goal with |- derives _ (Le (z ?j) _) => exact (transitive _ _ _ _ (caps j) inc) end]|]). destruct i;apply zero.
   + change (derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate T (Succ W))
      [invoke Natural [z 0;z 2];invoke Context [z 2;z 1];invoke Scope [z 2;z 4];invoke Scope [Succ (z 2);z 5];
       invoke Scope [z 2;lam (z 4) (z 6)];invoke Scope [z 2;z 7];invoke Substitute [Zero;z 7;z 5;z 12]])).
     cbn [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map];rewrite !original_inst;
       repeat (apply and_intro;[first [exact ls|apply cp;assumption]|]);apply eq_reflexivity.
Qed.

Definition labels Q R P z:=Fields.labels (Strict.frame Q R P) z.
Lemma labels_ren Q R P z f:rename_formula f (labels Q R P z)=labels (rn f Q) (rn f R) (rn f P) (action f z).
Proof. unfold labels,Fields.labels,Payload.subs;cbn [map ArithmeticClauseInvariant.formulas rename_formula];
 rewrite !Schema.proj_ren;reflexivity. Qed.
Definition contract Q z:=LeanReturn.output (Forest.size Q) (z 0) (z 1) (z 13) (z 12) (z 9).
Lemma contract_ren Q z f:rename_formula f (contract Q z)=contract (rn f Q) (action f z).
Proof. unfold contract;rewrite LeanReturn.output_ren,Forest.size_ren;reflexivity. Qed.
Lemma cut_at_source G Q R P z (M:derives G (model Q R (Succ Q))) (pr:derives G (Projected.model Q R P))
 (gd:derives G (guards Q R z)) (ps:derives G (labels Q R P z)):derives G (contract Q z).
Proof.
 eapply (Cut.checkers G Q);intros J f T S mf mid big;rewrite contract_ren.
 moved mf M sm. pose proof (mf _ pr) as pt;rewrite Complete.projected_ren in pt.
 pose proof (mf _ gd) as g;rewrite guards_ren in g. pose proof (mf _ ps) as kids;rewrite labels_ren in kids.
 pose (cp:=fun xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ Substitute xs (Forest.grow _ _) sm big).
 eapply (Cut.both J (Strict.frame (rn f Q) (rn f R) (rn f P)) (action f z) T S);
 [exact sm|exact pt|apply and_intro;[exact (and_left _ _ _ g)|exact kids]|exact mid|exact big|
 apply cp;exact (and_left _ _ _ (and_right _ _ _ g))|apply cp;exact (and_right _ _ _ (and_right _ _ _ g))].
Qed.
Lemma materialize G W R P S j (M:derives G (model W R (Succ W))) (proj:derives G (Projected.model W R P))
 (dst:derives G (model (Complete.carrier W) S (Succ (Complete.carrier W)))) (row:derives G (mem W P j)):
 derives G (Induction.actual (Complete.carrier W) S j).
Proof.
 eapply (PhysicalCut.open_code _ _ _ _ _ _ _ (Complete.expand_table _ _ _ _ _ _ M proj row dst)).
 intros J f c mf r. rewrite Induction.actual_ren; eapply Induction.enter;exact r.
Qed.
Lemma project_pick G q Q R P j (inc:derives G (Le q Q)) (sm:derives G (model Q R (Succ Q))) (pm:derives G (Projected.model Q R P))
 (p:derives G (pick q j)):derives G (mem Q P j).
Proof.
 eapply ex_elim;[exact (picked _ _ _ _ _ inc sm p)|]. unfold shift_formula;rewrite Complete.member_ren.
 match goal with |-derives (?H::?J) _=>pose (mv:=under_binder G H);pose (row:=and_right _ _ _ (here J H)) end.
 moved mv sm m. pose proof (mv _ pm) as pt;rewrite Complete.projected_ren in pt.
 exact (CutProjection.project _ _ _ _ _ _ m pt row).
Qed.
Local Opaque width Complete.carrier.
Lemma cost G Q : derives G (Le (capacity (Complete.carrier (width Q))) (it 795 Q)).
Proof. eapply transitive;[apply (Storage.cost_table _ _ (width Q)),reflexive|].
 change (derives G (Le (it Storage.table_cost (it 500 Q)) (it 795 Q))).
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma price_fits G Q:derives G (Le (Cut.price Q) (width Q)).
Proof. eapply transitive;[apply Cut.cost,reflexive|apply (ArithmeticTermTowerBounds.height_monotone Cut.depth 500);vm_compute;lia]. Qed.

Lemma projected_packet G Q R P W T N z
 (sm:derives G (model Q R (Succ Q))) (pm:derives G (Projected.model Q R P))
 (dst:derives G (model W T (Succ W))) (pt:derives G (Projected.model W T N))
 (fit:derives G (Le (width Q) W)) (gd:derives G (guards Q R z)) (kids:derives G (labels Q R P z)):
 derives G (And (mem W N (lhs z)) (And (mem W N (tj (z 0) (z 1) (z 13) (z 12))) (mem W N (tj (z 0) (z 1) (z 12) (U (z 9)))))).
Proof.
 pose proof (cut_at_source _ _ _ _ _ sm pm gd kids) as cuts.
 pose proof (redex_rules _ _ _ _ _ _ sm dst fit gd) as rules.
 pose (move:=fun j (r:derives G (mem Q P j))=>StoredRows.retrieve _ _ _ _ _ _ (LeanReturn.store _ _ _ _ _ sm pm r) dst pt
  (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 500 G Q) fit)).
 pose (reach:=transitive _ _ _ _ (price_fits G Q) fit).
 apply and_intro.
 - eapply Projected.fire2;[exact pt|exact (and_right _ _ _ rules)| |apply move;pull kids].
   eapply Projected.fire3;[exact pt|exact (and_left _ _ _ rules)|apply move;pull kids|apply move;pull kids|apply move;pull kids].
 - apply and_intro;[exact (StoredRows.retrieve _ _ _ _ _ _ (and_left _ _ _ cuts) dst pt reach)|
     exact (StoredRows.retrieve _ _ _ _ _ _ (and_right _ _ _ cuts) dst pt reach)].
Qed.
Lemma finish G W R P z c out
 (sm:derives G (model W R (Succ W))) (pm:derives G (Projected.model W R P))
 (src:derives G (rr R W Tree [c;parent z]))
 (rows0:derives G (And (mem W P (lhs z)) (And (mem W P (tj (z 0) (z 1) (z 13) (z 12))) (mem W P (tj (z 0) (z 1) (z 12) (U (z 9)))))))
 (room:derives G (Le (capacity (Complete.carrier W)) out)):
 derives G (completed out c (parent z)).
Proof.
 eapply (at_model G (Complete.carrier W));intros J f S mf bound big. rewrite completed_ren.
 rewrite Complete.carrier_ren in big,bound. moved mf sm m. moved mf src root. pose proof (mf _ pm) as pt;rewrite Complete.projected_ren in pt.
 pose (capture:=fun j h=>materialize J _ _ _ S (rn f j) m pt big h).
 pose proof (mf _ room) as table. change (derives J (Le (capacity (rn f (Complete.carrier W))) (rn f out))) in table.
 rewrite Complete.carrier_ren in table. pose (cp:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) m big root).
 pose proof (mf _ (and_left _ _ _ rows0)) as l;rewrite Complete.member_ren in l.
 pose proof (mf _ (and_left _ _ _ (and_right _ _ _ rows0))) as r;rewrite Complete.member_ren in r.
 pose proof (mf _ (and_right _ _ _ (and_right _ _ _ rows0))) as g;rewrite Complete.member_ren in g.
 eapply (from_decoded true _ _ S);[eapply transitive;[apply store_floor|exact table]|exact (transitive _ _ _ _ bound table)|exact table|exact big|exact cp|].
 eapply (actual_rows _ _ _ _ _ _ _ _ (rn f (z 9)));[exact (capture _ l)|exact (capture _ r)|exact (capture _ g)].
Qed.

Lemma assemble_beta G Q R P z c out
 (sm:derives G (model Q R (Succ Q))) (pm:derives G (Projected.model Q R P)) (gd:derives G (guards Q R z))
 (source:derives G (rr R Q Tree [c;parent z])) (kids:derives G (labels Q R P z))
 (room:derives G (Le (it 795 Q) out)):derives G (completed out c (parent z)).
Proof.
 eapply (at_model G (width Q));intros J f S mf _ dst. rewrite completed_ren. rewrite width_ren in dst.
 eapply (Tables.projected J (width (rn f Q)) S);intros K h N mh pt _. rewrite completed_ren. rewrite width_ren in pt.
 moved mf sm m0. moved mh m0 m. moved mh dst dest. rewrite width_ren in dest.
 pose proof (mf _ pm) as p0;rewrite Complete.projected_ren in p0. pose proof (mh _ p0) as p;rewrite Complete.projected_ren in p.
 moved mf source src0. moved mh src0 src. moved mf room b0. moved mh b0 b.
 pose proof (mf _ gd) as g0;rewrite guards_ren in g0. pose proof (mh _ g0) as g;rewrite guards_ren in g.
 pose proof (mf _ kids) as k0;rewrite labels_ren in k0. pose proof (mh _ k0) as children0;rewrite labels_ren in children0.
 pose (z':=action h (action f z)).
 eapply (finish _ _ _ _ z');[exact dest|exact pt| |eapply projected_packet;[exact m|exact p|exact dest|exact pt|apply reflexive|exact g|exact children0]|].
 - exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticTermTowerBounds.increasing 500 _ _) m dest src).
 - eapply transitive;[apply cost|exact b].
Qed.
Definition shape11 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts))))))))))).
Theorem beta_builder k (enough:795<=k):builder k original _ shape11.
Proof.
 open_rule shape11. pick_at f fits kids shape11 0 p0. pick_at f fits kids shape11 1 p1.
 pick_at f fits kids shape11 2 p2. pick_at f fits kids shape11 3 p3.
 local_guards ArithmeticCheckerRules.rule_beta raw f V R data.
 pose (z:=fun i=>Var (f i)).
 eapply (at_model G q);intros J h S mh _ dest. rewrite completed_ren.
 eapply (Tables.projected J (rn h q) S);intros K j N mj pt _. rewrite completed_ren.
 moved mh M sm0. moved mj sm0 sm. moved mj dest dst. moved mh fits v0. moved mj v0 inc.
 moved mh root r0. moved mj r0 src. moved mh budget b0. moved mj b0 b.
 pose (cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs inc sm dst).
 pose (v:=action j (action h z)).
 assert (gd:derives G (guards (rn f V) (rn f R) z)).
 { unfold guards,Fields.nine;cbn [ArithmeticClauseInvariant.formulas];apply and_intro;
    [repeat (apply and_intro;[pull data|]);apply eq_reflexivity|apply and_intro;pull data]. }
 pose proof (mh _ gd) as gd0;rewrite guards_ren in gd0. pose proof (mj _ gd0) as gd1;rewrite guards_ren in gd1.
 eapply (assemble_beta _ _ _ N v);[exact dst|exact pt| |exact (cp _ _ src)| |].
 - unfold guards,Fields.nine;cbn [ArithmeticClauseInvariant.formulas];apply and_intro;
   [do 9 (apply and_intro;[apply cp;pull (and_left _ _ _ gd1)|]);apply eq_reflexivity|
    apply and_intro;[apply cp;exact (and_left _ _ _ (and_right _ _ _ gd1))|apply cp;exact (and_right _ _ _ (and_right _ _ _ gd1))]].
 - unfold labels,Fields.labels,Payload.subs;cbn [map ArithmeticClauseInvariant.formulas].
   Ltac extract_one mh mj dst pt p := let t:=fresh in let u:=fresh in pose proof (mh _ p) as t;rewrite pick_ren in t;
    pose proof (mj _ t) as u;rewrite pick_ren in u;eapply project_pick;[apply reflexive|exact dst|exact pt|exact u].
   apply and_intro;[extract_one mh mj dst pt p0|apply and_intro;[extract_one mh mj dst pt p1|
     apply and_intro;[extract_one mh mj dst pt p2|apply and_intro;[extract_one mh mj dst pt p3|apply eq_reflexivity]]]].
 - eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact enough|exact b].
Qed.
Print Assumptions redex_rules.
Print Assumptions cut_at_source.
Print Assumptions beta_builder.
