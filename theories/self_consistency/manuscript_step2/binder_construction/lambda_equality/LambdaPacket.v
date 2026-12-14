(** Complete original lambda equality with the parent's literal classifier. *)
From BinderLambda Require Import LambdaChildren LambdaRank.
From SourceInduction Require BetaRule.
From BinderConstruction Require LambdaSite Induction Geometry.
From SubstitutionBinders Require Import Ops.
From CutTransform Require Projected.
From CutLocal Require CutProjection.
From OperandFrameWork Require Tables.
From TreePilot Require Complete Storage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rr R Q := (fact R (Succ Q)).
Local Abbreviation U := (unary TSort).
Local Abbreviation pi := (binary TPi).
Local Abbreviation lam := (binary TLam).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation member W P := (Projected.member P (Succ W)).
Local Abbreviation parent z := (ej (z 0)(z 1)(lam(z 4)(z 7))(lam(z 5)(z 8))(pi(z 4)(z 6))).
Local Opaque fact Complete.carrier.
Lemma projected G W T P j (sm:derives G(model W T(Succ W)))(pt:derives G(Projected.model W T P))
 (h:derives G(Induction.actual W T j)):derives G(member W P j).
Proof.
 eapply (open_actual _ _ _ _ _ h);intros J f c mf row;rewrite Complete.member_ren.
 moved mf sm m. pose proof (mf _ pt) as p;rewrite Complete.projected_ren in p.
 exact (CutProjection.project _ _ _ _ _ _ m p row).
Qed.
Definition finals W P z m := And(member W P (LambdaClauses.subject left_lam z m))
 (And(member W P (LambdaClauses.subject cast_lam z m))(member W P (LambdaClauses.subject classify z m))).
Lemma endpoint_rows G W T P z m (sm:derives G(model W T(Succ W))) (pt:derives G(Projected.model W T P))
 (kids:derives G(LambdaChildren.seen W T z)) (node:forall p,derives G(LambdaClauses.clause p W T z m)):derives G(finals W P z m).
Proof.
 pose (read:=fun j h=>projected G W T P j sm pt h).
 Ltac tree read kids n:=apply read;slot n kids.
 assert (ab:derives G(member W P(LambdaClauses.subject right_lam z m))).
 { eapply Projected.fire3;[exact pt|exact(node right_lam)|tree read kids 1|tree read kids 5|tree read kids 6]. }
 assert (rev:derives G(member W P(LambdaClauses.subject reverse_domain z m))).
 { eapply Projected.fire1;[exact pt|exact(node reverse_domain)|tree read kids 2]. }
 assert (refl:derives G(member W P(LambdaClauses.subject same_family z m))).
 { eapply Projected.fire1;[exact pt|exact(node same_family)|tree read kids 5]. }
 assert (types:derives G(member W P(LambdaClauses.subject compare_pi z m))).
 { eapply Projected.fire2;[exact pt|exact(node compare_pi)|exact rev|exact refl]. }
 apply and_intro.
 - eapply Projected.fire3;[exact pt|exact(node left_lam)|tree read kids 0|tree read kids 3|tree read kids 4].
 - apply and_intro;[eapply Projected.fire2;[exact pt|exact(node cast_lam)|exact ab|exact types]|].
   eapply Projected.fire2;[exact pt|exact(node classify)|tree read kids 0|tree read kids 3].
Qed.
Lemma write_packet G W R P z m c out (sm:derives G(model W R(Succ W))) (pt:derives G(Projected.model W R P))
 (src:derives G(rr R W Tree[c;parent z])) (all:derives G(finals W P z m))
 (room:derives G(Le(capacity(Complete.carrier W))out)):derives G(completed out c (parent z)).
Proof.
 eapply (at_model G (Complete.carrier W));intros J f S0 mf bound big;rewrite completed_ren.
 rewrite Complete.carrier_ren in big,bound. moved mf sm md. moved mf src root0.
 pose proof (mf _ pt) as pj;rewrite Complete.projected_ren in pj.
 pose proof (mf _ room) as cap. change (derives J (Le (capacity (rn f (Complete.carrier W))) (rn f out))) in cap.
 rewrite Complete.carrier_ren in cap.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) md big root0) as root.
 pose proof (mf _ (and_left _ _ _ all)) as l;rewrite Complete.member_ren in l.
 pose proof (mf _ (and_left _ _ _ (and_right _ _ _ all))) as r;rewrite Complete.member_ren in r.
 pose proof (mf _ (and_right _ _ _ (and_right _ _ _ all))) as g;rewrite Complete.member_ren in g.
 pose (get:=fun j h=>BetaRule.materialize J _ _ _ S0 j md pj big h).
 eapply (from_decoded true _ _ S0);[eapply transitive;[apply store_floor|exact cap]|exact(transitive _ _ _ _ bound cap)|exact cap|exact big|exact root|].
 eapply (actual_rows _ _ _ _ _ _ _ _ (rn f m));[exact(get _ l)|exact(get _ r)|exact(get _ g)].
Qed.
Definition levels := (Storage.table_cost+LambdaSite.levels)%nat.
Lemma exact_levels:levels=814. Proof. reflexivity. Qed.
Lemma cost G Q:derives G(Le (capacity(Complete.carrier(it LambdaSite.levels Q))) (it levels Q)).
Proof. unfold levels;rewrite ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[apply (Storage.cost_table _ _ (it LambdaSite.levels Q)),reflexive|apply reflexive].
Qed.
Definition shape13 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts))))))))))))).
Local Abbreviation dom Q R z := (signed Q R (z 0)(z 1)(z 4)(z 5)(U(z 9))).
Local Abbreviation bod Q R z := (signed Q R (z 3)(ext(z 1)(z 4))(z 7)(z 8)(z 6)).
Local Abbreviation family Q R z := (Induction.actual Q R (tj(z 3)(ext(z 1)(z 4))(z 6)(U(z 10)))).
Theorem assemble G Q R z c out (sm:derives G(model Q R(Succ Q)))
 (src:derives G(rr R Q Tree[c;parent z])) (gd:derives G(ordinary Q R z))
 (d:derives G(dom Q R z)) (b:derives G(bod Q R z)) (fam:derives G(family Q R z))
 (room:derives G(Le(it levels Q)out)):derives G(completed out c (parent z)).
Proof.
 eapply (at_model G (it LambdaSite.levels Q));intros J f T mf _ work;rewrite completed_ren.
 rewrite ArithmeticTermTowerBounds.iterate_rename in work.
 moved mf sm source_model. moved mf src origin. moved mf room carrier_fit.
 pose proof (mf _ gd) as guard0;rewrite ordinary_ren in guard0.
 pose proof (mf _ d) as d0;rewrite signed_ren in d0. pose proof (mf _ b) as b0;rewrite signed_ren in b0.
 pose proof (mf _ fam) as form;rewrite Induction.actual_ren in form.
 pose (z':=ProductRule.action f z).
 pose proof (harvest _ _ _ _ _ z' source_model work (reflexive _ _) guard0 d0 b0 form) as kids.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticTermTowerBounds.increasing LambdaSite.levels _ _) source_model work origin) as root.
 pose proof (transitive _ _ _ _ (cost J (rn f Q)) carrier_fit) as allowed.
 eapply (with_rules J _ _ _ _ z');[exact source_model|exact work|apply ArithmeticTermTowerBounds.height_monotone;exact (ltac:(lia):528<=761)|exact guard0|].
 intros K g m mg nodes;rewrite completed_ren.
 moved mg root src1. moved mg work work_model. pose proof (mg _ kids) as inputs;rewrite seen_ren in inputs.
 pose proof (mg _ allowed) as budget.
 change (derives K (Le (capacity (rn g (Complete.carrier(it LambdaSite.levels (rn f Q))))) (rn g (rn f out)))) in budget.
 rewrite Complete.carrier_ren in budget.
 eapply (Tables.projected K (rn g (it LambdaSite.levels (rn f Q))) (rn g T));intros L j P mj pt _;rewrite completed_ren.
 moved mj src1 src2. moved mj work_model endmodel. pose proof (mj _ inputs) as inputs1;rewrite seen_ren in inputs1.
 pose proof (mj _ budget) as budget1. change (derives L (Le (capacity (rn j (Complete.carrier(rn g(it LambdaSite.levels(rn f Q)))))) (rn j(rn g(rn f out))))) in budget1.
 rewrite Complete.carrier_ren in budget1.
 pose (v:=ProductRule.action j (ProductRule.action g z')).
 eapply (write_packet _ _ _ _ v (rn j m));[exact endmodel|exact pt|exact src2| |exact budget1].
 eapply endpoint_rows;[exact endmodel|exact pt|exact inputs1|intro p;pose proof (mj _ (nodes p)) as ru;rewrite clause_ren in ru;exact ru].
Qed.
Theorem original_lambda_equality k (enough:814<=k):builder k OriginalPackets.original ArithmeticCheckerRules.rule_lambda_equality shape13.
Proof.
 open_rule shape13. pick_at f fits kids shape13 0 p0. pick_at f fits kids shape13 1 p1. pick_at f fits kids shape13 2 p2.
 lazymatch goal with inp:derives _ (rename_formula _ (evidence _ _ _ _ _ _)) |- _ => local_guards ArithmeticCheckerRules.rule_lambda_equality inp f V R gd end.
 pose (v:=fun i=>Var(f i)).
 change (derives G(ordinary (rn f V)(rn f R)v)) in gd.
 eapply (at_model G q);intros J h T mh _ work;rewrite completed_ren.
 moved mh M sm. moved mh root src. moved mh fits inc. moved mh budget cost0.
 pose proof (mh _ gd) as guards;rewrite ordinary_ren in guards.
 pose (z:=ProductRule.action h v).
 pose proof (mh _ p0) as dom0;rewrite pick_ren in dom0. pose proof (mh _ p1) as body0;rewrite pick_ren in body0.
 pose proof (mh _ p2) as fam0;rewrite pick_ren in fam0.
 eapply (assemble _ _ _ z);[exact work|exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc sm work src)|
 eapply Geometry.promote;[exact inc|exact sm|exact work|exact guards]|
 eapply from_pick;[exact work|exact dom0]|eapply from_pick;[exact work|exact body0]|eapply picked;[apply reflexive|exact work|exact fam0]|
 eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact enough|exact cost0]].
Qed.
Check original_lambda_equality.
Print Assumptions endpoint_rows.
Print Assumptions original_lambda_equality.
