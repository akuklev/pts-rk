(** A binder/source-tree induction interface in one original input checker.
    The only derivation rows are the three displayed original trees. *)
From SubstitutionBinders Require Import Ops.
From OriginalCutAllocation Require Root Price AtRoot.
From OperandFrameWork Require Tables Funding.
From RetainedCut Require Cut Seed.
From TreePilot Require Complete Steps.
From BinderConstruction Require ChangedBinder PhysicalCut ShiftOne.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionCarrier ArithmeticDomainSyntax
  ArithmeticPairEnvelope ArithmeticHornModelSubstitution ArithmeticSubstitutionComposition.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation dom := (binary GExtend).
Local Abbreviation U := (unary TSort).
Local Abbreviation rn := rename_term.
Local Abbreviation one := (Succ Zero).
Local Abbreviation lab := CutConversion.Children.label.
Local Opaque Seed.pad Price.destination Complete.carrier.

Section Layout.
Variable q:bool.
Variable v:nat->term.
Let n:=v 0. Let d:=v 1. Let ds:=v 2. Let dd:=v 3.
Let D:=v 4. Let A:=v 5. Let N:=v 6. Let a:=v 7. Let av:=v 8.
Let g:=v 9. Let gv:=v 10. Let X:=v 11. Let Y:=v 12.
Let t:=v 13. Let u:=v 14. Let B:=v 15. Let t1:=v 16. Let u1:=v 17. Let B1:=v 18.
Let E:=dom D N.
Definition cut_slots := SubstRules.assign [ds;Succ n;dd;E;X;ChangedBinder.newest;t1;t;u1;u;B1;B].
Definition syntax_rows : list (opcode * list term) :=
 [(Natural,[d;n]);(Natural,[ds;Succ n]);(Context,[n;D]);(Context,[Succ n;dom D A]);
  (Scope,[n;A]);(Scope,[n;N]);(Natural,[a;av]);(Natural,[g;gv]);
  (Shift,[Zero;A;X]);(Shift,[Zero;N;Y]);(Shift,[one;t;t1]);(Shift,[one;u;u1]);(Shift,[one;B;B1]);
  (Scope,[Succ n;t]);(Scope,[Succ n;u]);(Scope,[Succ n;B]);
  (Natural,[nc 0;Zero]);(Lookup,[E;Zero;Y]);(Scope,[Succ n;Y]);(Scope,[Succ n;U g]);
  (Natural,[dd;Succ(Add n one)])].
Definition rows R Q := formulas (map (fun p => fact R (Succ Q) (fst p) (snd p)) syntax_rows).
Definition evidence R Q := formulas [rows R Q;PhysicalCut.guards R Q cut_slots;
  fact R (Succ Q) Tree [v 19;tj d D N (U a)];
  fact R (Succ Q) Tree [v 20;ej d D A N (U g)];
  fact R (Succ Q) Tree [v 21;lab q ds (dom D A) t u B]].
Definition result Q := AtRoot.returned (Complete.carrier (Price.destination Q)) (lab q ds E t u B).
End Layout.

Lemma rows_ren v R Q f : rename_formula f (rows v R Q) = rows (acted f v) (rn f R) (rn f Q).
Proof. unfold rows,syntax_rows;cbn [map fst snd formulas rename_formula];rewrite !fact_rename;
 cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;
 reflexivity. Qed.
Lemma evidence_ren q v R Q f : rename_formula f(evidence q v R Q)=evidence q (acted f v)(rn f R)(rn f Q).
Proof. unfold evidence;cbn [formulas rename_formula];rewrite rows_ren,PhysicalCut.guards_ren,!fact_rename;
 cbn [map];rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticTypedSourceApplicationRules.ej_rename,
 CutConversion.Children.label_ren,ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 unfold PhysicalCut.guards,PhysicalCut.sites,cut_slots;cbn [map formulas fst snd acted SubstRules.assign nth rename_term];
 rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma result_ren q v Q f : rename_formula f(result q v Q)=result q (acted f v)(rn f Q).
Proof. unfold result;rewrite AtRoot.returned_ren,Complete.carrier_ren,Price.dest_ren,
 CutConversion.Children.label_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Lemma installed G e M q v
 (base:e 18=v 0) (w:derives G(World.ready e)) (fund:derives G(Tables.rows(e 6)(Tables.aux e)))
 (mid:derives G(model(Seed.pad(e 6))M(Succ(Seed.pad(e 6)))))
 (h:derives G(evidence q v (e 1)(e 0))) :
 derives G (AtRoot.returned (Complete.carrier(e 2)) (lab q (v 2)(dom (v 4)(v 6))(v 13)(v 14)(v 15))).
Proof.
 pose(facts:=ltac:(slot 0 h):derives G(rows v (e 1)(e 0))).
 pose(subs:=ltac:(slot 1 h):derives G(PhysicalCut.guards (e 1)(e 0)(cut_slots v))).
 pose(cfg:=and_left _ _ _ w).
 pose(prom:=fun op xs=>ArithmeticRawSubstitutionCarrier.original_fact G (LiveFrames.config e) op xs cfg).
 pose(m:=ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config e) cfg).
 pose(rawM:=Ops.raw_model G e w).
 pose(sn:=ltac:(slot 1 facts):derives G(old e Natural[v 2;Succ(v 0)])).
 pose(le1:=ArithmeticSuccessorDeductions.successor_monotone G Zero (v 0)(zero _ _)).
 pose(oneQ:=transitive _ _ _ _ le1 (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural _ 1 sn))).
 eapply (ChangedBinder.from_three e M q (v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 8)(v 9)(v 10)
   (v 11)(v 12)(v 13)(v 14)(v 15)(v 16)(v 17)(v 18)(v 19)(v 20)(v 21)).
 unfold ChangedBinder.inputs,ChangedBinder.cut_args;rewrite base;cbn [formulas].
 do 3 (apply and_intro;[assumption|]).
 do 8 (apply and_intro;[first [slot 0 facts|slot 1 facts|slot 2 facts|slot 3 facts|slot 4 facts|
   slot 5 facts|slot 6 facts|slot 7 facts]|]).
 Ltac image w oneQ facts n lim i j := eapply (ShiftOne.named _ _ _ n _ _ w oneQ lim);
   [slot i facts|slot j facts].
 apply and_intro;[image w oneQ facts (v 0) (zero G (v 0)) 4 8|].
 apply and_intro;[image w oneQ facts (v 0) (zero G (v 0)) 5 9|].
 apply and_intro;[image w oneQ facts (Succ(v 0)) le1 13 10|].
 apply and_intro;[image w oneQ facts (Succ(v 0)) le1 14 11|].
 apply and_intro;[image w oneQ facts (Succ(v 0)) le1 15 12|].
 do 5 (apply and_intro;[apply prom;first [slot 16 facts|slot 17 facts|slot 18 facts|slot 19 facts|slot 20 facts]|]).
 apply and_intro;[exact(PhysicalCut.copy_guards _ _ _ _ _ _ m rawM
   (ArithmeticRawSubstitutionCarrier.source_to_target _ (LiveFrames.config e) cfg) subs)|].
 do 3 (apply and_intro;[first [slot 2 h|slot 3 h|slot 4 h]|]);apply eq_reflexivity.
Qed.

Lemma funds_ren B t f : rename_formula f (Tables.rows B t) = Tables.rows (rn f B) (acted f t).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,Tables.rows_sub,ArithmeticSubstitutionComposition.term_variables.
 unfold Tables.rows;cbn [formulas];rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.

Theorem construct G Q R q v (m:derives G(model Q R (Succ Q))) (h:derives G(evidence q v R Q)):
 derives G(result q v Q).
Proof.
 pose(facts:=ltac:(slot 0 h):derives G(rows v R Q)).
 pose(r:=ltac:(slot 2 h):derives G(fact R (Succ Q) Tree [v 19;tj (v 1)(v 4)(v 6)(U(v 7))])).
 eapply (Root.allocate G Q R (v 0)(v 1)(v 4)(U(v 7))(v 6) _ m ltac:(slot 5 facts)
   (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Tree _ 1 r))).
 intros J f O X S0 C T W H P e mv world fits;rewrite result_ren.
 eapply (Funding.unpack J e);intros K g tabs mw fund;rewrite result_ren.
 pose(ee:=Funding.place (acted g e) tabs).
 eapply (Cut.open_model K (Seed.pad (ee 6)));intros L k M mk mid;rewrite result_ren.
 pose(vv:=acted k(acted g(acted f v))). pose(eee:=acted k ee).
 assert(ww:derives L(World.ready eee)).
 { pose proof(mk _ (mw _ world)) as z;rewrite !World.ready_ren in z;exact z. }
 assert(funds:derives L(Tables.rows(eee 6)(Tables.aux eee))).
 { pose proof(mk _ fund) as z;rewrite funds_ren in z;exact z. }
 rewrite Seed.pad_ren in mid.
 pose proof(mk _ (mw _ (mv _ h))) as rows';rewrite !evidence_ren in rows'.
 pose(out:=installed L eee M q vv eq_refl ww funds mid rows').
 clearbody out. unfold result. change (derives L(AtRoot.returned (Complete.carrier (rn k(rn g(Price.destination(rn f Q)))))
   (lab q (vv 2)(dom(vv 4)(vv 6))(vv 13)(vv 14)(vv 15)))) in out.
 rewrite !Price.dest_ren in out;exact out.
Qed.
Print Assumptions construct.
