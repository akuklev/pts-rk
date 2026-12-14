(** Assemble the original variable packet at its observed classifier. The
    all-index formation proof below discharges the positive-index interface. *)
From SourceInduction Require Export VariableEdge VariableContext LambdaRule.
From SourceInduction Require VariableFormation.
From BinderConstruction Require Induction.
From TreePilot Require Storage Complete.
From OriginalCutAllocation Require Price.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticNaturalFunctionality ArithmeticCallArguments ArithmeticCallCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn := rename_term.
Local Abbreviation U := (unary TSort).
Local Abbreviation rr Q R op xs := (fact R (Succ Q) op xs).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation ext := (binary GExtend).
Definition formed W S ds C X := ArithmeticBoundedQuantifierBlocks.exists_block 2 W
 (rr (up 2 W) (up 2 S) Tree [Var 0;tj (up 2 ds)(up 2 C)(up 2 X)(U (Var 1))]).
Lemma formed_ren W S ds C X f:rename_formula f (formed W S ds C X)=formed (rn f W)(rn f S)(rn f ds)(rn f C)(rn f X).
Proof. unfold formed;rewrite ArithmeticBoundedClauseSyntax.block_rename,fact_rename;cbn [map rename_term];
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma put G W S ds C X g p (tr:derives G (rr W S Tree [p;tj ds C X (U g)])):derives G (formed W S ds C X).
Proof.
 apply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>nth i [p;g] Zero)).
 - intros [|[|i]] h;try lia;cbn [nth];first [exact (within _ _ _ _ _ 0 tr)|in_label tr].
 - rewrite fact_subst;cbn [map subst_term];rewrite Declaration.tj_sub,ArithmeticTypedVariable.unary_subst,
   !ArithmeticLocalAssignments.assign_up;exact tr.
Qed.
Lemma recontext G W S ds C D X g (eq:derives G (Eq C D))
 (proof:derives G (Induction.actual W S (tj ds D X (U g)))):derives G (formed W S ds C X).
Proof.
 eapply ex_elim;[exact proof|]. unfold shift_formula;rewrite formed_ren. match goal with |-derives (?H::?J) _=>
 pose (mf:=under_binder G H);pose (row:=and_right _ _ _ (here J H)) end.
 eapply put,transport_typing;[exact row|apply eq_reflexivity|exact (mf _ eq)|apply eq_reflexivity|apply eq_reflexivity].
Qed.
Lemma zero_formation G Q R W S ds C n X b
 (m:derives G (model Q R (Succ Q))) (consumer:derives G (model W S (Succ W))) (room:derives G (Le (VariableEdge.width Q) W))
 (len:derives G (rr Q R Natural [ds;n])) (ctx:derives G (rr Q R Context [n;C]))
 (lk:derives G (rr Q R Lookup [C;Zero;X])) (wf:derives G (rr Q R Tree [b;cj ds C])):
 derives G (formed W S ds C X).
Proof.
 eapply (VariableContext.at_lookup _ _ _ _ _ _ _ _ _ m wf lk);intros J f d v D A mf site. rewrite formed_ren.
 moved mf m sm. moved mf consumer dest. moved mf len ln. moved mf ctx ct. moved mf lk obs. moved mf wf after.
 pose (eq:=and_left _ _ _ site). pose (dn:=and_left _ _ _ (and_right _ _ _ site)).
 pose (sn:=and_right _ _ _ (and_right _ _ _ site)).
 pose (same:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ sm ln sn).
 assert (wf':derives J (rr (rn f Q) (rn f R) Tree [rn f b;cj (rn f ds) (ext D A)])).
 { eapply two_equal;[apply eq_reflexivity| |exact after]. apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eq]. }
 eapply (VariableEdge.newest _ (rn f Q) (rn f R) (rn f W) (rn f S) d v (rn f ds) D A (rn f X) (rn f b));
 [exact sm|exact dest|pose proof (mf _ room) as r;change (derives J (Le (rn f (VariableEdge.width Q)) (rn f W))) in r;
 rewrite VariableEdge.width_ren in r;exact r|exact dn|exact sn|eapply two_equal;[exact same|exact eq|exact ct]|
 eapply ArithmeticCallArguments.three_equal;[exact eq|apply eq_reflexivity|apply eq_reflexivity|exact obs]|exact wf'|].
 intros K h g mh proof. rewrite formed_ren. eapply recontext;[moved mh eq eq';exact eq'|exact proof].
Qed.
Definition positive_formation k := forall G Q R W S ds C n a i X b,
 derives G (model Q R (Succ Q))->derives G (model W S (Succ W))->derives G (Le (it (k-6) Q) W)->
 derives G (rr Q R Natural [ds;n])->derives G (rr Q R Context [n;C])->derives G (rr Q R Natural [a;i])->
 derives G (rr Q R Lookup [C;i;X])->derives G (Le (Succ i) n)->derives G (Le (Succ Zero) i)->
 derives G (rr Q R Tree [b;cj ds C])->derives G (formed W S ds C X).

Lemma width_paid G Q:derives G (Le (VariableEdge.width Q) (it 303 Q)).
Proof.
 unfold VariableEdge.width. eapply transitive;[apply store_floor|].
 eapply transitive;[apply (Storage.cost_table _ _ (Price.destination Q)),reflexive|].
 change (derives G (Le (it Storage.table_cost (it (135+115) Q)) (it 303 Q))).
 rewrite <-ArithmeticTermTowerBounds.iterate_add. apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma at_context k G Q R W S ds C n a i X b (wide:814<=k) (prev:positive_formation k)
 (m:derives G (model Q R (Succ Q))) (consumer:derives G (model W S (Succ W))) (room:derives G (Le (it (k-6) Q) W))
 (len:derives G (rr Q R Natural [ds;n])) (ctx:derives G (rr Q R Context [n;C])) (num:derives G (rr Q R Natural [a;i]))
 (lk:derives G (rr Q R Lookup [C;i;X])) (fits:derives G (Le (Succ i) n)) (wf:derives G (rr Q R Tree [b;cj ds C])):
 derives G (formed W S ds C X).
Proof.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.discrete G Zero i (zero _ _))| |].
 - eapply zero_formation;[apply under;exact m|apply under;exact consumer| |apply under;exact len|apply under;exact ctx| |apply under;exact wf].
   + apply under. eapply transitive;[apply width_paid|]. eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 303 (k-6));lia|exact room].
   + eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply symmetry,here|apply eq_reflexivity|apply under;exact lk].
 - eapply (prev _ Q R W S ds C n a i X b);first [apply here|apply under;assumption].
Qed.
Print Assumptions zero_formation.
Print Assumptions at_context.

Lemma write_variable G V R W S c ds C a X out
 (m:derives G (model V R (Succ V))) (dest:derives G (model W S (Succ W))) (inc:derives G (Le V W))
 (table:derives G (Le S (capacity W))) (room:derives G (Le (capacity W) out))
 (src:derives G (rr V R Tree [c;tj ds C (unary TVar a) X])) (classifier:derives G (formed W S ds C X)):
 derives G (completed out c (tj ds C (unary TVar a) X)).
Proof.
 pose (p:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc m dest src).
 eapply (from_decoded false _ W S out c ds C (unary TVar a) (unary TVar a) X);
 [eapply transitive;[apply store_floor|exact room]|eapply transitive;[exact table|exact room]|exact room|exact dest|exact p|].
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact classifier]. unfold ArithmeticQuantifierBlocks.raise;rewrite decoded_ren.
 match goal with |-derives (?H::?J) _=>pose(mf:=under_block 2 G W H);pose(form:=here J H) end.
 moved mf p root. eapply emit;[exact root|exact root|exact form].
Qed.

Lemma from_variable k G V R c ds C n a i X out (wide:814<=k) (prev:positive_formation k)
 (m:derives G (model V R (Succ V))) (src:derives G (rr V R Tree [c;tj ds C (unary TVar a) X]))
 (len:derives G (rr V R Natural [ds;n])) (ctx:derives G (rr V R Context [n;C])) (num:derives G (rr V R Natural [a;i]))
 (lk:derives G (rr V R Lookup [C;i;X])) (fits:derives G (Le (Succ i) n)) (budget:derives G (Le (it k V) out)):
 derives G (completed out c (tj ds C (unary TVar a) X)).
Proof.
 eapply ex_elim;[exact (Subtree.from_tree _ V R c (Labels.typing (ArithmeticTreeCodes.pair_term (unary TVar a) X)) ds C m src)|].
 unfold shift_formula;rewrite completed_ren.
 match goal with |-derives (?H::?K) _=>pose (mf:=under_binder G H);pose (wf:=and_right _ _ _ (here K H)) end.
 eapply (at_model _ (it (k-6) (rn Datatypes.S V)));intros J h T mh table dest. rewrite completed_ren.
 rewrite ArithmeticTermTowerBounds.iterate_rename in table,dest.
 moved mf src r0. moved mh r0 origin. moved mf m m0. moved mh m0 sm.
 eapply (write_variable _ _ _ _ T);[exact sm|exact dest|apply ArithmeticTermTowerBounds.increasing|exact table| |exact origin|].
 - eapply transitive;[apply (price 6 _ _ _ _ ltac:(lia) (reflexive _ _) (reflexive _ _))|].
   rewrite <-ArithmeticTermTowerBounds.iterate_add. replace (6+(k-6)) with k by lia.
   moved mf budget b0. moved mh b0 b. exact b.
 - eapply (at_context k _ _ _ _ T _ _ (rn h (rn Datatypes.S n)) (rn h (rn Datatypes.S a)) (rn h (rn Datatypes.S i)) _ (rn h (Var 0)));
    [exact wide|exact prev|exact sm|exact dest|apply reflexive|..].
   all:first [moved mf len z;moved mh z y;exact y|moved mf ctx z;moved mh z y;exact y|
    moved mf num z;moved mh z y;exact y|moved mf lk z;moved mh z y;exact y|exact (mh _ (mf _ fits))|moved mh wf y;exact y].
Qed.
Definition shape3 := fst (snd (snd (snd all_layouts))).
Theorem variable_builder k (wide:814<=k) (prev:positive_formation k):builder k original _ shape3.
Proof.
 open_rule shape3. local_guards ArithmeticCheckerRules.rule_variable raw f V R gd.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ raw)))))) as index_fits.
 eapply (from_variable k _ _ _ _ _ _ (Var (f 2)) _ (Var (f 5)));[exact wide|exact prev|exact M|exact root|
   pull gd|pull gd|pull gd|pull gd|exact index_fits|].
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact fits|exact budget].
Qed.
Print Assumptions variable_builder.

Theorem positive k (room:309<=k):positive_formation k.
Proof.
 intros G Q R W S ds C n a i X b sm dm fit dn ct _ lk ix _ wf.
 eapply (VariableFormation.at_lookup _ Q R W S ds C n i X b);[exact sm|exact dm| |exact dn|exact ct|exact lk|exact ix|exact wf].
 eapply transitive;[apply width_paid|]. eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 303 (k-6));lia|exact fit].
Qed.
Theorem original_variable k (wide:814<=k):builder k original _ shape3.
Proof. exact(variable_builder k wide (positive k ltac:(lia))). Qed.
Print Assumptions original_variable.
