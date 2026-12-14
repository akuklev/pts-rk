(** An atomic read preserves the head of a variable-headed application spine. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRelativeArgumentPruning ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticReadbackLeafSteps ArithmeticReadbackNodeCases
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticFusedOccurrenceCopyVariableSpine ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated
 ArithmeticSourceModelWitnesses ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticFormulaActions
 ArithmeticBoundedClauseSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds ArithmeticDigitSubstitution ArithmeticTreeDeductions
 ArithmeticDevelopedSignedEnclosingReturn ArithmeticDevelopedTypedInert ArithmeticDevelopedSweptClassifier
 ArithmeticDevelopedRigidReturn ArithmeticSourceBinderOffsets ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticCapturedApplicationRead ArithmeticTypedSourcePackets ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticDevelopedPhysicalOperandTransport ArithmeticFusedHigherCalleeHistory ArithmeticTermTowerBounds ArithmeticCapturedBinderRead.
Module ArithmeticDevelopedEnclosingAtomic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation atomic Q n t d u:=(ArithmeticNormalizedFacts.fact(normal_table Q)(Succ(normal_bound Q))ReadA[n;t;d;u]).
Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyVariableSpine.model.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

(** Invert the output field of the literal atomic-read rules. *)
Definition output_plan tag:ArithmeticRelativeArgumentPruning.plan (slot ReadA) 3 tag (selected ReadA)
 (ArithmeticNormalizedInversion.atomic_cases tag).
Proof. destruct tag;unfold selected,ArithmeticNormalizedInversion.atomic_cases;ArithmeticNormalizedInversion.build_plan. Defined.

Lemma variable_output G Q n t d x (cfg:derives G(conditions Q))(a:derives G(atomic Q n t d(var x))):
 derives G(Eq t(var x)).
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticNormalizedInversion.selected_view G ReadA 3 TVar _ (output_plan TVar)
 _ _ _ _ _ [n;t;d;var x] x eq_refl (normal_model _ _ cfg) a)].
 split;[exact(ArithmeticReadbackLeafSteps.copied G true _ _ _ _ _ n t d(var x))|exact tt].
Qed.

Lemma application_output G Q n t d u v X (cfg:derives G(conditions Q))(a:derives G(atomic Q n t d(app u v)))
 (go:forall J f F A dh,mv G J f->derives J(Eq(app F A)(rn f t))->
 derives J(atomic(rename_parameters f Q)(rn f n)F dh(rn f u))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticNormalizedInversion.selected_view G ReadA 3 TApp _ (output_plan TApp)
 _ _ _ _ _ [n;t;d;app u v] _ eq_refl (normal_model _ _ cfg) a)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives (?W::?K) _=>
  pose(xs:=[n;t;d;app u v]);
  pose(args:=fun i=>ArithmeticRelativeHornArguments.argument (W::K) read_application (syntax_table Q)(Succ(syntax_bound Q))
    (normal_table Q)(Succ(normal_bound Q))(slot ReadA)(ArithmeticReadbackNodeCases.arguments ArithmeticBinaryConstructors.AppNode) xs i eq_refl (here K W));
  pose proof(args 0)as en;pose proof(args 1)as et;pose proof(args 3)as eu;
  pose proof(ArithmeticReadbackNodeCases.first_premise _ ArithmeticBinaryConstructors.AppNode _ _ _ _ (query ReadA xs)(here K W))as sub;
  pose(m:=ArithmeticSourceModelWitnesses.under_block 7 G (normal_bound Q) W) end.
 unfold xs in en,et,eu;cbn [ArithmeticReadbackNodeCases.arguments nth]in en,et,eu.
 unfold up in eu;rewrite ArithmeticBinaryConstructors.binary_rename in eu.
 pose proof(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eu)as head.
 eapply(go _ _ (Var 1)(Var 2)(Var 3)m);[exact et|].
 eapply ArithmeticFactTransport.transport;[|exact sub];eqs.
Qed.

(** Induct on the read endpoint. At an application the left child is
    strictly smaller, whereas the source argument and its read can change. *)
Definition point D Z C Q u n d t := Imp(And(row D Z u)(And(atomic Q n t d u)(Le t C)))(inert C t).
Definition line D Z C Q u:=ArithmeticBoundedQuantifierBlocks.alls 3(normal_bound Q)(point(up 3 D)(up 3 Z)(up 3 C)(up_parameters 3 Q)(up 3 u)(Var 0)(Var 1)(Var 2)).
Definition property D Z C Q:=line(shift_term D)(shift_term Z)(shift_term C)(rename_parameters S Q)(Var 0).
Lemma point_sub D Z C Q u n d t f:subst_formula f(point D Z C Q u n d t)=
 point(st f D)(st f Z)(st f C)(subst_parameters f Q)(st f u)(st f n)(st f d)(st f t).
Proof. unfold point;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_sub,ArithmeticFusedOccurrenceCopySpineClosed.inert_sub.
 unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma point_ren D Z C Q u n d t f:rename_formula f(point D Z C Q u n d t)=
 point(rn f D)(rn f Z)(rn f C)(rename_parameters f Q)(rn f u)(rn f n)(rn f d)(rn f t).
Proof. unfold point;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren,ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,
 ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma line_sub D Z C Q u f:subst_formula f(line D Z C Q u)=line(st f D)(st f Z)(st f C)(subst_parameters f Q)(st f u).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma line_ren D Z C Q u f:rename_formula f(line D Z C Q u)=line(rn f D)(rn f Z)(rn f C)(rename_parameters f Q)(rn f u).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma prop_inst D Z C Q u:inst u(property D Z C Q)=line D Z C Q u.
Proof. unfold property,inst;rewrite line_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren D Z C Q f:rename_formula(lift_rename f)(property D Z C Q)=property(rn f D)(rn f Z)(rn f C)(rename_parameters f Q).
Proof. unfold property;rewrite line_ren,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma prior_ren D Z C Q u f:rename_formula f(before(property D Z C Q)u)=before(property(rn f D)(rn f Z)(rn f C)(rename_parameters f Q))(rn f u).
Proof. rewrite before_rename,prop_ren;reflexivity. Qed.
Lemma line_bounded D Z C Q u:bounded(line D Z C Q u).
Proof. apply alls_bounded,bounded_imp;[apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|
 apply bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_le]]|apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded]. Qed.
Lemma use G D Z C Q u n d t (l:derives G(line D Z C Q u))(cell:derives G(row D Z u))
 (at0:derives G(atomic Q n t d u))(bound:derives G(Le t C)):derives G(inert C t).
Proof.
 pose(s:=fun j=>nth j[n;d;t]Zero).
 pose(b:=fun j=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ReadA [n;t;d;u]j at0).
 assert(fit:forall i,i<3->derives G(Le(s i)(normal_bound Q)))by(intros [|[|[|i]]] lt0;first[exact(b 0)|exact(b 2)|exact(b 1)|lia]).
 pose proof(ArithmeticUniversalBlocks.assigned 3 G(normal_bound Q)_ s fit l)as h;rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 eapply imp_elim;[exact h|apply and_intro;[exact cell|apply and_intro;assumption]].
Qed.

Lemma rebuild G D Z C Q u n d t (tab:derives G(model D Z))(cfg:derives G(conditions Q))(prev:derives G(before(property D Z C Q)u))
 (cell:derives G(row D Z u))(at0:derives G(atomic Q n t d u))(bound:derives G(Le t C)):derives G(inert C t).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyVariableSpine.open_row G D Z u(inert C t)tab cell).
 - intros J f x m shape;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
   pose proof(m _ at0)as a;rewrite ArithmeticNormalizedFacts.fact_rename in a.
   assert(av:derives J(atomic(rename_parameters f Q)(rn f n)(rn f t)(rn f d)(var x))).
   { eapply ArithmeticFactTransport.transport;[|exact a];repeat first[split|apply eq_reflexivity|apply symmetry;exact shape|exact tt]. }
   pose(eq0:=variable_output J(rename_parameters f Q)(rn f n)(rn f t)(rn f d)x ltac:(lift m cfg conditions_rename)av).
   eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact(symmetry _ _ _ eq0)|].
   apply ArithmeticFusedOccurrenceCopySpineClosed.variable;exact(left_equality _ _ _ _ eq0(m _ bound)).
 - intros J f a b m shape child;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
   pose(q:=rename_parameters f Q).
   pose proof(m _ at0)as at1;rewrite ArithmeticNormalizedFacts.fact_rename in at1.
   assert(aa:derives J(atomic q(rn f n)(rn f t)(rn f d)(app a b))).
   { eapply ArithmeticFactTransport.transport;[|exact at1];repeat first[split|apply eq_reflexivity|apply symmetry;exact shape|exact tt]. }
   pose(sm:=right_equality _ _ _ _ shape(ArithmeticBinaryConstructors.first_bound J TApp a b)).
   pose(prior:=ltac:(lift m prev prior_ren):derives J(before(property(rn f D)(rn f Z)(rn f C)q)(rn f u))).
   pose proof(ArithmeticPrefixRules.use_row J _ _ _ prior sm)as ih;rewrite prop_inst in ih.
   eapply(application_output J q(rn f n)(rn f t)(rn f d)a b(inert(rn f C)(rn f t))ltac:(lift m cfg conditions_rename)aa).
   intros K g F A dh more left rd;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
   pose(limit:=left_equality _ _ _ _ (symmetry _ _ _ left)(more _ (m _ bound))).
   eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact left|].
   apply ArithmeticFusedOccurrenceCopySpineClosed.application;[exact limit|].
   eapply(use K(rn g(rn f D))(rn g(rn f Z))(rn g(rn f C))(rename_parameters g q)(rn g a)(rn g(rn f n))dh F).
   + lift more ih line_ren.
   + lift more child ArithmeticFusedOccurrenceCopyVariableSpine.row_ren.
   + exact rd.
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(ArithmeticBinaryConstructors.first_bound K TApp F A)|exact limit].
Qed.

Theorem at_table G D Z C Q u n d t (tab:derives G(model D Z))(cfg:derives G(conditions Q))
 (cell:derives G(row D Z u))(at0:derives G(atomic Q n t d u))(bound:derives G(Le t C)):derives G(inert C t).
Proof.
 assert(all0:derives G(All(property D Z C Q))).
 { apply ArithmeticStrongInduction.course_of_values;[apply line_bounded|].
   apply all_intro,imp_intro. match goal with |-derives (?F::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(J:=F::K);pose(old:=here K F)end.
   assert(prev:derives J(before(property(shift_term D)(shift_term Z)(shift_term C)(rename_parameters S Q))(Var 0))).
   { change(derives J(before(property(rn S D)(rn S Z)(rn S C)(rename_parameters S Q))(Var 0)));rewrite <-prop_ren;exact old. }
   unfold property at 1;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
   pose(q:=rename_parameters S Q).
   match goal with |-derives (?T::?K) _=>pose(move:=fun X (x:derives J X)=>under _ T _ (push 3(normal_bound q)J X x));
     pose(given:=here K T);pose(J1:=T::K) end.
   eapply(rebuild J1(up 3(shift_term D))(up 3(shift_term Z))(up 3(shift_term C))(up_parameters 3 q)(up 3(Var 0))(Var 0)(Var 1)(Var 2)).
   - pose proof(m _ tab)as h;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in h;pose proof(move _ h)as z;unfold raise in z;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in z;exact z.
   - pose proof(m _ cfg)as h;rewrite conditions_rename in h;pose proof(move _ h)as z;unfold raise in z;rewrite conditions_rename in z;exact z.
   - pose proof(move _ prev)as z;unfold raise in z;rewrite prior_ren in z;exact z.
   - exact(and_left _ _ _ given).
   - exact(and_left _ _ _ (and_right _ _ _ given)).
   - exact(and_right _ _ _ (and_right _ _ _ given)). }
 pose proof(all_elim _ _ u all0)as l;rewrite prop_inst in l;exact(use _ _ _ _ _ _ _ _ _ l cell at0 bound).
Qed.

Theorem at_read G D C Q u n d t (cfg:derives G(conditions Q))(end_spine:derives G(inert D u))
 (at0:derives G(atomic Q n t d u))(bound:derives G(Le t C)):derives G(inert C t).
Proof.
 eapply(ArithmeticFusedOccurrenceCopySpineClosed.fresh G D(inert C t));intros J f Z m budget tab;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 eapply(at_table J(rn f D)Z(rn f C)(rename_parameters f Q)(rn f u)(rn f n)(rn f d)(rn f t)tab ltac:(lift m cfg conditions_rename)).
 - eapply ArithmeticFusedOccurrenceCopySpineClosed.at_table;[exact budget|exact tab|lift m end_spine ArithmeticFusedOccurrenceCopySpineClosed.inert_ren].
 - lift m at0 ArithmeticNormalizedFacts.fact_rename.
 - exact(m _ bound).
Qed.

(** A variable-headed application has a variable-headed left subterm in the
    same bounded table, even if its right argument changed during readback. *)
Lemma left_row G D Z u v (tab:derives G(model D Z))(cell:derives G(row D Z(app u v))):derives G(row D Z u).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyVariableSpine.open_row G D Z(app u v)(row D Z u)tab cell).
 - intros J f x m eq;apply false_elim;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
   exact(ArithmeticTreeDeductions.unary_distinct J TVar TApp _ _ ltac:(discriminate) eq).
 - intros J f a b m eq head;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren.
   rewrite ArithmeticBinaryConstructors.binary_rename in eq.
   exact(ArithmeticFusedOccurrenceCopyVariableSpine.change J _ _ a(rn f u)(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq)head).
Qed.
Lemma operator_spine G D u v (sp:derives G(inert D(app u v))):derives G(inert D u).
Proof.
 apply ArithmeticFusedOccurrenceCopySpineClosed.intro;intros J f Z m budget tab.
 pose proof(m _ sp)as r;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticBinaryConstructors.binary_rename in r.
 eapply(left_row J(rn f D)Z(rn f u)(rn f v)tab).
 exact(ArithmeticFusedOccurrenceCopySpineClosed.at_table J _ _ Z budget tab r).
Qed.

Local Abbreviation pack:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Lemma typed_spine G P Q n D y V c j U B F A (mp:derives G(models P))(mq:derives G(conditions Q))
 (packet:derives G(pack P n D y V c j))(product:derives G(Eq V(pi U B)))(shape:derives G(Eq y(app F A))):
 derives G(inert y y).
Proof.
 eapply(ArithmeticDevelopedSweptClassifier.together G P Q(inert y y)mp mq);intros J f M m cfg incl _.
 rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 pose(p:=ArithmeticDevelopedSignedEnclosingReturn.input_up J(rename_parameters f P)M _ _ _ _ _ _ incl
    ltac:(lift m packet ArithmeticSourceBinderOffsets.input_ren)).
 pose proof(m _ product)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 eapply(ArithmeticDevelopedTypedInert.at_product J M(rn f n)(rn f D)(rn f y)(rn f y)(rn f U)(rn f B)cfg).
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ p))];eqs.
 - exact(and_right _ _ _ (and_left _ _ _ p)).
 - exact(ArithmeticDevelopedRigidReturn.not_lambda J TApp _ (rn f y) ltac:(discriminate) sh).
 - apply reflexive.
Qed.

Theorem kept_atomic G P Q n D y V c j U B F A d cap Z (mp:derives G(models P))(mq:derives G(conditions Q))
 (packet:derives G(pack P n D y V c j))(product:derives G(Eq V(pi U B)))
 (room:derives G(Le(app F A)cap))(suffix:derives G(Not(inert cap(app F A)))):
 ArithmeticCapturedApplicationRead.neutral G Q n F A d y Z ArithmeticCapturedApplicationRead.wrap.
Proof.
 intros J f dh dk left right m shape _ readF _;apply false_elim.
 pose proof(m _ suffix)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticBinaryConstructors.binary_rename in no.
 pose proof(m _ room)as wide;cbn[rename_formula]in wide;rewrite ArithmeticBinaryConstructors.binary_rename in wide.
 pose proof(m _ product)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions(rename_parameters f Q))).
 pose(sp:=typed_spine J(rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f D)(rn f y)(rn f V)(rn f c)(rn f j)(rn f U)(rn f B)left right
   ltac:(lift m mp ArithmeticTypedSourceTransfer.models_rename)cfg ltac:(lift m packet ArithmeticSourceBinderOffsets.input_ren)e shape).
 pose(ep:=ArithmeticFusedOccurrenceCopySpineGenerated.change J(rn f y)(rn f y)(app left right)shape sp).
 eapply imp_elim;[exact no|apply ArithmeticFusedOccurrenceCopySpineClosed.application;[exact wide|]].
 eapply(at_read J(rn f y)(rn f cap)(rename_parameters f Q)left(rn f n)dh(rn f F)cfg
   (operator_spine J(rn f y)left right ep)readF).
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(ArithmeticBinaryConstructors.first_bound J TApp(rn f F)(rn f A))|exact wide].
Qed.

Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation weak Q n t w u:=(ArithmeticNormalizedFacts.fact(normal_table Q)(Succ(normal_bound Q))WeakTarget[n;t;w;u]).
Definition paid_conversion G Q n F A script y limit Z:=forall J f w h target,mv G J f->
 derives J(Eq(rn f script)(binary CConversion w h))->
 derives J(weak(rename_parameters f Q)(rn f n)(app(rn f F)(rn f A))w target)->
 derives J(read(rename_parameters f Q)(rn f n)target h(rn f y))->
 derives J(And(Le(Succ w)(rn f limit))(Le(Succ h)(rn f limit)))->derives J(rename_formula f Z).
Lemma at_conversion G Q n F A script y limit Z (fee:derives G(Le script limit))
 (go:paid_conversion G Q n F A script y limit Z):ArithmeticCapturedApplicationRead.conversion G Q n F A script y Z.
Proof.
 intros J f w h target m eq step tail;eapply(go J f w h target m eq step tail).
 pose(bound:=left_equality _ _ _ _ eq(m _ fee)).
 apply and_intro;eapply transitive;[apply ArithmeticBinaryConstructors.first_bound|exact bound|apply ArithmeticBinaryConstructors.second_bound|exact bound].
Qed.

(** The first enclosing application has just two continuations. Its stored beta
    presents the signed declaration. A kept application presents an actual
    weak target of its own operator and the charged read of that target. *)
Import ArithmeticDevelopedSignedEnclosingReturn.ArithmeticDevelopedSignedEnclosingReturn.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Definition weak_response G n phys (w:enclosure G n phys) P Q D y T c j limit Z:=
 forall J f bit v,mv G J f->
 placement J(rr f(parent_table _ _ _ w))bit v(rn f n)(rn f(child _ _ _ w))(rn f(child_mark _ _ _ w))
 (rn f(sibling _ _ _ w))(rn f(sibling_mark _ _ _ w))(rn f phys)(rn f(inner_mark _ _ _ w))(rn f(whole _ _ _ w))(rn f(whole_mark _ _ _ w))->
 match bit with
 |None=>lambda_return J(rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f D)(rn f y)(rn f T)(rn f c)(rn f j)
    (v 7)(v 11)(rn f limit)(rename_formula f Z)
 |Some ArithmeticWorkerBodyParallelProgram.ApplicationHead=>
    derives J(Not(inert(rn f(bound _ _ _ w))(app(v 7)(v 11))))->
    forall K g script,mv J K g->derives K(Le script(rn g(rn f limit)))->
      paid_conversion K(rename_parameters g(rename_parameters f Q))(rn g(rn f n))
      (rn g(v 7))(rn g(v 11))script(rn g(rn f y))(rn g(rn f limit))(rename_formula g(rename_formula f Z))
 |Some _=>unit
 end.

Theorem at_parent G n phys (w:enclosure G n phys) P Q D y T c j limit U B Z (mp:derives G(models P))(mq:derives G(conditions Q))
 (packet:derives G(pack P n D y T c j))(product:derives G(Eq T(pi U B)))(go:weak_response G n phys w P Q D y T c j limit Z):
 response G n phys w P Q D y T c j limit Z.
Proof.
 intros J f bit v m place;pose(cont:=go J f bit v m place).
 destruct bit as [h|];[destruct h|];try exact cont.
 intros guard K g script more fee;split;[|exact(at_conversion K _ _ _ _ script _ _ _ fee(cont guard K g script more fee))].
 pose(parent:=parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ place).
 pose(room:=m _ (and_left _ _ _ (suffix_result _ _ _ w))).
 assert(fits:derives J(Le(app(v 7)(v 11))(rn f(bound _ _ _ w)))).
 {eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(ArithmeticBinaryConstructors.first_bound J TApp(app(v 7)(v 11))(v 8))|].
  eapply left_equality;[exact(symmetry _ _ _ parent)|exact room]. }
 pose proof(more _ fits)as r;cbn[rename_formula]in r;rewrite ArithmeticBinaryConstructors.binary_rename in r.
 pose proof(more _ guard)as guard2;unfold Not in guard2;cbn[rename_formula]in guard2;
   rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticBinaryConstructors.binary_rename in guard2.
 pose proof(m _ product)as prod;cbn[rename_formula]in prod;rewrite ArithmeticBinaryConstructors.binary_rename in prod.
 pose proof(more _ prod)as prod2;cbn[rename_formula]in prod2;rewrite ArithmeticBinaryConstructors.binary_rename in prod2.
 eapply kept_atomic;[| | |exact prod2|exact r|exact guard2].
 - pose proof(m _ mp)as h;rewrite ArithmeticTypedSourceTransfer.models_rename in h;lift more h ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(m _ mq)as h;rewrite conditions_rename in h;lift more h conditions_rename.
 - pose proof(m _ packet)as h;rewrite ArithmeticSourceBinderOffsets.input_ren in h;lift more h ArithmeticSourceBinderOffsets.input_ren.
Qed.
(** Supply the existing source-payment theorem with its original lower row,
    charged substitutions and product grades at their original contexts. *)
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition on_receipts G n phys (w:enclosure G n phys) Z:=forall P Q Y D y V c j a t C value cost count script k L H da db U B ca i cb g,
 derives G(models P)->derives G(conditions Q)->derives G(conditions Y)->
 derives G(pack P n D y V c j)->derives G(ArithmeticDevelopedPhysicalOperandTransport.receipt Q cost n a t phys y)->derives G(ArithmeticDevelopedPhysicalOperandTransport.receipt Q cost n a C value V)->
 derives G(Le script(ArithmeticTermTowerBounds.iterate 2202 cost))->derives G(Le(Add count k)script)->derives G(Eq k(ArithmeticCapturedBinderRead.script false da db))->
 derives G(Eq V(pi U B))->derives G(ArithmeticFusedHigherCalleeHistory.observed_components Y n D j L H U B da db ca i cb g)->
 weak_response G n phys w P Q D y V c j(ArithmeticTermTowerBounds.iterate 2202 cost)Z.
Lemma at_receipts G n phys(w:enclosure G n phys)Z(go:on_receipts G n phys w Z):finish G n phys w Z.
Proof.
 intros P Q Y D y V c j a t C value cost count script k L H da db U B ca i cb g
   mp mq my packet subject classifier bill clock split0 product signed.
 eapply at_parent;[exact mp|exact mq|exact packet|exact product|].
 exact(go P Q Y D y V c j a t C value cost count script k L H da db U B ca i cb g
   mp mq my packet subject classifier bill clock split0 product signed).
Qed.
Local Abbreviation twice I:=(future(future I)).
Theorem at_source_response G n phys(w:enclosure G n phys)Z
 (go:twice(twice(twice on_receipts)) G n phys w Z):twice(twice(twice finish)) G n phys w Z.
Proof.
 intros A f m B g h C i j D k l E p q F r u.
 exact(at_receipts _ _ _ _ _ (go A f m B g h C i j D k l E p q F r u)).
Qed.
End ArithmeticDevelopedEnclosingAtomic.
Print Assumptions ArithmeticDevelopedEnclosingAtomic.at_read.
Print Assumptions ArithmeticDevelopedEnclosingAtomic.kept_atomic.
Print Assumptions ArithmeticDevelopedEnclosingAtomic.at_parent.
Print Assumptions ArithmeticDevelopedEnclosingAtomic.at_source_response.
