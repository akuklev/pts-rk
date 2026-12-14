(** Count the complete weak-head prefix of a charged enclosing read.
    All weak steps and the terminal read belong to the actual checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax
 ArithmeticSourceModelWitnesses ArithmeticHeadPathProgram ArithmeticFusedOccurrenceCopyHead ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticWitnessAssignments ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticAuxiliaryTypingConstructors ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticFactTransport
 ArithmeticDevelopedEnclosingAtomic ArithmeticDevelopedSignedEnclosingReturn ArithmeticDevelopedTypedInert ArithmeticDevelopedSweptClassifier
 ArithmeticSourceBinderOffsets ArithmeticTypedSourceTransfer ArithmeticFusedOccurrenceCopySpineClosed ArithmeticNormalizedInversion
 ArithmeticCapturedBinderRead ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticWorkerBodyParallelProgram ArithmeticAdditionOrder ArithmeticDomainSyntax ArithmeticClauseRenaming ArithmeticClauseAssignments.
Module ArithmeticDevelopedEnclosingSuffix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation fact Q op n t d u:=(ArithmeticNormalizedFacts.fact(normal_table Q)(Succ(normal_bound Q))op[n;t;d;u]).
Local Abbreviation head:=ArithmeticHeadPathProgram.fact. Local Abbreviation query0:=ArithmeticHeadPathProgram.query.
Local Abbreviation lam:=(binary TLam). Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition carrier Q:=query0(normal_bound Q)(normal_bound Q)(Succ(normal_bound Q))(normal_bound Q).
Definition table Q H:=ArithmeticHeadPathProgram.model(carrier Q)(normal_table Q)(Succ(normal_bound Q))H.
Lemma carrier_ren Q f:rn f(carrier Q)=carrier(rename_parameters f Q).
Proof. unfold carrier,query0;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma carrier_sub Q f:st f(carrier Q)=carrier(subst_parameters f Q).
Proof. unfold carrier,query0;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma table_ren Q H f:rename_formula f(table Q H)=table(rename_parameters f Q)(rn f H).
Proof. unfold table;rewrite ArithmeticHeadPathProgram.model_rename,carrier_ren;reflexivity. Qed.
Lemma query_extra_room G Q n t j u (vn:derives G(Le n(normal_bound Q)))(vt:derives G(Le t(normal_bound Q)))
 (vj:derives G(Le j(Succ(normal_bound Q))))(vu:derives G(Le u(normal_bound Q))):derives G(Le(query0 n t j u)(carrier Q)).
Proof. repeat first[assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Qed.
Lemma query_room G Q n t j u (vn:derives G(Le n(normal_bound Q)))(vt:derives G(Le t(normal_bound Q)))
 (vj:derives G(Le j(normal_bound Q)))(vu:derives G(Le u(normal_bound Q))):derives G(Le(query0 n t j u)(carrier Q)).
Proof. exact(query_extra_room G Q n t j u vn vt(successor_right _ _ _ vj)vu). Qed.
Definition field G Q op n t d u i (r:derives G(fact Q op n t d u)):derives G(Le(nth i[n;t;d;u]Zero)(normal_bound Q)):=
 ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ op [n;t;d;u]i r.

Definition terminal Q n u a y:=Or(fact Q ReadA n u a y)(shape true u).
Definition point Q H n t d y j u k a:=And(head(carrier Q)H n t j u)
 (And(Le(Add j k)d)(And(read Q n u k y)(terminal Q n u a y))).
Definition result Q H n t d y:=ArithmeticBoundedQuantifierBlocks.exists_block 4(normal_bound Q)
 (point(up_parameters 4 Q)(up 4 H)(up 4 n)(up 4 t)(up 4 d)(up 4 y)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma terminal_ren Q n u a y f:rename_formula f(terminal Q n u a y)=terminal(rename_parameters f Q)(rn f n)(rn f u)(rn f a)(rn f y).
Proof. unfold terminal;cbn[rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticFusedOccurrenceCopyHead.shape_ren;reflexivity. Qed.
Lemma terminal_sub Q n u a y f:subst_formula f(terminal Q n u a y)=terminal(subst_parameters f Q)(st f n)(st f u)(st f a)(st f y).
Proof. unfold terminal;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub;unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma point_ren Q H n t d y j u k a f:rename_formula f(point Q H n t d y j u k a)=
 point(rename_parameters f Q)(rn f H)(rn f n)(rn f t)(rn f d)(rn f y)(rn f j)(rn f u)(rn f k)(rn f a).
Proof. unfold point;cbn[rename_formula];rewrite ArithmeticHeadPathProgram.fact_rename,carrier_ren,ArithmeticTypedSourcePackets.read_rename,terminal_ren;reflexivity. Qed.
Lemma point_sub Q H n t d y j u k a f:subst_formula f(point Q H n t d y j u k a)=
 point(subst_parameters f Q)(st f H)(st f n)(st f t)(st f d)(st f y)(st f j)(st f u)(st f k)(st f a).
Proof. unfold point;cbn[subst_formula];rewrite ArithmeticHeadPathProgram.fact_subst,carrier_sub,terminal_sub,ArithmeticTypedSourcePackets.read_subst;reflexivity. Qed.
Lemma result_ren Q H n t d y f:rename_formula f(result Q H n t d y)=
 result(rename_parameters f Q)(rn f H)(rn f n)(rn f t)(rn f d)(rn f y).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub Q H n t d y f:subst_formula f(result Q H n t d y)=
 result(subst_parameters f Q)(st f H)(st f n)(st f t)(st f d)(st f y).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma result_bounded Q H n t d y:bounded(result Q H n t d y).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold point;apply bounded_and;[apply ArithmeticHeadPathProgram.fact_bounded|].
 apply bounded_and;[apply bounded_le|apply bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|]].
 unfold terminal;apply bounded_or;[apply ArithmeticNormalizedFacts.fact_bounded|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded]. Qed.

Lemma pack G Q H n t d y j u k a (vj:derives G(Le j(normal_bound Q)))(va:derives G(Le a(normal_bound Q)))
 (path:derives G(head(carrier Q)H n t j u))(cost:derives G(Le(Add j k)d))
 (receipt:derives G(read Q n u k y))(last:derives G(terminal Q n u a y)):derives G(result Q H n t d y).
Proof.
 unfold result;eapply(ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>nth i[a;k;u;j]Zero)).
 - intros [|[|[|[|i]]]] size;first[exact va|exact vj|exact(field G Q ReadN n u k y 1 receipt)|exact(field G Q ReadN n u k y 2 receipt)|lia].
 - rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;unfold point;repeat first[assumption|apply and_intro].
Qed.
Lemma open_result G Q H n t d y Z (r:derives G(result Q H n t d y))
 (go:forall J f j u k a,mv G J f->derives J(Le a(normal_bound(rename_parameters f Q)))->
 derives J(point(rename_parameters f Q)(rn f H)(rn f n)(rn f t)(rn f d)(rn f y)j u k a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 4(normal_bound Q));[|exact r];unfold raise.
 match goal with |-derives (?F::?K) _=>eapply(go _ (fun i:nat=>4+i)(Var 3)(Var 2)(Var 1)(Var 0));
 [apply ArithmeticSourceModelWitnesses.under_block|apply under;exact(ArithmeticClauseAssignments.variable_bound 4 (normal_bound Q) G 0 ltac:(lia))|exact(here K F)]end.
Qed.
Lemma stop G Q H n t d y a (tab:derives G(table Q H))(rd:derives G(read Q n t d y))(va:derives G(Le a(normal_bound Q)))
 (last:derives G(terminal Q n t a y)):derives G(result Q H n t d y).
Proof.
 eapply(pack G Q H n t d y Zero t d a);[apply zero|exact va| | |exact rd|exact last].
 - apply(ArithmeticHeadPathProgram.identity G(carrier Q)(normal_table Q)(Succ(normal_bound Q))H n t tab).
   apply query_room;first[exact(field _ Q ReadN _ _ _ _ 0 rd)|exact(field _ Q ReadN _ _ _ _ 1 rd)|apply zero].
 - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive].
Qed.

Lemma prepend G Q H n t d y w s h (tab:derives G(table Q H))(edge:derives G(fact Q WeakTarget n t w s))
 (sm:derives G(Le(Succ h)d))(size:derives G(Le d(normal_bound Q)))(tail:derives G(result Q H n s h y)):derives G(result Q H n t d y).
Proof.
 eapply(open_result G Q H n s h y(result Q H n t d y)tail).
 intros J f j u k a m va data;rewrite result_ren.
 pose(q:=rename_parameters f Q);pose(path:=and_left _ _ _ data);pose(cost:=and_left _ _ _ (and_right _ _ _ data)).
 pose(rd:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)));pose(last:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose(stage:=ltac:(lift m edge ArithmeticNormalizedFacts.fact_rename):derives J(fact q WeakTarget(rn f n)(rn f t)(rn f w)(rn f s))).
 assert(total:derives J(Le(Add(Succ j)k)(rn f d))).
 { eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact cost|exact(m _ sm)]. }
 pose(vj:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right J(Succ j)k)(transitive _ _ _ _ total(m _ size))).
 eapply(pack J q(rn f H)(rn f n)(rn f t)(rn f d)(rn f y)(Succ j)u k a vj va);[|exact total|exact rd|exact last].
   eapply(ArithmeticHeadPathProgram.step J(carrier q)(normal_table q)(Succ(normal_bound q))(rn f H)(rn f n)(rn f t)j u(rn f w)(rn f s));
   [lift m tab table_ren|exact path|exact stage| | |].
   - eapply transitive;[exact(field _ q WeakTarget _ _ _ _ 2 stage)|exact(ArithmeticCallBounds.call_field J Context [normal_bound q;normal_bound q;Succ(normal_bound q);normal_bound q]0)].
   - eapply transitive;[exact(field _ q WeakTarget _ _ _ _ 3 stage)|exact(ArithmeticCallBounds.call_field J Context [normal_bound q;normal_bound q;Succ(normal_bound q);normal_bound q]0)].
   - apply query_room;first[exact vj|exact(field _ q WeakTarget _ _ _ _ 0 stage)|exact(field _ q WeakTarget _ _ _ _ 1 stage)|exact(field _ q ReadN _ _ _ _ 1 rd)].
Qed.

(** Expose the clause of the actual ReadN entry, including its actual weak
    witness and the strictly smaller residual certificate in a conversion. *)
Lemma read_cases G Q n t d y X (cfg:derives G(conditions Q))(r:derives G(read Q n t d y))
 (atom:forall J f a,mv G J f->derives J(fact(rename_parameters f Q)ReadA(rn f n)(rn f t)a(rn f y))->derives J(rename_formula f X))
 (binder:forall J f,mv G J f->derives J(shape true(rn f t))->derives J(rename_formula f X))
 (step0:forall J f w s h,mv G J f->derives J(Le(Succ h)(rn f d))->
  derives J(fact(rename_parameters f Q)WeakTarget(rn f n)(rn f t)w s)->
  derives J(read(rename_parameters f Q)(rn f n)s h(rn f y))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticNormalizedFacts.cases G ReadN (normal_bound Q)(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))[n;t;d;y]X);
 [|exact(normal_model _ _ cfg)|exact r].
 split;[|split;[|split;[|exact tt]]];unfold ArithmeticRelativeHornCases.branch,raise.
 - match goal with |-derives (?W::?K) _=>
    pose(xs:=[n;t;d;y]);pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G(normal_bound Q)W);
    pose(args:=fun i=>ArithmeticRelativeHornArguments.argument (W::K) read_atomic (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)
      (Succ(normal_bound Q))(slot ReadN)[Var 0;Var 1;unary CVar(Var 2);Var 3]xs i eq_refl(here K W));
    pose proof(args 0)as en;pose proof(args 1)as et;pose proof(args 3)as ey;
    pose proof(ArithmeticRelativeHornArguments.recursive_premise (W::K) read_atomic (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)
      (Succ(normal_bound Q))(query ReadN xs)0(slot ReadA)[Var 0;Var 1;Var 2;Var 3]ltac:(cbn;lia)eq_refl(here K W))as ra end.
   unfold xs in en,et,ey;cbn[nth]in en,et,ey.
   eapply(atom _ _ (Var 2)m);eapply ArithmeticFactTransport.transport;[|exact ra];eqs.
 - match goal with |-derives (?W::?K) _=>
    pose(m:=ArithmeticSourceModelWitnesses.under_block 7 G(normal_bound Q)W);
    pose proof(ArithmeticRelativeHornArguments.argument (W::K) read_lambda (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)
      (Succ(normal_bound Q))(slot ReadN)(ArithmeticReadbackNodeCases.arguments ArithmeticBinaryConstructors.LamNode)[n;t;d;y]1 eq_refl(here K W))as eq end.
   eapply(binder _ _ m);eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact eq.
 - match goal with |-derives (?W::?K) _=>
    pose(xs:=[n;t;d;y]);pose(m:=ArithmeticSourceModelWitnesses.under_block 6 G(normal_bound Q)W);
    pose(args:=fun i=>ArithmeticRelativeHornArguments.argument (W::K) read_expand (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)
      (Succ(normal_bound Q))(slot ReadN)[Var 0;Var 1;binary CConversion(Var 2)(Var 3);Var 4]xs i eq_refl(here K W));
    pose proof(args 0)as en;pose proof(args 1)as et;pose proof(args 2)as ed;pose proof(args 3)as ey;
    pose(rec:=ArithmeticRelativeHornArguments.recursive_premise (W::K) read_expand (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)
      (Succ(normal_bound Q))(query ReadN xs));
    pose proof(rec 0(slot WeakTarget)[Var 0;Var 1;Var 2;Var 5]ltac:(cbn;lia)eq_refl(here K W))as wk;
    pose proof(rec 1(slot ReadN)[Var 0;Var 5;Var 3;Var 4]ltac:(cbn;lia)eq_refl(here K W))as tail end.
   unfold xs in en,et,ed,ey;cbn[nth]in en,et,ed,ey.
   eapply(step0 _ _ (Var 2)(Var 5)(Var 3)m).
   + eapply right_equality;[exact ed|apply ArithmeticBinaryConstructors.second_bound].
   + eapply ArithmeticFactTransport.transport;[|exact wk];eqs.
   + eapply ArithmeticFactTransport.transport;[|exact tail];eqs.
Qed.

Definition test Q H d n t y:=Imp(read Q n t d y)(result Q H n t d y).
Definition line Q H d:=ArithmeticBoundedQuantifierBlocks.alls 3(normal_bound Q)
 (test(up_parameters 3 Q)(up 3 H)(up 3 d)(Var 0)(Var 1)(Var 2)).
Definition predicate Q H:=line(rename_parameters S Q)(shift_term H)(Var 0).
Lemma test_sub Q H d n t y f:subst_formula f(test Q H d n t y)=
 test(subst_parameters f Q)(st f H)(st f d)(st f n)(st f t)(st f y).
Proof. unfold test;cbn[subst_formula];rewrite ArithmeticTypedSourcePackets.read_subst,result_sub;reflexivity. Qed.
Lemma test_ren Q H d n t y f:rename_formula f(test Q H d n t y)=
 test(rename_parameters f Q)(rn f H)(rn f d)(rn f n)(rn f t)(rn f y).
Proof. unfold test;cbn[rename_formula];rewrite ArithmeticTypedSourcePackets.read_rename,result_ren;reflexivity. Qed.
Lemma line_sub Q H d f:subst_formula f(line Q H d)=line(subst_parameters f Q)(st f H)(st f d).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma line_ren Q H d f:rename_formula f(line Q H d)=line(rename_parameters f Q)(rn f H)(rn f d).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pred_inst Q H d:inst d(predicate Q H)=line Q H d.
Proof. unfold predicate,inst;rewrite line_sub,parameters_inst,instantiate_shift_term;reflexivity. Qed.
Lemma pred_ren Q H f:rename_formula(lift_rename f)(predicate Q H)=predicate(rename_parameters f Q)(rn f H).
Proof. unfold predicate;rewrite line_ren,parameters_shift,rename_shift;reflexivity. Qed.
Lemma prior_ren Q H d f:rename_formula f(before(predicate Q H)d)=before(predicate(rename_parameters f Q)(rn f H))(rn f d).
Proof. rewrite before_rename,pred_ren;reflexivity. Qed.
Lemma line_bounded Q H d:bounded(line Q H d).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply result_bounded]. Qed.
Lemma use G Q H d n t y (all0:derives G(line Q H d))(rd:derives G(read Q n t d y)):derives G(result Q H n t d y).
Proof.
 pose(s:=fun i=>nth i[n;t;y]Zero).
 assert(fit:forall i,i<3->derives G(Le(s i)(normal_bound Q)))by(intros [|[|[|i]]] lt0;first[exact(field _ Q ReadN _ _ _ _ 0 rd)|exact(field _ Q ReadN _ _ _ _ 1 rd)|exact(field _ Q ReadN _ _ _ _ 3 rd)|lia]).
 pose proof(ArithmeticUniversalBlocks.assigned 3 G(normal_bound Q)_ s fit all0)as line0;rewrite test_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in line0.
 exact(imp_elim _ _ _ line0 rd).
Qed.

Lemma step G Q H n t d y (mq:derives G(conditions Q))(mh:derives G(table Q H))(prev:derives G(before(predicate Q H)d))
 (rd:derives G(read Q n t d y)):derives G(result Q H n t d y).
Proof.
 eapply(read_cases G Q n t d y(result Q H n t d y)mq rd).
 - intros J f a m atom;rewrite result_ren.
   eapply(stop J(rename_parameters f Q)(rn f H)(rn f n)(rn f t)(rn f d)(rn f y)a ltac:(lift m mh table_ren)
     ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename));[exact(field _ _ ReadA _ _ _ _ 2 atom)|apply or_left;exact atom].
 - intros J f m binder;rewrite result_ren.
   eapply(stop J(rename_parameters f Q)(rn f H)(rn f n)(rn f t)(rn f d)(rn f y)Zero ltac:(lift m mh table_ren)
     ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename));[apply zero|apply or_right;exact binder].
 - intros J f w s h m sm wk tail;rewrite result_ren.
   pose(q:=rename_parameters f Q);pose(prior:=ltac:(lift m prev prior_ren):derives J(before(predicate q(rn f H))(rn f d))).
   pose proof(ArithmeticPrefixRules.use_row J _ _ _ prior sm)as ih;rewrite pred_inst in ih.
   exact(prepend J q(rn f H)(rn f n)(rn f t)(rn f d)(rn f y)w s h ltac:(lift m mh table_ren)wk sm
    (m _ (field _ Q ReadN _ _ _ _ 2 rd))(use J q(rn f H)h(rn f n)s(rn f y)ih tail)).
Qed.
Theorem at_read G Q H n t d y (mq:derives G(conditions Q))(mh:derives G(table Q H))
 (rd:derives G(read Q n t d y)):derives G(result Q H n t d y).
Proof.
 assert(all0:derives G(All(predicate Q H))).
 { apply ArithmeticStrongInduction.course_of_values;[apply line_bounded|].
   apply all_intro,imp_intro;match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
    pose(J:=A::K);pose(old:=here K A)end.
   assert(prev:derives J(before(predicate(rename_parameters S Q)(shift_term H))(Var 0))).
   { change(derives J(before(predicate(rename_parameters S Q)(rn S H))(Var 0)));rewrite <-pred_ren;exact old. }
   unfold predicate at 1;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
   pose(q:=rename_parameters S Q);match goal with |-derives (?A::?K) _=>pose(more:=fun X (x:derives J X)=>under _ A _ (push 3(normal_bound q)J X x));pose(J1:=A::K);pose(entry:=here K A)end.
   eapply(step J1(up_parameters 3 q)(up 3(shift_term H))(Var 0)(Var 1)(up 3(Var 0))(Var 2));[| | |exact entry].
   - pose proof(m _ mq)as h;rewrite conditions_rename in h;pose proof(more _ h)as z;unfold raise in z;rewrite conditions_rename in z;exact z.
   - pose proof(m _ mh)as h;rewrite table_ren in h;pose proof(more _ h)as z;unfold raise in z;rewrite table_ren in z;exact z.
   - pose proof(more _ prev)as z;unfold raise in z;rewrite prior_ren in z;exact z. }
 pose proof(all_elim _ _ d all0)as line0;rewrite pred_inst in line0;exact(use _ _ _ _ _ _ _ line0 rd).
Qed.

(** Keep both the post-step suffix and the positive path from the original
    operator. The path table is constructed from the given normal table. *)
Record walk G Q H n t d s h y j u k a:=Walk {
 whole:derives G(head(carrier Q)H n t(Succ j)u);
 total_cost:derives G(Le(Add(Succ j)k)d);
 suffix:derives G(point Q H n s h y j u k a)
}.
Definition consume G Q H n t d s h y X:=forall J f j u k a,mv G J f->
 walk J(rename_parameters f Q)(rn f H)(rn f n)(rn f t)(rn f d)(rn f s)(rn f h)(rn f y)j u k a->
 derives J(rename_formula f X).
Lemma from_step G Q H n t d w s h y X (mq:derives G(conditions Q))(mh:derives G(table Q H))
 (edge:derives G(fact Q WeakTarget n t w s))(sm:derives G(Le(Succ h)d))(rd:derives G(read Q n s h y))
 (go:consume G Q H n t d s h y X):derives G X.
Proof.
 eapply(open_result G Q H n s h y X(at_read G Q H n s h y mq mh rd));intros J f j u k a m va data.
 pose(q:=rename_parameters f Q);pose(wk:=ltac:(lift m edge ArithmeticNormalizedFacts.fact_rename):
  derives J(fact q WeakTarget(rn f n)(rn f t)(rn f w)(rn f s))).
 pose(tail:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose(cost:=and_left _ _ _ (and_right _ _ _ data)).
 pose(count:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right J j k)
   (transitive _ _ _ _ cost(m _ (field _ Q ReadN n s h y 2 rd)))).
 eapply(go J f j u k a m);constructor;[| |exact data].
 - eapply(ArithmeticHeadPathProgram.step J(carrier q)(normal_table q)(Succ(normal_bound q))(rn f H)(rn f n)(rn f t)j u(rn f w)(rn f s));
   [lift m mh table_ren|exact(and_left _ _ _ data)|exact wk| | |].
   + eapply transitive;[exact(field _ q WeakTarget _ _ _ _ 2 wk)|exact(ArithmeticCallBounds.call_field J Context [normal_bound q;normal_bound q;Succ(normal_bound q);normal_bound q]0)].
   + eapply transitive;[exact(field _ q WeakTarget _ _ _ _ 3 wk)|exact(ArithmeticCallBounds.call_field J Context [normal_bound q;normal_bound q;Succ(normal_bound q);normal_bound q]0)].
   + apply query_extra_room;first[exact(field _ q WeakTarget _ _ _ _ 0 wk)|exact(field _ q WeakTarget _ _ _ _ 1 wk)|
     apply ArithmeticSuccessorDeductions.successor_monotone;exact count|exact(field _ q ReadN _ _ _ _ 1 tail)].
 - eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact cost|exact(m _ sm)].
Qed.
Definition with_path G Q n t d s h y X:=forall J f H,mv G J f->derives J(table(rename_parameters f Q)H)->
 consume J(rename_parameters f Q)H(rn f n)(rn f t)(rn f d)(rn f s)(rn f h)(rn f y)(rename_formula f X).
Lemma after_step G Q n t d w s h y X (mq:derives G(conditions Q))(edge:derives G(fact Q WeakTarget n t w s))
 (sm:derives G(Le(Succ h)d))(rd:derives G(read Q n s h y))(go:with_path G Q n t d s h y X):derives G X.
Proof.
 eapply ex_elim;[exact(ArithmeticHeadPathProgram.exists_model G(carrier Q)(normal_table Q)(Succ(normal_bound Q)))|].
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(tab:=and_right _ _ _ (here K A));pose(J:=A::K)end.
 assert(mh:derives J(table(rename_parameters S Q)(Var 0))).
 { unfold table;rewrite <-carrier_ren;exact tab. }
 exact(from_step J(rename_parameters S Q)(Var 0)(rn S n)(rn S t)(rn S d)(rn S w)(rn S s)(rn S h)(rn S y)(rename_formula S X)
   ltac:(lift m mq conditions_rename)mh ltac:(lift m edge ArithmeticNormalizedFacts.fact_rename)(m _ sm)
   ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename)(go J S(Var 0)m mh)).
Qed.
Local Abbreviation app:=(binary TApp).
Definition counted G Q n F A d y limit X:=forall J f w h target,mv G J f->
 derives J(Eq(rn f d)(binary CConversion w h))->
 derives J(fact(rename_parameters f Q)WeakTarget(rn f n)(app(rn f F)(rn f A))w target)->
 derives J(read(rename_parameters f Q)(rn f n)target h(rn f y))->
 derives J(And(Le(Succ w)(rn f limit))(Le(Succ h)(rn f limit)))->
 with_path J(rename_parameters f Q)(rn f n)(app(rn f F)(rn f A))(rn f d)target h(rn f y)(rename_formula f X).
Theorem at_charged G Q n F A d y limit X (mq:derives G(conditions Q))(go:counted G Q n F A d y limit X):
 ArithmeticDevelopedEnclosingAtomic.paid_conversion G Q n F A d y limit X.
Proof.
 intros J f w h target m layout wk rd costs.
 assert(sm:derives J(Le(Succ h)(rn f d))).
 { eapply right_equality;[apply symmetry;exact layout|apply ArithmeticBinaryConstructors.second_bound]. }
 exact(after_step J(rename_parameters f Q)(rn f n)(app(rn f F)(rn f A))(rn f d)w target h(rn f y)(rename_formula f X)
   ltac:(lift m mq conditions_rename)wk sm rd(go J f w h target m layout wk rd costs)).
Qed.

Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation packet:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation pi:=(binary TPi).
Lemma atomic_output G Q n u a y (mq:derives G(conditions Q))(ra:derives G(fact Q ReadA n u a y)):derives G(Not(shape true y)).
Proof.
 apply imp_intro;eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 y);[|apply here];unfold raise.
 match goal with |-derives (?W::?K) _=>pose(f:=fun i:nat=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2(shape true y::G)y W);
   pose(eq:=here K W);pose(J:=W::K)end.
 pose proof(m _ (under _ _ _ ra))as a1;rewrite ArithmeticNormalizedFacts.fact_rename in a1.
 pose(q:=rename_parameters f Q);pose proof(m _ (under _ _ _ mq))as cfg;rewrite conditions_rename in cfg.
 eapply(ArithmeticNormalizedInversion.selected_view J ReadA 3 TLam _ (ArithmeticDevelopedEnclosingAtomic.output_plan TLam)
 (normal_bound q)(syntax_table q)(Succ(syntax_bound q))(normal_table q)(Succ(normal_bound q))
 [rn f n;rn f u;rn f a;lam(Var 1)(Var 0)] _ eq_refl (normal_model J q cfg)).
 eapply ArithmeticFactTransport.transport;[|exact a1];eqs.
Qed.
Lemma atomic_source G P Q n D y V c g U B u a (mp:derives G(models P))(mq:derives G(conditions Q))
 (bank:derives G(packet P n D y V c g))(prod:derives G(Eq V(pi U B)))(ra:derives G(fact Q ReadA n u a y)):
 derives G(inert(normal_bound Q)u).
Proof.
 eapply(ArithmeticDevelopedEnclosingAtomic.at_read G y(normal_bound Q)Q y n a u mq);[|exact ra|exact(field _ Q ReadA _ _ _ _ 1 ra)].
 eapply(ArithmeticDevelopedSweptClassifier.together G P Q(inert y y)mp mq);intros J f M m cfg incl _.
 rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 pose(p:=ArithmeticDevelopedSignedEnclosingReturn.input_up J(rename_parameters f P)M _ _ _ _ _ _ incl ltac:(lift m bank ArithmeticSourceBinderOffsets.input_ren)).
 pose proof(m _ prod)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 eapply(ArithmeticDevelopedTypedInert.at_product J M(rn f n)(rn f D)(rn f y)(rn f y)(rn f U)(rn f B)cfg).
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ p))];eqs.
 - exact(and_right _ _ _ (and_left _ _ _ p)).
 - exact(atomic_output J(rename_parameters f Q)(rn f n)(rn f u)(rn f a)(rn f y)ltac:(lift m mq conditions_rename)ltac:(lift m ra ArithmeticNormalizedFacts.fact_rename)).
 - apply reflexive.
Qed.
Theorem at_endpoint G P Q H n D t d s h y j u k a V c g U B (mp:derives G(models P))(mq:derives G(conditions Q))
 (bank:derives G(packet P n D y V c g))(prod:derives G(Eq V(pi U B)))(path:walk G Q H n t d s h y j u k a):
 derives G(Or(inert(normal_bound Q)u)(shape true u)).
Proof.
 destruct path as [_ _ p];eapply or_elim;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p)))| |].
 - apply or_left;exact(atomic_source _ P Q n D y V c g U B u a(under _ _ _ mp)(under _ _ _ mq)(under _ _ _ bank)(under _ _ _ prod)(here _ _)).
 - apply or_right,here.
Qed.
(** At a lambda terminal, use the exact residual certificate from the
    counted path for both binder reads and the signed endpoint declaration. *)
Definition declaration G P Q n D y V c g u k X:=forall J f A b,mv G J f->derives J(Eq(rn f u)(lam A b))->
 forall K z da db ann body,mv J K z->
 derives K(Eq(rn z(rn f y))(lam ann body))->derives K(Eq(rn z(rn f k))(ArithmeticCapturedBinderRead.script true da db))->
 derives K(read(rename_parameters z(rename_parameters f Q))(rn z(rn f n))(rn z A)da ann)->
 derives K(read(rename_parameters z(rename_parameters f Q))(Succ(rn z(rn f n)))(rn z b)db body)->
 ArithmeticDevelopedSignedEnclosingReturn.enlarged K(rename_parameters z(rename_parameters f P))(rn z(rn f n))(rn z(rn f D))
   (rn z(rn f V))(rn z(rn f c))(rn z(rn f g))ann body(rename_formula z(rename_formula f X)).
Theorem at_binder G P Q H n D t d s h y j u k a V c g X (mp:derives G(models P))(mq:derives G(conditions Q))
 (bank:derives G(packet P n D y V c g))(path:walk G Q H n t d s h y j u k a)(head0:derives G(shape true u))
 (go:declaration G P Q n D y V c g u k X):derives G X.
Proof.
 destruct path as [_ _ p];pose(rd:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ p))).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 u);[|exact head0];unfold raise.
 match goal with |-derives (?A::?K) _=>pose(f:=fun i:nat=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G u A);pose(J:=A::K);pose(eq0:=here K A)end.
 pose(ready:=ltac:(lift m mq conditions_rename):derives J(conditions(rename_parameters f Q))).
 pose proof(m _ rd)as r1;rewrite ArithmeticTypedSourcePackets.read_rename in r1.
 assert(r2:derives J(read(rename_parameters f Q)(rn f n)(lam(Var 1)(Var 0))(rn f k)(rn f y))).
 { eapply ArithmeticFactTransport.transport;[|exact r1];eqs. }
 eapply(ArithmeticCapturedBinderRead.observe J(rename_parameters f Q)true(rn f n)(Var 1)(Var 0)(rn f k)(rn f y)(rename_formula f X)ready r2).
 intros K z da db ann body more sh layout left right.
 eapply(ArithmeticDevelopedSignedEnclosingReturn.signed_endpoint K(rename_parameters z(rename_parameters f P))(rename_parameters z(rename_parameters f Q))
 (rn z(rn f n))(rn z(rn f D))(rn z(rn f y))(rn z(rn f V))(rn z(rn f c))(rn z(rn f g))ann body _).
 - pose proof(m _ mp)as base;rewrite ArithmeticTypedSourceTransfer.models_rename in base;lift more base ArithmeticTypedSourceTransfer.models_rename.
 - lift more ready conditions_rename.
 - pose proof(m _ bank)as b0;rewrite ArithmeticSourceBinderOffsets.input_ren in b0;lift more b0 ArithmeticSourceBinderOffsets.input_ren.
 - exact sh.
 - exact(go J f (Var 1)(Var 0)m eq0 K z da db ann body more sh layout left right).
Qed.
Theorem at_terminal G P Q H n D t d s h y j u k a V c g U B X (mp:derives G(models P))(mq:derives G(conditions Q))
 (bank:derives G(packet P n D y V c g))(prod:derives G(Eq V(pi U B)))(path:walk G Q H n t d s h y j u k a)
 (neutral:derives G(Imp(inert(normal_bound Q)u)X))(binder:declaration G P Q n D y V c g u k X):derives G X.
Proof.
 eapply or_elim;[exact(at_endpoint G P Q H n D t d s h y j u k a V c g U B mp mq bank prod path)| |].
 - eapply imp_elim;[apply under;exact neutral|apply here].
 - pose(head0:=shape true u).
   assert(path1:walk(head0::G)Q H n t d s h y j u k a)by(destruct path as [all0 cost tail];constructor;apply under;assumption).
   eapply(at_binder (head0::G) P Q H n D t d s h y j u k a V c g X(under _ _ _ mp)(under _ _ _ mq)(under _ _ _ bank)path1(here G head0)).
   intros J f A b m same;exact(binder J f A b(fun T r=>m T(under _ _ _ r))same).
Qed.

(** The actual kept constructor now passes a positive counted path to the
    caller. The stored beta constructor keeps its original signed interface. *)
Import ArithmeticDevelopedSignedEnclosingReturn.ArithmeticDevelopedSignedEnclosingReturn.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Definition counted_response G n phys (w:enclosure G n phys) P Q D y T c j limit Z:=
 forall J f bit v,mv G J f->
 placement J(rr f(parent_table _ _ _ w))bit v(rn f n)(rn f(child _ _ _ w))(rn f(child_mark _ _ _ w))
 (rn f(sibling _ _ _ w))(rn f(sibling_mark _ _ _ w))(rn f phys)(rn f(inner_mark _ _ _ w))(rn f(whole _ _ _ w))(rn f(whole_mark _ _ _ w))->
 match bit with
 |None=>lambda_return J(rename_parameters f P)(rename_parameters f Q)(rn f n)(rn f D)(rn f y)(rn f T)(rn f c)(rn f j)
    (v 7)(v 11)(rn f limit)(rename_formula f Z)
 |Some ArithmeticWorkerBodyParallelProgram.ApplicationHead=>
    derives J(Not(inert(rn f(bound _ _ _ w))(app(v 7)(v 11))))->
    forall K g script,mv J K g->derives K(Le script(rn g(rn f limit)))->
      counted K(rename_parameters g(rename_parameters f Q))(rn g(rn f n))
      (rn g(v 7))(rn g(v 11))script(rn g(rn f y))(rn g(rn f limit))(rename_formula g(rename_formula f Z))
 |Some _=>unit
 end.

Theorem at_parent G n phys (w:enclosure G n phys) P Q D y T c j limit U B X (mp:derives G(models P))(mq:derives G(conditions Q))
 (bank:derives G(packet P n D y T c j))(prod:derives G(Eq T(pi U B)))(go:counted_response G n phys w P Q D y T c j limit X):
 response G n phys w P Q D y T c j limit X.
Proof.
 apply(ArithmeticDevelopedEnclosingAtomic.at_parent G n phys w P Q D y T c j limit U B X mp mq bank prod).
 intros J f bit v m site;pose(cont:=go J f bit v m site).
 destruct bit as [tag|];[destruct tag|];try exact cont.
 intros non K g script more fee.
 eapply at_charged;[|exact(cont non K g script more fee)].
 pose proof(m _ mq)as cfg;rewrite conditions_rename in cfg;lift more cfg conditions_rename.
Qed.
End ArithmeticDevelopedEnclosingSuffix.
Print Assumptions ArithmeticDevelopedEnclosingSuffix.at_read.
Print Assumptions ArithmeticDevelopedEnclosingSuffix.from_step.
Print Assumptions ArithmeticDevelopedEnclosingSuffix.at_charged.
Print Assumptions ArithmeticDevelopedEnclosingSuffix.at_endpoint.
Print Assumptions ArithmeticDevelopedEnclosingSuffix.at_binder.
Print Assumptions ArithmeticDevelopedEnclosingSuffix.at_terminal.
Print Assumptions ArithmeticDevelopedEnclosingSuffix.at_parent.
