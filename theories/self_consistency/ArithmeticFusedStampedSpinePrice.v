(** Grade of an original operator whose substitution fires in a different
    read checker. Induction is on the stamp in the original typing table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTypedSourcePackets ArithmeticTermTowerBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductClock ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent ArithmeticCallSyntax
 ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticAuxiliaryTypingConstructors ArithmeticRankStampNodes
 ArithmeticNeutralSpineGrade ArithmeticTypedProductGrades ArithmeticTypedSourceTransfer ArithmeticFusedStampedLeftSpine ArithmeticCapturedWeakApplication ArithmeticCapturedApplicationSubstitution
 ArithmeticCapturedSelectedHead ArithmeticVariableIndexObservation ArithmeticFusedPathDeclarationVariableRank ArithmeticFactTransport ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticJointBetaInputs ArithmeticCapturedBetaEndpoint ArithmeticNormalizedApplicationOrigin ArithmeticNormalWeakExclusion
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticFormulaActions ArithmeticContextInsertionSyntax ArithmeticFusedPathDeclarationHead
 ArithmeticFusedPathDeclarationSourceGrade ArithmeticCapturedInnerReadCases ArithmeticFusedPathDeclarationSelectedSort ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicSiteGraph ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters.
Module ArithmeticFusedStampedSpinePrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation coef:=ArithmeticNeutralSpineGrade.priced. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation weak K n t h y:=(ArithmeticNormalizedFacts.fact(normal_table K)(Succ(normal_bound K))ArithmeticNormalizedProgram.WeakTarget[n;t;h;y]).
Local Abbreviation raw Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Abbreviation lk Q C k T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;T]).
Local Abbreviation non t:=(Not(ArithmeticTypedEnvironmentSyntax.lambda t)).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Local Ltac eqs:=repeat first[split|exact tt|assumption|apply eq_reflexivity].

Definition event K n x w y:=Or(Eq x(lam w y))(weak K n x w y).
Definition request Q K N n C k u j t T x w y:=And(Le j(low Q))(And(obs Q N j(Succ n)C t T)(And(non t)(And(raw K k u t x)(event K n x w y)))).
Definition test Q K N M n C k u rank j t T x w y:=Imp(request Q K N n C k u j t T x w y)(coef M rank(Succ n)C T).
Definition width Q K:=Add(normal_bound Q)(Add(syntax_bound K)(normal_bound K)).
Definition row Q K N M n C k u rank j:=alls 5(width Q K)(test(up_parameters 5 Q)(up_parameters 5 K)(up_parameters 5 N)(up_parameters 5 M)
 (up 5 n)(up 5 C)(up 5 k)(up 5 u)(up 5 rank)(up 5 j)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property Q K N M n C k u rank:=row(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(rename_parameters S M)
 (shift_term n)(shift_term C)(shift_term k)(shift_term u)(shift_term rank)(Var 0).
Lemma request_ren Q K N n C k u j t T x w y f:rename_formula f(request Q K N n C k u j t T x w y)=
 request(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rn f n)(rn f C)(rn f k)(rn f u)(rn f j)(rn f t)(rn f T)(rn f x)(rn f w)(rn f y).
Proof. unfold request,event,Not;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticTypedEnvironmentSyntax.lambda_rename,
 fact_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma test_ren Q K N M n C k u rank j t T x w y f:rename_formula f(test Q K N M n C k u rank j t T x w y)=
 test(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)(rn f n)(rn f C)(rn f k)(rn f u)(rn f rank)(rn f j)(rn f t)(rn f T)(rn f x)(rn f w)(rn f y).
Proof. unfold test;cbn[rename_formula];rewrite request_ren,ArithmeticNeutralSpineGrade.priced_ren;reflexivity. Qed.
Lemma test_sub Q K N M n C k u rank j t T x w y f:subst_formula f(test Q K N M n C k u rank j t T x w y)=
 test(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(subst_parameters f M)(st f n)(st f C)(st f k)(st f u)(st f rank)(st f j)(st f t)(st f T)(st f x)(st f w)(st f y).
Proof. unfold test,request,obs,event,Not,ArithmeticGuardedPlateauDescent.key,ArithmeticNormalizedProgram.query,ArithmeticNormalizedFacts.fact;cbn[subst_formula];
 rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypingRowDescent.result_sub,ArithmeticCallSyntax.invoke_subst,
 ArithmeticTypedEnvironmentSyntax.lambda_subst,!fact_subst,ArithmeticContextInsertionSyntax.binary_subst,ArithmeticNeutralSpineGrade.priced_sub;reflexivity. Qed.
Lemma row_ren Q K N M n C k u rank j f:rename_formula f(row Q K N M n C k u rank j)=
 row(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)(rn f n)(rn f C)(rn f k)(rn f u)(rn f rank)(rn f j).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub Q K N M n C k u rank j f:subst_formula f(row Q K N M n C k u rank j)=
 row(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(subst_parameters f M)(st f n)(st f C)(st f k)(st f u)(st f rank)(st f j).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma inst_row Q K N M n C k u rank j:inst j(property Q K N M n C k u rank)=row Q K N M n C k u rank j.
Proof. unfold inst,property;rewrite row_sub,!parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma bound_row Q K N M n C k u rank j:bounded(row Q K N M n C k u rank j).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold test,request,event,Not,coef,obs;
 repeat first[apply ArithmeticTypedEnvironmentSyntax.classified_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|
 apply ArithmeticTypingRowDescent.result_bounded|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticNormalizedFacts.fact_bounded|apply fact_bounded|
 apply bounded_eq|apply bounded_le|apply bounded_and|apply bounded_or|apply bounded_imp|constructor]. Qed.

Definition use G Q K N M n C k u rank j t T x w y(rows:derives G(row Q K N M n C k u rank j))(req:derives G(request Q K N n C k u j t T x w y)):
 derives G(coef M rank(Succ n)C T).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ req)). pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 pose(raw0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ req)))).
 pose(bq:=ArithmeticAdditionCancellation.extend_right G(normal_bound Q)(Add(syntax_bound K)(normal_bound K))).
 pose(bk:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(syntax_bound K)(normal_bound K))(ArithmeticDigitBounds.extend_left G(normal_bound Q)(Add(syntax_bound K)(normal_bound K)))).
 pose(bn:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(syntax_bound K)(normal_bound K))(ArithmeticDigitBounds.extend_left G(normal_bound Q)(Add(syntax_bound K)(normal_bound K)))).
 pose(bx:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;t;x]3 raw0))bk).
 assert(endpoints:derives G(And(Le w(width Q K))(Le y(width Q K)))).
 { eapply or_elim;[field req| |].
   - apply and_intro;eapply transitive;[eapply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound| |eapply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|];
     eapply left_equality;[apply here|apply under;exact bx|apply here|apply under;exact bx].
   - apply and_intro;eapply transitive;[exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.WeakTarget[n;x;w;y]2(here _ _))|apply under;exact bn|
      exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.WeakTarget[n;x;w;y]3(here _ _))|apply under;exact bn]. }
 pose(sl:=fun h=>nth h[y;w;x;T;t]Zero).
 assert(fits:forall h,h<5->derives G(Le(sl h)(width Q K))).
 { intros [|[|[|[|[|h]]]]] hi;cbn[sl nth];try lia;first[field endpoints|exact bx|
   exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 typed)bq)|exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)bq)]. }
 pose proof(ArithmeticUniversalBlocks.assigned 5 G _ _ sl fits rows)as z.
 rewrite test_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in z;eapply imp_elim;[exact z|exact req].
Qed.
Lemma intro G Q K N M n C k u rank j
 (go:forall J f t T x w y,mv G J f->derives J(request(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rn f n)(rn f C)(rn f k)(rn f u)(rn f j)t T x w y)->
 derives J(coef(rename_parameters f M)(rn f rank)(Succ(rn f n))(rn f C)T)):derives G(row Q K N M n C k u rank j).
Proof. unfold row;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply(go _ (fun i=>5+i)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0));[intros V h;apply under,ArithmeticBoundedQuantifierBlocks.push;exact h|apply here]. Qed.

Definition basis G Q K (N:parameters) M n C k (u:term) rank:= forall J f name T,mv G J f->
 derives J(ty(rename_parameters f Q)(Succ(rn f n))(rn f C)(var name)T)->
 derives J(ArithmeticTypedSourcePackets.nat_value(rename_parameters f K)name(rn f k))->
 derives J(coef(rename_parameters f M)(rn f rank)(Succ(rn f n))(rn f C)T).
Lemma basis_up G Q K N M n C k u rank J f(m:mv G J f)(b:basis G Q K N M n C k u rank):
 basis J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)(rn f n)(rn f C)(rn f k)(rn f u)(rn f rank).
Proof.
 intros H g nm T more typed num;rewrite ArithmeticCapturedBetaEndpoint.model_comp;repeat rewrite rename_term_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in typed;repeat rewrite rename_term_comp in typed.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in num;repeat rewrite rename_term_comp in num.
 exact(b H _ nm T(join _ _ _ _ _ m more)typed num).
Qed.

Lemma original_parts G Q N j n C f a T U V c cv d dv tr h ha
 (m:derives G(mix Q N j n C f a T U V c cv d dv tr h ha)):
 derives G(ArithmeticNormalizedApplicationOrigin.parts Q n C f a T U V c cv d dv tr h ha).
Proof.
 pose(fn:=and_left _ _ _ m). pose(au:=and_left _ _ _ (and_right _ _ _ m)).
 pose(du:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ m))). pose(dv0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ m)))).
 pose(res:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ m))))).
 pose(tail:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ m))))).
 unfold ArithmeticNormalizedApplicationOrigin.parts.
 repeat first[exact(and_left _ _ _ (and_left _ _ _ fn))|exact(and_left _ _ _ (and_left _ _ _ au))|exact(and_left _ _ _ du)|exact(and_left _ _ _ dv0)|
 exact(and_left _ _ _ (and_left _ _ _ res))|exact(and_right _ _ _ (and_left _ _ _ res))|field tail|apply and_intro].
Qed.

Lemma immediate G Q K N M n C k u rank t T x w y (mk:derives G(conditions K))(iq:derives G(inc Q K))
 (base:basis G Q K N M n C k u rank)(typed:derives G(ty Q(Succ n)C t T))(neg:derives G(non t))(raw0:derives G(raw K k u t x))(eq:derives G(Eq x(lam w y))):
 derives G(coef M rank(Succ n)C T).
Proof.
 pose(tyk:=ArithmeticTypedSourceTransfer.auxiliary G Q K ArithmeticNormalizedProgram.Typing _ iq typed).
 assert(actual:derives G(raw K k u t(lam w y)))by(eapply ArithmeticFactTransport.transport;[|exact raw0];eqs).
 eapply(ArithmeticCapturedSelectedHead.selected G K(Succ n)C t T k u w y _ mk tyk neg actual).
 intros J e name m shape num _;rewrite ArithmeticNeutralSpineGrade.priced_ren.
 apply(base J e name(rn e T)m);[eapply ArithmeticFactTransport.transport;[|lift m typed ArithmeticTypedEnvironmentSyntax.typing_rename];eqs|exact num].
Qed.

Lemma inside_operator G Q K N M n C k u rank j f T fr ar h y
 (mk:derives G(conditions K))(prev:derives G(row Q K N M n C k u rank j))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C f T))(neg:derives G(non f))(sub:derives G(raw K k u f fr))(step:derives G(weak K n(app fr ar)h y)):
 derives G(coef M rank(Succ n)C T).
Proof.
 eapply(ArithmeticCapturedWeakApplication.project G K n fr ar h y _ mk step).
 - intros J e A b w z m callee stamp body;rewrite ArithmeticNeutralSpineGrade.priced_ren.
   eapply(use J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(rename_parameters e M)(rn e n)(rn e C)(rn e k)(rn e u)(rn e rank)(rn e j)
    (rn e f)(rn e T)(rn e fr)A b ltac:(lift m prev row_ren)).
   apply and_intro;[exact(m _ fit)|apply and_intro;[lift m old ArithmeticFusedPathDeclarationApplicationSource.observed_ren|apply and_intro]].
   + pose proof(m _ neg)as z0;unfold Not in z0;cbn[rename_formula]in z0;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in z0;exact z0.
   + apply and_intro;[lift m sub fact_rename|apply or_left;exact callee].
 - intros J e w z m tag out effect;rewrite ArithmeticNeutralSpineGrade.priced_ren.
   eapply(use J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(rename_parameters e M)(rn e n)(rn e C)(rn e k)(rn e u)(rn e rank)(rn e j)
    (rn e f)(rn e T)(rn e fr)w z ltac:(lift m prev row_ren)).
   apply and_intro;[exact(m _ fit)|apply and_intro;[lift m old ArithmeticFusedPathDeclarationApplicationSource.observed_ren|apply and_intro]].
   + pose proof(m _ neg)as z0;unfold Not in z0;cbn[rename_formula]in z0;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in z0;exact z0.
   + apply and_intro;[lift m sub fact_rename|apply or_right;exact effect].
Qed.

Lemma at_application G Q K N M n C k u rank j t T x w y f a U V ca av cb bv tr h ha
 (mk:derives G(conditions K))(mn:derives G(conditions N))(mm:derives G(conditions M))(im:derives G(inc Q M))
 (prev:derives G(row Q K N M n C k u rank j))(fit:derives G(Le j(low Q)))
 (shape:derives G(Eq t(app f a)))(normal:derives G(nf N(Succ n)t))(mix0:derives G(mix Q N j(Succ n)C f a T U V ca av cb bv tr h ha))
 (sub:derives G(raw K k u t x))(effect:derives G(weak K n x w y)):
 derives G(And(ArithmeticTypedProductGrades.bounds av bv rank)(coef M rank(Succ n)C T)).
Proof.
 assert(pa:derives G(nf N(Succ n)(app f a)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 pose(neg:=ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ mn pa).
 eapply(ArithmeticNeutralSpineGrade.application G Q M rank(Succ n)C f a T U V ca av cb bv tr h ha mm im(original_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mix0)).
 eapply(ArithmeticCapturedApplicationSubstitution.project G K k u t f a x _ mk shape sub).
 intros J e fr ar m eq rawf rawa;rewrite ArithmeticNeutralSpineGrade.priced_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ (and_left _ _ _ mix0))as child;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename in child.
 eapply(inside_operator J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(rename_parameters e M)(rn e n)(rn e C)(rn e k)(rn e u)(rn e rank)(rn e j)
 (rn e f)(pi(rn e U)(rn e V))fr ar(rn e w)(rn e y)ltac:(lift m mk conditions_rename)ltac:(lift m prev row_ren)(m _ fit)child).
 - pose proof(m _ neg)as z;unfold Not in z;cbn[rename_formula]in z;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in z;exact z.
 - exact rawf.
 - eapply ArithmeticFactTransport.transport;[|lift m effect ArithmeticNormalizedFacts.fact_rename];eqs.
Qed.

Lemma delayed G Q K N M n C k u rank j t T x w y (mq:derives G(conditions Q))(mk:derives G(conditions K))(mn:derives G(conditions N))(mm:derives G(conditions M))
 (im:derives G(inc Q M))(nu:derives G(nf M n u))(prev:derives G(row Q K N M n C k u rank j))
 (fit:derives G(Le(Succ j)(low Q)))(old:derives G(obs Q N(Succ j)(Succ n)C t T))(sub:derives G(raw K k u t x))(effect:derives G(weak K n x w y)):
 derives G(coef M rank(Succ n)C T).
Proof.
 pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 eapply(ArithmeticFusedStampedLeftSpine.original G Q K M n C k u t T x w y _ mq mk mm nu typed sub effect).
 intros J e f a m shape.
 pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o.
 pose(normal:=and_right _ _ _ (and_left _ _ _ o)).
 eapply(ArithmeticFusedPathDeclarationApplicationSource.descend_mixed J(rename_parameters e Q)(rename_parameters e N)(rn e j)(Succ(rn e n))(rn e C)(rn e t)(rn e T)f a _
 ltac:(lift m mq conditions_rename)(m _ fit)ltac:(lift m mn conditions_rename)normal ltac:(apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ o))|exact(and_right _ _ _ o)])shape).
 intros H g U V ca av cb bv tr hc ha more parts;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticNeutralSpineGrade.priced_ren.
 pose(both:=join _ _ _ _ _ m more). pose(fg:=fun i=>g(e i)).
 rewrite !ArithmeticCapturedBetaEndpoint.model_comp in parts;cbn[rename_term]in parts;repeat rewrite rename_term_comp in parts.
 pose proof(more _ shape)as at0;cbn[rename_formula]in at0;rewrite rename_term_comp,ArithmeticBinaryConstructors.binary_rename in at0.
 pose(paid:=at_application H(rename_parameters fg Q)(rename_parameters fg K)(rename_parameters fg N)(rename_parameters fg M)(rn fg n)(rn fg C)(rn fg k)(rn fg u)(rn fg rank)(rn fg j)
 (rn fg t)(rn fg T)(rn fg x)(rn fg w)(rn fg y)(rn g f)(rn g a)U V ca av cb bv tr hc ha
 ltac:(lift both mk conditions_rename)ltac:(lift both mn conditions_rename)ltac:(lift both mm conditions_rename)ltac:(lift both im ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift both prev row_ren)(ArithmeticCallBounds.forget_successor _ _ _ (both _ fit))at0 ltac:(lift both (and_right _ _ _ (and_left _ _ _ old)) ArithmeticHereditaryNormalSyntax.normal_rename)
 parts ltac:(lift both sub fact_rename)ltac:(lift both effect ArithmeticNormalizedFacts.fact_rename)).
 exact(and_right _ _ _ paid).
Qed.

Lemma all_rows G Q K N M n C k u rank (mq:derives G(conditions Q))(mk:derives G(conditions K))(mn:derives G(conditions N))(mm:derives G(conditions M))
 (iq:derives G(inc Q K))(im:derives G(inc Q M))(nu:derives G(nf M n u))(base:basis G Q K N M n C k u rank):
 derives G(All(property Q K N M n C k u rank)).
Proof.
 apply ArithmeticOrderDeductions.induct;[apply bound_row|rewrite inst_row|].
 - apply intro;intros J e t T x w y m req;apply false_elim.
   pose(old:=and_left _ _ _ (and_right _ _ _ req));eapply ArithmeticTypingRowDescent.no_row;
   [exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))|exact(and_right _ _ _ old)].
 - unfold property at 2;rewrite row_sub,!ArithmeticFusedPathDeclarationProductClock.hn,!next_shift.
   apply all_intro,imp_intro,intro;intros J f t T x w y more req.
   pose(fg:=fun i=>f(S i)). assert(m:mv G J fg).
   { intros Y z;unfold fg;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply more,under,renaming;exact z. }
   pose proof(more _ (here _ _))as prev.
   change (derives J(rename_formula f(row(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(rename_parameters S M)
    (shift_term n)(shift_term C)(shift_term k)(shift_term u)(shift_term rank)(Var 0)))) in prev.
   rewrite row_ren,!ArithmeticCapturedBetaEndpoint.model_comp in prev;repeat rewrite rename_term_comp in prev.
   change (derives J(request(rename_parameters f(rename_parameters S Q))(rename_parameters f(rename_parameters S K))(rename_parameters f(rename_parameters S N))
    (rn f(rn S n))(rn f(rn S C))(rn f(rn S k))(rn f(rn S u))(Succ(rn f(Var 0)))t T x w y)) in req.
   rewrite !ArithmeticCapturedBetaEndpoint.model_comp in req;repeat rewrite rename_term_comp in req.
   unfold shift_term in *;repeat rewrite rename_term_comp in prev;rewrite ArithmeticCapturedBetaEndpoint.model_comp;repeat rewrite rename_term_comp.
   pose(fit:=and_left _ _ _ req). pose(old:=and_left _ _ _ (and_right _ _ _ req)).
   pose(rest:=and_right _ _ _ (and_right _ _ _ req)). pose(neg:=and_left _ _ _ rest). pose(raw0:=and_left _ _ _ (and_right _ _ _ rest)).
   pose(event0:=and_right _ _ _ (and_right _ _ _ rest)).
   eapply or_elim;[exact event0| |].
   + eapply(immediate _ (rename_parameters fg Q)(rename_parameters fg K)(rename_parameters fg N)(rename_parameters fg M)(rn fg n)(rn fg C)(rn fg k)(rn fg u)(rn fg rank)t T x w y);
    [apply under;lift m mk conditions_rename|apply under;lift m iq ArithmeticTypedSourceTransfer.includes_rename|
     intros H g name V lift0;apply (basis_up _ _ _ _ _ _ _ _ _ _ _ _ m base H g name V);intros Y z;apply lift0,under;exact z|
     apply under;exact(and_left _ _ _ (and_left _ _ _ old))|apply under;exact neg|apply under;exact raw0|apply here].
   + eapply(delayed _ (rename_parameters fg Q)(rename_parameters fg K)(rename_parameters fg N)(rename_parameters fg M)(rn fg n)(rn fg C)(rn fg k)(rn fg u)(rn fg rank)(rn f(Var 0))t T x w y);
    [apply under;lift m mq conditions_rename|apply under;lift m mk conditions_rename|apply under;lift m mn conditions_rename|apply under;lift m mm conditions_rename|
     apply under;lift m im ArithmeticTypedSourceTransfer.includes_rename|apply under;lift m nu ArithmeticHereditaryNormalSyntax.normal_rename|
     apply under;exact prev|apply under;exact fit|apply under;exact old|apply under;exact raw0|apply here].
Qed.

Local Abbreviation env:=ArithmeticFusedPathDeclarationHead.basis.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation seen:=ArithmeticCapturedInnerReadCases.result.
Local Abbreviation prices:=ArithmeticTypedProductGrades.bounds.
Lemma retained_basis G Q K N F T R budget v r p q root s D C (base:env G Q F T R budget v r p q root s D C)
 (mk:derives G(conditions K))(iq:derives G(inc Q K)):
 basis G Q K N(dst F T R)(s 0)(s 1)(s 2)(s 3)(r 8).
Proof.
 intros J e name V m typed num.
 pose(b:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base).
 pose(ready:=ArithmeticFusedPathDeclarationHead.ready b).
 pose(start:=ArithmeticFusedPathDeclarationHead.start b).
 pose(live:=ArithmeticFusedPathDeclarationHead.physical b).
 pose(hit:=and_left _ _ _ (and_right _ _ _ live)).
 pose(bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ (and_left _ _ _ live)).
 pose(size:=and_left _ _ _ (and_right _ _ _ bounds)).
 pose(root_size:=transitive _ _ _ _ (ArithmeticFusedPathDeclarationSelectedSort.context_order _ _ _ _ _ _ _ _ hit)size).
 pose(lookup:=ArithmeticFusedPathDeclarationVariableRank.lookup J(rename_parameters e Q)(rename_parameters e K)(Succ(rn e(s 0)))(rn e(s 1))name V(rn e(s 2))
 (and_left _ _ _ ready)ltac:(lift m mk conditions_rename)ltac:(lift m iq ArithmeticTypedSourceTransfer.includes_rename)typed num).
 exact(ArithmeticFusedPathDeclarationSourceGrade.at_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready(and_left _ _ _ start)
 (ArithmeticFusedPathDeclarationHead.cut0 b)(ArithmeticFusedPathDeclarationHead.ctx b)root_size hit size lookup).
Qed.

Theorem at_read G Q K N F T R budget v r p q root s D C V0 j f a X U V ca av cb bv tr hc ha fr ar h z kind w
 (M:=dst F T R)(n:=s 0)(S:=s 1)(k:=s 2)(u:=s 3)(base:env G Q F T R budget v r p q root s D C)
 (mk:derives G(conditions K))(mn:derives G(conditions N))(iq:derives G(inc Q K))(point:derives G(pt Q F r n k S D u V0))
 (fit:derives G(Le j(low Q)))(normal:derives G(nf N(Succ n)(app f a)))(source:derives G(mix Q N j(Succ n)S f a X U V ca av cb bv tr hc ha))
 (fn:derives G(raw K k u f fr))(physical:derives G(seen kind K n fr ar h z w)):
 derives G(match kind with ArithmeticCapturedInnerReadCases.Neutral=>Eq Zero Zero|_=>And(prices av bv(r 8))(coef M(r 8)(Succ n)S X)end).
Proof.
 pose(ready:=ArithmeticFusedPathDeclarationHead.ready base). pose(mq:=and_left _ _ _ ready). pose(mm:=and_left _ _ _ (and_right _ _ _ ready)).
 pose(im:=ArithmeticFusedPathDeclarationHead.inside base). pose(nu:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 pose(all:=all_rows G Q K N M n S k u(r 8)mq mk mn mm iq im nu(retained_basis G Q K N F T R budget v r p q root s D C base mk iq)).
 pose proof(all_elim G _ j all)as prev;rewrite inst_row in prev.
 pose(neg:=ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ mn normal).
 pose(original:=original_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source).
 destruct kind;[apply eq_reflexivity| |].
 all:eapply(ArithmeticNeutralSpineGrade.application G Q M(r 8)(Succ n)S f a X U V ca av cb bv tr hc ha mm im original);
    eapply(use G Q K N M n S k u(r 8)j f(pi U V)fr(w 2)(w 3)prev);apply and_intro;[exact fit|apply and_intro;[exact(and_left _ _ _ source)|apply and_intro;[exact neg|apply and_intro;[exact fn|]]]].
 - apply or_left;field physical.
 - apply or_right;field physical.
Qed.

End ArithmeticFusedStampedSpinePrice.
Print Assumptions ArithmeticFusedStampedSpinePrice.all_rows.
Print Assumptions ArithmeticFusedStampedSpinePrice.at_read.
