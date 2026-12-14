(** A normal non-lambda operator of dependent product type has a
    variable-headed spine. Quantify over the two components of its type so
    the induction can follow the operator of each nested application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticFormulaActions ArithmeticContextInsertionSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedHeadCases ArithmeticTypedSourceFunctionHeads ArithmeticTypedEnvironment
 ArithmeticFusedZeroHead ArithmeticJointBetaInputs ArithmeticNormalizedApplicationOrigin ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated
 ArithmeticFusedOccurrenceCopyHead ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedTypedInert.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Definition input P n D cap t A B:=And(ty P n D t(pi A B))(And(nf P n t)(And(Not(lam t))(Le t cap))).
Definition point P n D cap t A B:=Imp(input P n D cap t A B)(inert cap t).
Definition row P n D cap t:=ArithmeticBoundedQuantifierBlocks.alls 2(normal_bound P)
 (point(up_parameters 2 P)(up 2 n)(up 2 D)(up 2 cap)(up 2 t)(Var 1)(Var 0)).
Definition property P n D cap:=row(rename_parameters S P)(shift_term n)(shift_term D)(shift_term cap)(Var 0).
Definition prior P n D cap t:=before(property P n D cap)t.
Lemma point_ren P n D cap t A B f:rename_formula f(point P n D cap t A B)=point(rename_parameters f P)(rn f n)(rn f D)(rn f cap)(rn f t)(rn f A)(rn f B).
Proof. unfold point,input,Not;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticFusedOccurrenceCopySpineClosed.inert_ren;reflexivity. Qed.
Lemma point_sub P n D cap t A B f:subst_formula f(point P n D cap t A B)=point(subst_parameters f P)(st f n)(st f D)(st f cap)(st f t)(st f A)(st f B).
Proof. unfold point,input,Not;cbn[subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticContextInsertionSyntax.binary_subst,
 ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypedEnvironmentSyntax.lambda_subst,ArithmeticFusedOccurrenceCopySpineClosed.inert_sub;reflexivity. Qed.
Lemma row_ren P n D cap t f:rename_formula f(row P n D cap t)=row(rename_parameters f P)(rn f n)(rn f D)(rn f cap)(rn f t).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub P n D cap t f:subst_formula f(row P n D cap t)=row(subst_parameters f P)(st f n)(st f D)(st f cap)(st f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma applied P n D cap t:inst t(property P n D cap)=row P n D cap t.
Proof. unfold property,inst;rewrite row_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren P n D cap f:rename_formula(lift_rename f)(property P n D cap)=property(rename_parameters f P)(rn f n)(rn f D)(rn f cap).
Proof. unfold property;rewrite row_ren,parameters_shift,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren P n D cap t f:rename_formula f(prior P n D cap t)=prior(rename_parameters f P)(rn f n)(rn f D)(rn f cap)(rn f t).
Proof. unfold prior;rewrite before_rename,prop_ren;reflexivity. Qed.
Lemma past_eq P n D cap:past(property P n D cap)=prior(rename_parameters S P)(shift_term n)(shift_term D)(shift_term cap)(Var 0).
Proof. unfold past,insert;rewrite prop_ren;reflexivity. Qed.
Lemma use G P n D cap t A B (all0:derives G(row P n D cap t))(given:derives G(input P n D cap t A B)):derives G(inert cap t).
Proof.
 pose(vals:=fun i=>nth i[B;A]Zero). pose(data:=and_left _ _ _ given).
 assert(bound:derives G(Le(pi A B)(normal_bound P)))by(exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3 data))).
 assert(bs:forall i,i<2->derives G(Le(vals i)(normal_bound P))).
 { intros [|[|i]] ok;try lia. all:eapply(transitive _ _ (pi A B) _);[apply ArithmeticCallBounds.forget_successor;first[apply ArithmeticBinaryConstructors.second_bound|apply ArithmeticBinaryConstructors.first_bound]|exact bound]. }
 pose proof(ArithmeticUniversalBlocks.assigned 2 G(normal_bound P)_ vals bs all0)as one.
 rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in one;exact(imp_elim _ _ _ one given).
Qed.

Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Lemma application G P n D cap t A B f x (mp:derives G(conditions P))(body:derives G(input P n D cap t A B))
 (ih:derives G(prior P n D cap t))(eq0:derives G(Eq t(app f x))):derives G(inert cap t).
Proof.
 pose(typed:=and_left _ _ _ body);pose(normal:=and_left _ _ _ (and_right _ _ _ body));pose(bound:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ body))).
 assert(tf:derives G(ty P n D(app f x)(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 assert(nf0:derives G(nf P n(app f x)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 pose(nx:=ArithmeticFusedZeroHead.second G P ArithmeticBinaryConstructors.AppNode n f x mp nf0).
 pose(left:=ArithmeticFusedZeroHead.first G P ArithmeticBinaryConstructors.AppNode n f x mp nf0).
 pose(nl:=ArithmeticJointBetaInputs.source_not_lambda G P n f x mp nf0).
 assert(sm:derives G(Le(Succ f)t))by(eapply right_equality;[apply symmetry;exact eq0|apply ArithmeticBinaryConstructors.first_bound]).
 eapply(ArithmeticNormalizedApplicationOrigin.observe G P n D f x(pi A B)_ mp tf nx).
 intros J z U V ca av cb bv tr hc ha more orig;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 pose proof(more _ eq0)as same;cbn[rename_formula]in same;rewrite ArithmeticBinaryConstructors.binary_rename in same.
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry;exact same|apply ArithmeticFusedOccurrenceCopySpineClosed.application].
 - eapply left_equality;[exact same|exact(more _ bound)].
 - pose proof(more _ ih)as prior0;rewrite prior_ren in prior0.
   pose proof(ArithmeticPrefixRules.use_row _ _ _ _ prior0(more _ sm))as line;rewrite applied in line.
   eapply(use J(rename_parameters z P)(rn z n)(rn z D)(rn z cap)(rn z f)U V line).
   apply and_intro;[exact(and_left _ _ _ orig)|apply and_intro;[lift more left ArithmeticHereditaryNormalSyntax.normal_rename|apply and_intro]].
   + pose proof(more _ nl)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no;exact no.
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(more _ sm)|exact(more _ bound)].
Qed.
Lemma at_term G P n D cap t A B(mp:derives G(conditions P))(given:derives G(input P n D cap t A B))(ih:derives G(prior P n D cap t)):derives G(inert cap t).
Proof.
 pose(typed:=and_left _ _ _ given);pose(non:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ given)));pose(room:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ given))).
 eapply(ArithmeticTypedHeadCases.cases G P n D t(pi A B)_ mp typed).
 - intros J z v c more eq0;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren;destruct v.
   + eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry;exact eq0|apply ArithmeticFusedOccurrenceCopySpineClosed.variable;eapply left_equality;[exact eq0|exact(more _ room)]].
   + apply false_elim;eapply(ArithmeticTypedSourceFunctionHeads.impossible_sort J(rename_parameters z P)(rn z n)(rn z D)c(rn z A)(rn z B));[lift more mp conditions_rename|].
     pose proof(more _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in ty0;eapply ArithmeticFactTransport.transport;[|exact ty0];eqs.
 - intros J z k f x more eq0;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren;destruct k.
   + apply false_elim;eapply(ArithmeticTypedSourceFunctionHeads.impossible_product J(rename_parameters z P)(rn z n)(rn z D)f x(rn z A)(rn z B));[lift more mp conditions_rename|].
     pose proof(more _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in ty0;eapply ArithmeticFactTransport.transport;[|exact ty0];eqs.
   + apply false_elim;eapply imp_elim;[|exact(ArithmeticFusedOccurrenceCopyHead.shape_at J true(rn z t)f x eq0)].
     pose proof(more _ non)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no;exact no.
   + eapply(application J(rename_parameters z P)(rn z n)(rn z D)(rn z cap)(rn z t)(rn z A)(rn z B)f x);[lift more mp conditions_rename| |lift more ih prior_ren|exact eq0].
     pose proof(more _ given)as data;unfold input,Not in data;cbn[rename_formula]in data;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,
       ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename in data;exact data.
Qed.

Theorem at_product G P n D cap t A B (mp:derives G(conditions P))(typed:derives G(ty P n D t(pi A B)))
 (norm:derives G(nf P n t))(non:derives G(Not(lam t)))(bound:derives G(Le t cap)):derives G(inert cap t).
Proof.
 assert(all0:derives G(All(property P n D cap))).
 { apply ArithmeticStrongInduction.course_of_values.
   - unfold property,row;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,input,Not.
     repeat first[apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|
       apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply bounded_imp|apply bounded_and|apply bounded_le|apply bounded_bot].
   - apply all_intro,imp_intro;unfold property at 2;unfold row;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
     pose(P0:=rename_parameters S P). pose(n0:=shift_term n). pose(D0:=shift_term D). pose(c0:=shift_term cap).
     pose(f:=fun i=>2+i). pose(t0:=up 2(Var 0)).
     match goal with |-derives (?H::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2(past(property P n D cap)::map shift_formula G)(normal_bound P0)H)end.
     eapply(at_term _ (up_parameters 2 P0)(up 2 n0)(up 2 D0)(up 2 c0)t0(Var 1)(Var 0));[|apply here|].
     + pose proof(renaming _ _ S mp)as cfg;rewrite conditions_rename in cfg;lift m (under _ (past(property P n D cap)) _ cfg) conditions_rename.
     + pose proof(m _ (here(map shift_formula G)(past(property P n D cap))))as h;rewrite past_eq,prior_ren in h;rewrite past_eq;exact h. }
 pose proof(all_elim G _ t all0)as line;rewrite applied in line.
 apply(use G P n D cap t A B line);apply and_intro;[exact typed|apply and_intro;[exact norm|apply and_intro;assumption]].
Qed.
End ArithmeticDevelopedTypedInert.
Print Assumptions ArithmeticDevelopedTypedInert.at_product.
