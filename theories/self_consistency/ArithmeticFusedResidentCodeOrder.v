(** Consecutive positive numeral codes have a gap of at least two.
    Consequently increasing the de Bruijn index never shrinks the
    original code, including when the binary successor carries. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticPairDeductions ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallBounds ArithmeticPositiveCases ArithmeticPositiveChildCodes ArithmeticPositiveDigitView
 ArithmeticPositiveSuccessorSteps ArithmeticSuccessorCodeBounds ArithmeticCallCongruence ArithmeticNumeralDeductions ArithmeticPositiveInjectivity
 ArithmeticEncodingFunctionSyntax ArithmeticHornCases ArithmeticCheckerInversion ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceStageSelection ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticStructuralCallBounds ArithmeticSourceModelWitnesses ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticPrefixRules
 ArithmeticHornProofs ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticNaturalFunctionality ArithmeticNaturalSuccessorBound ArithmeticClauseRenaming ArithmeticClauseAssignments.
Module ArithmeticFusedResidentCodeOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticPositiveCases.ArithmeticPositiveCases ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticCheckerInversion.ArithmeticCheckerInversion
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCallCongruence.ArithmeticCallCongruence EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pos W T a n:=(fact T(Succ W)Positive[a;n]). Local Abbreviation natural W T a n:=(fact T(Succ W)Natural[a;n]).
Local Abbreviation gap a b:=(Le(Succ(Succ a))b). Local Abbreviation before:=ArithmeticInductionSyntax.before.
Local Abbreviation mod W T:=(model W T(Succ W)). Local Abbreviation allb:=ArithmeticBoundedQuantifierBlocks.alls.

Lemma pair_gap G x y a b (grow:derives G(Le(Succ(Add x y))(Add a b)))(tagged:derives G(Le(Succ Zero)a)):
 derives G(gap(pair_term x y)(pair_term a b)).
Proof.
 pose(s:=Add a b).
 pose(strict:=ArithmeticPairDeductions.ordered G x y Zero s(right_equality _ _ _ _ (symmetry _ _ _ (ArithmeticAdditionOrder.left_zero G s))grow)).
 assert(mid:derives G(Eq(pair_term Zero s)(Add(numeral 32)(Mul s s)))).
 { unfold pair_term;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_zero|];apply addition_right,multiplication;apply ArithmeticAdditionOrder.left_zero. }
 pose(one:=successor_monotone _ _ _ (right_equality _ _ _ _ mid strict)).
 eapply transitive;[exact one|]. unfold pair_term. fold s.
 eapply left_equality;[eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor,arithmetic,addition_zero]|].
 apply ArithmeticAdditionOrder.right_monotone;exact tagged.
Qed.
Lemma even_gap G a:derives G(gap(constructor false a)(constructor true a)).
Proof. apply pair_gap;[eapply right_equality;[apply symmetry,left_successor|apply reflexive]|apply successor_monotone,zero]. Qed.
Lemma odd_gap G a b (h:derives G(gap a b)):derives G(gap(constructor true a)(constructor false b)).
Proof. apply pair_gap;[|apply successor_monotone,zero].
 eapply left_equality with(s:=Add(numeral 2)(Succ(Succ a)));[|apply ArithmeticAdditionOrder.right_monotone;exact h].
 eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
 apply successor;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor].
Qed.

(** Both monotonicity arguments need two bounded parameters for each
    induction index. The same interface handles numeral and shift facts. *)
Inductive kind:=Digits|Insertion.
Definition input q W T a n b:=match q with Digits=>And(pos W T a n)(pos W T b(Succ n))|Insertion=>fact T(Succ W)Shift[n;a;b]end.
Definition out q a b:=match q with Digits=>gap a b|Insertion=>Le a b end.
Definition test q W T a n b:=Imp(input q W T a n b)(out q a b).
Definition row q W T a:=allb 2 W(test q(up 2 W)(up 2 T)(up 2 a)(Var 1)(Var 0)).
Definition property q W T:=row q(shift_term W)(shift_term T)(Var 0).
Lemma test_sub q W T a n b f:subst_formula f(test q W T a n b)=test q(st f W)(st f T)(st f a)(st f n)(st f b).
Proof. destruct q;unfold test,input,out;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma test_ren q W T a n b f:rename_formula f(test q W T a n b)=test q(rn f W)(rn f T)(rn f a)(rn f n)(rn f b).
Proof. destruct q;unfold test,input,out;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma row_sub q W T a f:subst_formula f(row q W T a)=row q(st f W)(st f T)(st f a).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren q W T a f:rename_formula f(row q W T a)=row q(rn f W)(rn f T)(rn f a).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma prop_ren q W T f:rename_formula(lift_rename f)(property q W T)=property q(rn f W)(rn f T).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma past_row q W T:ArithmeticInductionSyntax.past(property q W T)=before(property q(shift_term W)(shift_term T))(Var 0).
Proof. unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. Qed.
Lemma inst_row q W T a:inst a(property q W T)=row q W T a.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma ih_ren q W T a f:rename_formula f(before(property q W T)a)=before(property q(rn f W)(rn f T))(rn f a).
Proof. rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma apply_at G q W T a n b (h:derives G(row q W T a))(i:derives G(input q W T a n b)):derives G(out q a b).
Proof.
 assert(bounds:derives G(And(Le n W)(Le b W))).
 {destruct q;apply and_intro;apply reflects.
  - exact(field_bound _ _ _ Positive[a;n]1(and_left _ _ _ i)).
  - exact(field_bound _ _ _ Positive[b;Succ n]0(and_right _ _ _ i)).
  - exact(field_bound _ _ _ Shift[n;a;b]0 i).
  - exact(field_bound _ _ _ Shift[n;a;b]2 i). }
 pose(s:=fun j=>nth j[b;n]Zero).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G _ _ s ltac:(intros [|[|j]] h0;try lia;first[exact(and_left _ _ _ bounds)|exact(and_right _ _ _ bounds)])h)as use.
 rewrite test_sub,!ArithmeticLocalAssignments.assign_up in use;exact(imp_elim _ _ _ use i).
Qed.
Lemma prior G q W T a t n b (h:derives G(before(property q W T)t))(small:derives G(Le(Succ a)t))(i:derives G(input q W T a n b)):derives G(out q a b).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ h small)as r;rewrite inst_row in r;exact(apply_at _ _ _ _ _ _ _ r i). Qed.
Lemma induction G q W T (mr:derives G(mod W T))
 (step:forall J f a n b,mv G J f->derives J(mod(rn f W)(rn f T))->derives J(before(property q(rn f W)(rn f T))a)->
 derives J(input q(rn f W)(rn f T)a n b)->derives J(out q a b)):derives G(All(property q W T)).
Proof.
 apply ArithmeticStrongInduction.course_of_values.
 - destruct q;unfold property,row,test,input,out;repeat first[solve[apply fact_bounded]|apply ArithmeticBoundedQuantifierBlocks.alls_bounded|apply bounded_imp|apply bounded_and|apply bounded_le].
 - apply all_intro,imp_intro. match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(hist:=here C F)end.
   unfold property.
   unfold row;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
   match goal with |-derives (?F::?C) _=>pose(v:=ArithmeticSourceModelWitnesses.under_block 2 (ArithmeticInductionSyntax.past(property q W T)::map shift_formula G) (shift_term W) F)end.
   pose(both:=ArithmeticSourceStageSelection.ArithmeticSourceStageSelection.compose _ _ _ _ _ m v).
   assert(h0:derives (ArithmeticInductionSyntax.past(property q W T)::map shift_formula G) (before(property q(shift_term W)(shift_term T))(Var 0)))by(rewrite <-past_row;exact hist).
   pose proof(v _ h0)as h1;rewrite ih_ren in h1;unfold shift_term in h1;rewrite !rename_term_comp in h1.
   eapply(step _ (fun i=>2+S i)(Var 2)(Var 1)(Var 0)both);[lift both mr model_rename|exact h1|].
   unfold up,shift_term in *;rewrite <- (rename_term_comp W (fun i=>2+i) S),<- (rename_term_comp T (fun i=>2+i) S);apply here.
Qed.
Definition odd_value G W T t a n b (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property Digits W T) t)) (HA:derives G (Le (Succ a) t))
 (HF:derives G (fact T (Succ W) Positive [a;n]))
 (HK:derives G (fact T (Succ W) Positive [b;value false (Succ n)])) :
 derives G (gap (constructor true a) b).
Proof.
 pose proof (ArithmeticPositiveDigitView.recover G false W T b (Succ n) HM (successor_monotone G Zero n (zero G n)) HK) as HV.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite ih_ren in PP.
 pose proof (renaming _ _ Datatypes.S HA) as PA;cbn [rename_formula rename_term] in PA.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 assert (HN:derives G (Le n W)) by (apply reflects;exact (field_bound G T (Succ W) Positive [a;n] 1 HF)).
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 unfold ArithmeticPositiveDigitView.view,BEx in HV;eapply ex_elim;[exact HV|].
 unfold shift_formula;cbn [rename_formula];cbn[rename_term];rewrite constructor_rename.
 eapply right_equality;[apply symmetry;eapply and_left;eapply and_right;apply here|].
 apply odd_gap.
 eapply(prior _ Digits _ _ _ _ _ _);[relax PP|relax PA|apply and_intro;[relax PF|eapply and_right;eapply and_right;apply here]].
Defined.
Definition one_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_one G W T (Succ W) (invoke Positive [a;n]) (gap a b).
Proof.
 unfold branch;rewrite raise_zero.
 match goal with |-derives ?C _=>pose proof (one_head C T (Succ W) a n (here _ _)) as HE end.
 match goal with |-derives ?C _=>assert(E:derives C (Eq b ArithmeticSuccessorCodeBounds.two_code))end.
 { eapply ArithmeticPositiveSuccessorSteps.at_two;[apply under;exact HM|].
   eapply two_equal;[apply eq_reflexivity|apply successor,symmetry;eapply second_argument;exact HE|apply under;exact HK]. }
 eapply left_equality;[apply successor,successor;eapply first_argument;exact HE|].
 eapply right_equality;[apply symmetry;exact E|].
 eapply transitive;[|apply ArithmeticPairDeductions.tag_bound];do 3 apply successor_monotone;apply zero.
Defined.
Definition even_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_even G W T (Succ W) (invoke Positive [a;n]) (gap a b).
Proof.
 change (branch (digit_clause false) G W T (Succ W) (invoke Positive [a;n]) (gap a b)).
 unfold branch;rewrite locals;unfold raise;cbn[rename_formula rename_term].
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map rename_term] in PK.
 match goal with |-derives ?C _=>
 pose proof (digit_head C false T (Succ W) a n (here _ _)) as HE;
 pose proof (digit_fact C false T (Succ W) (invoke Positive [a;n]) (here _ _)) as HF;
 assert (HV:derives C (fact (up 2 T) (Succ (up 2 W)) Positive [up 2 b;value true (Var 1)])) end.
 { eapply two_equal;[apply eq_reflexivity|apply successor,symmetry;eapply second_argument;exact HE|apply under;exact PK]. }
 match goal with |-derives ?C _=>
 pose proof (all_elim C _ (Var 0) (ArithmeticPositiveInjectivity.all_injective C (up 2 W) (up 2 T) (Succ (up 2 W)) (under _ _ _ PM))) as HU end.
 rewrite ArithmeticEncodingFunctionSyntax.property_inst in HU.
 match goal with |-derives ?C _=>assert (HB:derives C (Eq (up 2 b) (constructor true (Var 0)))) end.
 { eapply (ArithmeticPositiveChildCodes.constructor_code _ true (up 2 W) (up 2 T) (Succ (up 2 W)) (Var 0) (Var 1) (up 2 b));
   [apply under;exact PM|exact HU|apply under;exact (variable_bound 2 W G 1 ltac:(lia))|exact HF|exact HV]. }
 eapply right_equality;[apply symmetry;exact HB|].
 eapply left_equality;[apply successor,successor;eapply first_argument;exact HE|apply even_gap].
Defined.
Definition odd_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property Digits W T) a))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_odd G W T (Succ W) (invoke Positive [a;n]) (gap a b).
Proof.
 change (branch (digit_clause true) G W T (Succ W) (invoke Positive [a;n]) (gap a b)).
 unfold branch;rewrite locals;unfold raise;cbn[rename_formula rename_term].
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite ih_ren in PP.
 pose proof (push 2 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map rename_term] in PK.
 match goal with |-derives ?C _=>
 pose proof (digit_head C true T (Succ W) a n (here _ _)) as HE;
 pose proof (digit_fact C true T (Succ W) (invoke Positive [a;n]) (here _ _)) as HF;
 assert (HV:derives C (fact (up 2 T) (Succ (up 2 W)) Positive [up 2 b;value false (Succ (Var 1))])) end.
 { eapply two_equal;[apply eq_reflexivity| |apply under;exact PK].
   eapply ArithmeticEquality.transitivity;[apply successor,symmetry;eapply second_argument;exact HE|apply symmetry,double_successor]. }
 eapply left_equality;[apply successor,successor;eapply first_argument;exact HE|].
 eapply odd_value;[apply under;exact PM|apply under;exact PP| |exact HF|exact HV].
 eapply right_equality;[eapply first_argument;exact HE|apply ArithmeticPairDeductions.right_bound].
Defined.

Theorem digits G W T a n b (mr:derives G(mod W T))(lo:derives G(pos W T a n))(hi:derives G(pos W T b(Succ n))):derives G(gap a b).
Proof.
 assert(all0:derives G(All(property Digits W T))).
 { apply(induction _ _ _ _ mr);intros J f t i v m cfg hist inp.
   pose(first:=and_left _ _ _ inp). pose(last:=and_right _ _ _ inp).
   eapply checker;[|exact cfg|exact(and_left _ _ _ first)|exact(and_right _ _ _ first)].
   split;[eapply one_step;eassumption|split;[eapply even_step;eassumption|split;[eapply odd_step;eassumption|exact tt]]]. }
 pose proof(all_elim _ _ a all0)as h;rewrite inst_row in h;exact(apply_at _ Digits _ _ _ _ _ h(and_intro _ _ _ lo hi)).
Qed.
Theorem numeral G W T a n b (mr:derives G(mod W T))(lo:derives G(natural W T a n))(hi:derives G(natural W T b(Succ n))):derives G(Le a b).
Proof.
 pose(positive:=ArithmeticNaturalSuccessorBound.positive_successor G W T b n mr hi).
 eapply or_elim;[exact(ArithmeticNaturalFunctionality.natural_view _ _ _ _ _ _ mr lo)| |].
 - eapply left_equality;[apply symmetry;eapply and_left;apply here|apply zero].
 - do 2 apply ArithmeticCallBounds.forget_successor;eapply digits;[apply under;exact mr|apply here|apply under;exact positive].
Qed.

Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Definition copy_branch G c W T t k u args
 (EH:head c=invoke Shift args) (EQ:nth 1 args Zero=nth 2 args Zero) :
 branch c G W T (Succ W) (invoke Shift [k;t;u]) (Le t u).
Proof.
 unfold branch,raise;cbn[rename_formula].
 match goal with |-derives ?C _=>pose proof (copied C c T (Succ W) Shift args [k;t;u] 1 2 EH EQ (here _ _)) as E end.
 cbn [nth] in E;eapply right_equality;[exact E|apply reflexive].
Defined.
Definition above_branch G W T t k u (HM:derives G (model W T (Succ W))) :
 branch shift_above G W T (Succ W) (invoke Shift [k;t;u]) (Le t u).
Proof.
 pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 unfold branch;change (derives (matrix shift_above T (Succ W) (invoke Shift [k;t;u])::context 4 W G) (raise 4 (Le t u))).
 unfold raise;cbn[rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (premise C shift_above T (Succ W) (invoke Shift [k;t;u]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (premise C shift_above T (Succ W) (invoke Shift [k;t;u]) 1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
 cbn [nth] in EI,EO;eapply left_equality;[exact EI|].
 eapply right_equality;[exact EO|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];eapply numeral;[apply under;exact PM|exact HA|exact HB].
Defined.
Definition node_branch G W T q t k u (HP:derives G (before (property Insertion W T) t)) :
 branch (clause q) G W T (Succ W) (invoke Shift [k;t;u]) (Le t u).
Proof.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite ih_ren in PP.
 unfold branch;rewrite local_size;unfold raise;cbn[rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as EI;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as EO;
 pose proof (first_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FA;
 pose proof (second_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FB end.
 rewrite local_size in EI,EO;cbn [nth] in EI,EO.
 eapply left_equality;[exact EI|].
 eapply right_equality;[exact EO|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
 - eapply(prior _ Insertion _ _ _ _ _ _);[apply under;exact PP| |exact FA].
   eapply right_equality;[exact EI|apply first_bound].
 - eapply(prior _ Insertion _ _ _ _ _ _);[apply under;exact PP| |exact FB].
   eapply right_equality;[exact EI|apply second_bound].
Defined.

Theorem shift G W T k t u (mr:derives G(mod W T))(edge:derives G(fact T(Succ W)Shift[k;t;u])):derives G(Le t u).
Proof.
 assert(all0:derives G(All(property Insertion W T))).
 { apply(induction _ _ _ _ mr);intros J f a i b m cfg hist inp.
   eapply checker;[|exact cfg|exact(and_left _ _ _ inp)|exact(and_right _ _ _ inp)].
   split;[exact(copy_branch J shift_sort _ _ a i b [Var 0;unary TSort(Var 1);unary TSort(Var 1)]eq_refl eq_refl)|].
   split;[exact(copy_branch J shift_below _ _ a i b [Var 0;unary TVar(Var 1);unary TVar(Var 1)]eq_refl eq_refl)|].
   split;[exact(above_branch J _ _ a i b cfg)|].
   split;[exact(node_branch J _ _ PiNode a i b hist)|split;[exact(node_branch J _ _ LamNode a i b hist)|split;[exact(node_branch J _ _ AppNode a i b hist)|exact tt]]]. }
 pose proof(all_elim _ _ t all0)as h;rewrite inst_row in h;exact(apply_at _ Insertion _ _ _ _ _ h edge).
Qed.
End ArithmeticFusedResidentCodeOrder.
Print Assumptions ArithmeticFusedResidentCodeOrder.digits.
Print Assumptions ArithmeticFusedResidentCodeOrder.shift.
