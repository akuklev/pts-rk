(** Invert the context child of a variable rule. The predecessor depth code
    is read from the literal extension clause in the original checker. *)
From SubstitutionBinders Require Import Ops.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourceLeafRules
 ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticDiscreteOrder.
From OriginalContext Require Subtree.
From ProjectedWF Require Labels.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafRules ArithmeticNormalLookupValues ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := (binary GExtend).
Local Abbreviation rr Q R op xs := (fact R (Succ Q) op xs).
Definition fields Q R ds C d n D A := And (Eq C (ext D A))
 (And (rr Q R Natural [d;n]) (rr Q R Natural [ds;Succ n])).
Definition last Q R ds C := Or (Eq C (atom GEmpty)) (ArithmeticBoundedQuantifierBlocks.exists_block 4 Q
 (fields (up 4 Q) (up 4 R) (up 4 ds) (up 4 C) (Var 3) (Var 2) (Var 1) (Var 0))).
Lemma fields_sub Q R ds C d n D A s:subst_formula s (fields Q R ds C d n D A)=
 fields (subst_term s Q) (subst_term s R) (subst_term s ds) (subst_term s C)
   (subst_term s d) (subst_term s n) (subst_term s D) (subst_term s A).
Proof. unfold fields;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma last_sub Q R ds C s:subst_formula s (last Q R ds C)=last (subst_term s Q)(subst_term s R)(subst_term s ds)(subst_term s C).
Proof. unfold last;cbn [subst_formula];rewrite ArithmeticGroundHornSyntax.block_subst,fields_sub,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition query := Imp (Eq (Var 0) (cj (Var 4) (Var 5))) (last (Var 2)(Var 3)(Var 4)(Var 5)).
Lemma query_eq e c j:result query e c j=Imp (Eq j (cj (e 2)(e 3))) (last (e 0)(e 1)(e 2)(e 3)).
Proof. unfold result,query;cbn [subst_formula];rewrite last_sub,Subtree.cj_sub;reflexivity. Qed.
Lemma small:bounded query.
Proof. unfold query,last,fields;apply bounded_imp;[constructor|apply bounded_or;[constructor|]].
 apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma insert G Q R ds C d n D A (eq:derives G (Eq C (ext D A))) (dn:derives G (rr Q R Natural [d;n]))
 (sn:derives G (rr Q R Natural [ds;Succ n])) (ctx:derives G (rr Q R Context [n;D])) (sc:derives G (rr Q R Scope [n;A])):
 derives G (last Q R ds C).
Proof. apply or_right. eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>nth i [A;D;n;d] Zero)).
 - intros [|[|[|[|i]]]] h;try lia;cbn [nth];apply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ _ 1 sc)|exact (field_bound _ _ _ _ _ 1 ctx)|
     exact (field_bound _ _ _ _ _ 1 dn)|exact (field_bound _ _ _ _ _ 0 dn)].
 - rewrite fields_sub,!ArithmeticLocalAssignments.assign_up. apply and_intro;[exact eq|apply and_intro;assumption].
Qed.
Local Ltac wrong tag :=
 intros ? ? ? ? _ _ _ _ _ _ _ _;rewrite query_eq;apply imp_intro,false_elim;
 eapply (ArithmeticTreeDeductions.unary_distinct _ tag GEmpty);[discriminate|apply here].
Lemma cases:rule_cases query (Eq Zero Zero).
Proof.
 unfold rule_cases;cbn [ArithmeticCheckerRules.rules cases_for]. split;[|split;[|]].
 - intros G e c cs _ _ _ _ _ _ _ _;rewrite query_eq;apply imp_intro,or_left,symmetry.
   eapply and_right, (Labels.fields _ Labels.context Labels.context (nc 0) (atom GEmpty) _ _);apply here.
 - intros G e c cs _ m _ _ _ _ values _;rewrite query_eq;apply imp_intro.
   pose (eq:=ltac:(apply here):derives (Eq (cj (Var 3) (ext (Var 1) (Var 4))) (cj (e 2) (e 3))::G)
       (Eq (cj (Var 3) (ext (Var 1) (Var 4))) (cj (e 2) (e 3)))).
   pose (h:=Labels.fields _ Labels.context Labels.context _ _ _ _ eq).
   eapply (insert _ _ _ _ _ (Var 0) (Var 2) (Var 1) (Var 4));[apply symmetry;exact (and_right _ _ _ h)| | | |].
   + apply under;exact (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Natural [Var 0;Var 2] 0 ltac:(cbn;lia) eq_refl values).
   + eapply two_equal;[exact (and_left _ _ _ h)|apply eq_reflexivity|apply under;
     exact (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Natural [Var 3;Succ (Var 2)] 4 ltac:(cbn;lia) eq_refl values)].
   + apply under;exact (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Context [Var 2;Var 1] 1 ltac:(cbn;lia) eq_refl values).
   + apply under;exact (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Scope [Var 2;Var 4] 2 ltac:(cbn;lia) eq_refl values).
 - do 6 (split;[wrong CVar|]);do 8 (split;[wrong ERefl|]);exact tt.
Qed.
Theorem shape G Q R b ds C (m:derives G (model Q R (Succ Q))) (wf:derives G (rr Q R Tree [b;cj ds C])):
 derives G (last Q R ds C).
Proof.
 pose (e:=fun i:nat=>nth i [Q;R;ds;C] Zero).
 pose (h:=ArithmeticSourceTreeInduction.tree G query (Eq Zero Zero) e b (cj ds C) small cases (eq_reflexivity _ Zero) m wf).
 rewrite query_eq in h. exact (imp_elim _ _ _ h (eq_reflexivity _ _)).
Qed.
Print Assumptions shape.

Theorem at_lookup G Q R b ds C i X Z (m:derives G (model Q R (Succ Q)))
 (wf:derives G (rr Q R Tree [b;cj ds C])) (lk:derives G (rr Q R Lookup [C;i;X]))
 (use:forall J f d n D A,ArithmeticSourceModelWitnesses.extends G J f->
   derives J (fields (rn f Q)(rn f R)(rn f ds)(rn f C) d n D A)->derives J (rename_formula f Z)):
 derives G Z.
Proof.
 eapply or_elim;[exact (shape G Q R b ds C m wf)| |].
 - apply false_elim. eapply ArithmeticNormalLookupValues.empty_lookup;[apply under;exact m|].
   eapply ArithmeticCallArguments.three_equal;[apply here|apply eq_reflexivity|apply eq_reflexivity|apply under;exact lk].
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 4 Q);[|apply here].
   match goal with |-derives (?H::?K) _=>eapply (use _ (fun j=>4+j) (Var 3) (Var 2) (Var 1) (Var 0));
     [intros F h;apply (ArithmeticSourceModelWitnesses.under_block 4 _ Q H);apply under;exact h|apply here] end.
Qed.
Print Assumptions at_lookup.
