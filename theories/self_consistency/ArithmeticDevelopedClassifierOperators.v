(** Pointwise remaining demands_for at the actual addressed applications beneath
    one physical copy. Source and target prices stay xg,j on the route. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformSweepBetaSource ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedOccurrenceCopyRootedLayer ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyOperatorView
 ArithmeticFusedOccurrenceCopyOperatorCases ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated
 ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalDemand ArithmeticDevelopedFilteredDeadline
 ArithmeticLiftedPassRows ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyRigid ArithmeticDevelopedRigidReturn
 ArithmeticTreeCodes ArithmeticFusedOccurrenceCopyTreeView ArithmeticRankedSubstitutionNodeData
 ArithmeticFusedOccurrenceCopySpinePrefix ArithmeticFusedOccurrenceCopySpinePrefixOperators ArithmeticOccurrenceVariableAction.
Module ArithmeticDevelopedClassifierOperators.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs := (nat -> term).
Section Queries.
Variable seed:ArithmeticRankedOccurrenceInduction.motive.
Local Abbreviation raw := (ArithmeticDevelopedNormalDemand.motive seed).
Local Abbreviation grant := (ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation Q := (ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank := ArithmeticUniformStampObservers.rank_size.
Local Abbreviation head := ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation normal p n t l := (ArithmeticDevelopedNormalClass.normal (rank p) (p 4) n t l).
Local Abbreviation inert := ArithmeticFusedOccurrenceCopySpineDemand.eligible.
Local Abbreviation key := (ArithmeticFusedOccurrenceCopyRequests.key Q true).
Local Abbreviation picked := ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation cell := ArithmeticFusedOccurrenceCopyOperatorView.cell.
Local Abbreviation subcell := ArithmeticFusedOccurrenceCopyOperatorCases.under_context.
Definition forms p t := Or (head true t) (Or (inert p t) (head false t)).
Lemma forms_ren p t f : rename_formula f (forms p t) = forms (ren f p) (rename_term f t).
Proof. unfold forms;cbn[rename_formula];rewrite !ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticFusedOccurrenceCopySpineDemand.eligible_ren;reflexivity. Qed.
Lemma positive_forms G p d n t l g h j (M:derives G(model_at(pars p))) (row:derives G(entry(pars p)d n t l g h))
 (positive:derives G(Le(Succ j)g)):derives G(forms p t).
Proof.
 eapply (invert G (pars p) d n t l g h _ M row).
 intros K f move k z box ed en et el eg eh checks kids;rewrite forms_ren.
 destruct k as [[]|[]|v].
 - apply or_right,or_left;eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact et|].
   apply ArithmeticFusedOccurrenceCopySpineClosed.variable;eapply transitive;[|apply ArithmeticLiftedPassRows.rank_room].
   eapply left_equality;[apply symmetry;exact et|rewrite <-ArithmeticUniformStampObservers.rank_ren;
     exact (move _ (ArithmeticRankedCompactRows.field G(pars p)d n t l g h 2 row))].
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply transitive;[|apply zero];eapply right_equality;[apply symmetry;exact eg|exact (move _ positive)].
 - apply or_left;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et.
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply transitive;[|apply zero];eapply right_equality;[apply symmetry;exact eg|exact (move _ positive)].
 - apply or_right,or_right;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et.
Qed.
Lemma application_forms G p d n fn x l g h (M:derives G(model_at(pars p)))
 (row:derives G(entry(pars p)d n (binary TApp fn x) l g h)):derives G(forms p fn).
Proof.
 eapply (invert G (pars p) d n (binary TApp fn x) l g h _ M row).
 intros K f move k z box ed en et el eg eh checks kids;rewrite forms_ren;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct k as [[]|[]|v];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose (name:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et).
 assert (md:derives K(model_at(pars(ren f p)))).
 { pose proof(move _ M)as m;unfold model_at,pars in *;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in m;exact m. }
 eapply positive_forms;[exact md| |exact (and_left _ _ _ checks)].
 eapply ArithmeticFactTransport.transport;[|exact (fst kids)];
   repeat first[split|exact tt|apply eq_reflexivity|exact name].
Qed.
Definition inherited_operand cb (w:fs) bit :=
 And (picked cb (w 1) (w 5)) (And (head bit (w 2)) (And (Eq (w 7) (w 2)) (Eq (w 8) (w 3)))).
Definition remaining p cb (w:fs) :=
 Or (And (head true (w 7)) (inherited_operand cb w true))
    (And (head false (w 7)) (And (Not (inert p (w 7)))
     (And (Not (normal p (w 0) (w 7) (w 8))) (Or (head false (w 5)) (inherited_operand cb w false))))).
Section Operator.
Context {G p cb P s r old d w} (op:cell G p cb P s r old d w).
Local Abbreviation before i j := (key p (Succ(w 0)) (w 5) (w 6) i j).
Local Abbreviation after i j := (key p (w 0) (w 7) (w 8) i j).
Lemma kept_lambda_for i j (lam:derives G(head true(w 5)))(prior:derives G(before i j)):derives G(after i j).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyOperatorView.retained G grant _ _ _ _ _ _ _ _ i j op lam);[|exact prior].
 eapply ArithmeticFusedOccurrenceCopyRigid.body_lambda;[exact(ArithmeticFusedOccurrenceCopyOperatorView.tables _ _ _ _ _ _ _ _ _ op)|
 exact(ArithmeticFusedOccurrenceCopyOperatorView.copy _ _ _ _ _ _ _ _ _ op)|exact lam].
Qed.
Lemma neutral_normal_for i j (nf:derives G(normal p (w 0)(w 7)(w 8)))(neutral:derives G(Not(head true(w 7)))):
 derives G(after i j).
Proof.
 pose(row:=ArithmeticFusedOccurrenceCopyOperatorView.current _ _ _ _ _ _ _ _ _ op).
 pose(bound:=fun k=>ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ k row).
 eapply ArithmeticFusedOccurrenceCopyShiftQuery.source;[exact(bound 1)|exact(bound 2)|exact(bound 3)|].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply or_left,or_right,and_intro;[apply eq_reflexivity|exact nf]|exact neutral].
Qed.
Lemma kept_spine_for i j c
 (pref : derives G (ArithmeticFusedOccurrenceCopySpinePrefix.prefix (ArithmeticFusedOccurrenceCopySpineDemand.carrier p)
                       (unary TVar c) (w 5)))
 (room : derives G (Le (unary TVar c) (ArithmeticFusedOccurrenceCopySpineDemand.carrier p)))
 (kept : derives G (Not (ArithmeticOccurrenceVariableAction.num cb c (w 1)))) : derives G (after i j).
Proof.
 pose (src:=ArithmeticFusedOccurrenceCopyOperatorView.previous _ _ _ _ _ _ _ _ _ op).
 pose (dst:=ArithmeticFusedOccurrenceCopyOperatorView.current _ _ _ _ _ _ _ _ _ op).
 pose (tbl:=ArithmeticFusedOccurrenceCopyOperatorView.tables _ _ _ _ _ _ _ _ _ op).
 pose (cp:=ArithmeticFusedOccurrenceCopyOperatorView.copy _ _ _ _ _ _ _ _ _ op).
 pose (old_room:=transitive G _ _ _ (ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ 2 src) (ArithmeticLiftedPassRows.rank_room G p)).
 pose (new_room:=transitive G _ _ _ (ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ 2 dst) (ArithmeticLiftedPassRows.rank_room G p)).
 pose (options:=ArithmeticFusedOccurrenceCopySpinePrefixOperators.classify G _ (cb 0) (cb 1) (w 1) (w 2) c (w 5) (w 7)
   (and_left _ _ _ tbl) pref room old_room new_room (and_left _ _ _ cp)).
 eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[exact dst|].
 eapply or_elim;[exact options|apply here|apply false_elim;eapply imp_elim;[apply under;exact kept|eapply and_left;apply here]].
Qed.

Lemma picked_inert_for i j (hit:derives G(picked cb(w 1)(w 5)))(arg:derives G(inert p(r 6))) : derives G(after i j).
Proof. exact (ArithmeticFusedOccurrenceCopySpineGenerated.selected G raw p cb P s r old d w i j op hit arg). Qed.

End Operator.
Section Miss.
Context {G p cb P s r old d w} (op:cell G p cb P s r old d w).
Local Abbreviation before i j := (key p (Succ(w 0)) (w 5) (w 6) i j).
Local Abbreviation after i j := (key p (w 0) (w 7) (w 8) i j).
Lemma missed_for i j (forms0:derives G(forms p(w 7)))(prior:derives G(before i j))(no:derives G(Not(after i j))):
 derives G(remaining p cb w).
Proof.
 pose(tbl:=ArithmeticFusedOccurrenceCopyOperatorView.tables _ _ _ _ _ _ _ _ _ op).
 pose(cp:=ArithmeticFusedOccurrenceCopyOperatorView.copy _ _ _ _ _ _ _ _ _ op).
 pose(dst:=ArithmeticFusedOccurrenceCopyOperatorView.current _ _ _ _ _ _ _ _ _ op).
 assert (ni:derives G(Not(inert p(w 7)))).
 { apply imp_intro;eapply imp_elim;[apply under;exact no|eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[apply under;exact dst|apply here]]. }
 eapply or_elim;[exact(classical G(head true(w 7)))| |].
 - apply or_left,and_intro;[apply here|].
   eapply or_elim;[eapply (ArithmeticFusedOccurrenceCopyOperatorCases.at_lambda _ grant p cb P s r old d w i j);
     [eapply subcell;exact op|apply here|apply under;exact prior]|apply false_elim;eapply imp_elim;[do 2 apply under;exact no|apply here]|apply here].
 - assert (app:derives (Not(head true(w 7))::G) (head false(w 7))).
   { eapply or_elim;[apply under;exact forms0|apply false_elim;eapply imp_elim;[apply under,here|apply here]|].
     eapply or_elim;[apply here|apply false_elim;eapply imp_elim;[do 3 apply under;exact ni|apply here]|apply here]. }
   apply or_right,and_intro;[exact app|apply and_intro;[apply under;exact ni|apply and_intro]].
   + apply imp_intro;eapply imp_elim;[do 2 apply under;exact no|].
     eapply neutral_normal_for;[do 2 eapply subcell;exact op|apply here|apply under,here].
   + exact (ArithmeticFusedOccurrenceCopyChoice.both_shapes _ false cb (w 1)(w 2)(w 3)(w 5)(w 6)(w 7)(w 8)
             (under _ _ _ tbl) (under _ _ _ cp) app).
Qed.
End Miss.
Local Abbreviation fields := ArithmeticFusedOccurrenceCopyOperatorCases.fields.
Local Abbreviation addr := ArithmeticFusedOccurrenceCopyRootedLayer.at_site.
Local Abbreviation location := ArithmeticFusedOccurrenceCopyActiveLayer.location.

(** The outstanding callback ranges only over the physical locations of
    the receiver's operator interface, with their actual two roots and address. *)
Definition demands_for G p cb P s r Z basis := forall v z f x j i fl xl cap fg fh xg xh k y l g a,
 location G Q p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g ->
 derives G(addr Z p basis a k false v f x j i fl xl z) ->
 derives G(Imp (key p(Succ(z 1))f fl xg j)
               (Imp (remaining p cb (fields z k y l g f fl cap fg fh v))
                    (key p(z 1)(z 2)(z 4)xg j))).
Theorem operators_for G p cb P s r old d Z basis
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r P) (M:derives G(ArithmeticOccurrenceCopyDescent.models cb))
 (pay:demands_for G p cb P s r Z basis) : ArithmeticFusedOccurrenceCopyRootedLayer.operators G grant p cb P s r Z basis.
Proof.
 intros v z f x j i fl xl cap fg fh xg xh k y l g a loc pos.
 pose(w:=fields z k y l g f fl cap fg fh v).
 pose(op:=ArithmeticFusedOccurrenceCopyOperatorCases.from_application G grant p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g F M loc).
 pose proof loc as snapshot;destruct snapshot as [row _ _ _ _ _ _ _].
 pose(model:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F))).
 assert (forms0:derives G(forms p(z 2))) by (eapply application_forms;[exact model|destruct v;exact row]).
 pose(due:=pay v z f x j i fl xl cap fg fh xg xh k y l g a loc pos).
 apply imp_intro;eapply or_elim;[apply classical with(A:=key p(z 1)(z 2)(z 4)xg j)|apply here|].
 eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact due|apply under,here]|].
 pose(op1:=subcell G p cb P s r old d w (key p(Succ(z 1))f fl xg j) op).
 pose(op2:=subcell _ p cb P s r old d w (Not(key p(z 1)(z 2)(z 4)xg j)) op1).
 eapply (missed_for op2 xg j);[do 2 apply under;exact forms0|apply under,here|apply here].
Qed.
Definition neutral_application p (w:fs) :=
 And (head false(w 7)) (And (Not(inert p(w 7))) (Not(normal p(w 0)(w 7)(w 8)))).
Definition captured p cb (w:fs) :=
 Or (And (head true(w 7)) (inherited_operand cb w true))
    (And (neutral_application p w) (inherited_operand cb w false)).
Definition retained p (w:fs) := And (neutral_application p w) (head false(w 5)).
Local Lemma partition G p cb w (open0:derives G(remaining p cb w)):
 derives G(Or(captured p cb w)(retained p w)).
Proof.
 eapply or_elim;[exact open0|apply or_left,or_left,here|].
 match goal with |- derives (?H::?K) _ => pose(data0:=here K H) end.
 pose(cases:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data0))).
 match type of cases with derives ?J _=>assert(neut:derives J (neutral_application p w)) end.
 { apply and_intro;[exact(and_left _ _ _ data0)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ data0))|
   exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data0)))]]. }
 eapply or_elim;[exact cases|apply or_right,and_intro;[apply under;exact neut|apply here]|
 apply or_left,or_right,and_intro;[apply under;exact neut|apply here]].
Qed.
Local Lemma from_capture G p cb P s r old d w i j (op:cell G p cb P s r old d w)
 (cap:derives G(captured p cb w))(rhs:derives G(key p(s 1)(r 6)(r 7)i j)):
 derives G(key p(w 0)(w 7)(w 8)i j).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyOperatorCases.selected_operand G grant p cb P s r old d w i j op);[|exact rhs].
 eapply or_elim;[exact cap|eapply and_left;eapply and_right;apply here|eapply and_left;eapply and_right;apply here].
Qed.
Definition charges_for G p cb P s r Z basis := forall v z f x j i fl xl cap fg fh xg xh k y l g a,
 location G Q p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g ->
 derives G(addr Z p basis a k false v f x j i fl xl z) ->
 let w:=fields z k y l g f fl cap fg fh v in
 let before:=key p(Succ(z 1))f fl xg j in
 (derives G(Imp before (Imp(captured p cb w)(key p(s 1)(s 3)(s 5)xg j))) *
  derives G(Imp before (Imp(retained p w)(key p(z 1)(z 2)(z 4)xg j))))%type.
Definition operand_step_for G (p s r:fs) := forall i j, derives G(Le i(rank p)) -> derives G(Le j(rank p)) ->
 derives G(Imp(key p(s 1)(s 3)(s 5)i j)(key p(s 1)(r 6)(r 7)i j)).
Lemma charge_demands_for G p cb P s r old d Z basis
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r P)(M:derives G(ArithmeticOccurrenceCopyDescent.models cb))
 (operand:operand_step_for G p s r)(buy:charges_for G p cb P s r Z basis):demands_for G p cb P s r Z basis.
Proof.
 intros v z f x j i fl xl cap fg fh xg xh k y l g a loc pos.
 pose(w:=fields z k y l g f fl cap fg fh v).
 pose(op:=ArithmeticFusedOccurrenceCopyOperatorCases.from_application G grant p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g F M loc).
 pose proof loc as facts;destruct facts as [root _ _ _ right _ _ actual].
 pose(bi:=ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 4 (and_left _ _ _ right)).
 assert(bj:derives G(Le j(rank p))).
 { pose(grade0:=ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 4 root).
   destruct v;eapply left_equality;[apply symmetry;eapply and_left;eapply ArithmeticOccurrenceCopyDescent.application;[exact M|exact actual]|exact grade0|
     apply symmetry;eapply and_left;eapply ArithmeticOccurrenceCopyDescent.application;[exact M|exact actual]|exact grade0]. }
 pose(forward:=operand xg j bi bj).
 destruct(buy v z f x j i fl xl cap fg fh xg xh k y l g a loc pos)as [arg keep].
 pose(b:=key p(Succ(z 1))f fl xg j);pose(rem0:=remaining p cb w);pose(act:=captured p cb w).
 apply imp_intro,imp_intro.
 eapply or_elim;[apply partition,here| |].
 - pose(op1:=subcell G p cb P s r old d w b op).
   pose(op2:=subcell _ p cb P s r old d w rem0 op1);pose(op3:=subcell _ p cb P s r old d w act op2).
   eapply (from_capture _ _ _ _ _ _ _ _ _ xg j op3);[apply here|].
   eapply imp_elim;[do 3 apply under;exact forward|].
   eapply imp_elim;[eapply imp_elim;[do 3 apply under;exact arg|do 2 apply under;apply here]|apply here].
 - eapply imp_elim;[eapply imp_elim;[do 3 apply under;exact keep|do 2 apply under;apply here]|apply here].
Qed.
End Queries.
Definition kept_lambda := @kept_lambda_for ArithmeticFusedSelectedOperandLookup.motive.
Arguments kept_lambda {G p cb P s r old d w} op.
Definition neutral_normal := @neutral_normal_for ArithmeticFusedSelectedOperandLookup.motive.
Arguments neutral_normal {G p cb P s r old d w} op.
Definition kept_spine := @kept_spine_for ArithmeticFusedSelectedOperandLookup.motive.
Arguments kept_spine {G p cb P s r old d w} op.
Definition picked_inert := @picked_inert_for ArithmeticFusedSelectedOperandLookup.motive.
Arguments picked_inert {G p cb P s r old d w} op.
Definition missed := @missed_for ArithmeticFusedSelectedOperandLookup.motive.
Arguments missed {G p cb P s r old d w} op.
Definition demands := @demands_for ArithmeticFusedSelectedOperandLookup.motive.
Definition operators := @operators_for ArithmeticFusedSelectedOperandLookup.motive.
Definition charges := @charges_for ArithmeticFusedSelectedOperandLookup.motive.
Definition operand_step := @operand_step_for ArithmeticFusedSelectedOperandLookup.motive.
Definition charge_demands := @charge_demands_for ArithmeticFusedSelectedOperandLookup.motive.
End ArithmeticDevelopedClassifierOperators.
Print Assumptions ArithmeticDevelopedClassifierOperators.application_forms.
Print Assumptions ArithmeticDevelopedClassifierOperators.kept_lambda.
Print Assumptions ArithmeticDevelopedClassifierOperators.kept_spine.
Print Assumptions ArithmeticDevelopedClassifierOperators.picked_inert.
Print Assumptions ArithmeticDevelopedClassifierOperators.operators.
Print Assumptions ArithmeticDevelopedClassifierOperators.charge_demands.
