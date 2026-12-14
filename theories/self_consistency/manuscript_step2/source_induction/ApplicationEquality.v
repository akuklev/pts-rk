(** Rule 14 of the original checker. The two slots contain the actual
    operator and argument equalities. The packet is written on the parent c. *)
From SourceInduction Require Export ApplicationEqualityTransport.
From CutTransform Require Import Projected.
From CutLocal Require CutProjection.
From LocalLookup Require AppGuards.
From TreePilot Require Complete.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi := (binary TPi).
Local Abbreviation mem Q P := (Projected.member P (Succ Q)).
Local Abbreviation tree Q R c j := (fact R (Succ Q) Tree [c;j]).
Lemma physical14 G Q R P c z out (m:derives G(model Q R(Succ Q)))(p:derives G(Projected.model Q R P))
 (src:derives G(tree Q R c (parent14 z))) (gd:derives G(guards14 Q R z))
 (op:derives G(decoded Q R (z 0)(z 1)(z 6)(z 7)(pi (z 4)(z 5))))
 (arg:derives G(decoded Q R (z 0)(z 1)(z 8)(z 9)(z 4)))
 (signed:derives G(mem Q P (ej (z 0)(z 1)(z 8)(z 9)(z 4))))
 (cost:derives G(Le(it 795 Q)out)):derives G(completed out c (parent14 z)).
Proof.
 eapply (with_rows _ _ _ _ _ _ _ _ _ op);intros J f mf g reg l r oper;rewrite completed_ren.
 pose proof(mf _ arg)as a;rewrite decoded_ren in a.
 eapply (with_rows _ _ _ _ _ _ _ _ _ a);intros K h mh ag ar x y args;rewrite completed_ren.
 pose (v:=action h (action f z)).
 moved mf m m1. moved mh m1 sm. moved mf src r1. moved mh r1 root. moved mf cost b1. moved mh b1 budget.
 pose proof(mf _ p)as p1;rewrite Complete.projected_ren in p1. pose proof(mh _ p1)as pp;rewrite Complete.projected_ren in pp.
 pose proof(mf _ signed)as e1;rewrite Complete.member_ren in e1. pose proof(mh _ e1)as edge;rewrite Complete.member_ren in edge.
 pose proof(mf _ gd)as gd1;rewrite guards14_ren in gd1. pose proof(mh _ gd1)as guards;rewrite guards14_ren in guards.
 moved mh (and_left _ _ _ oper) fn. moved mh (and_left _ _ _(and_right _ _ _ oper)) fn'.
 moved mh (and_right _ _ _(and_right _ _ _ oper)) formed.
 pose(project:=fun c j=>CutProjection.project _ _ _ _ c j sm pp).
 eapply (with_formation14 _ _ _ _ _ v (rn h g));[exact sm|exact pp|exact root| |exact budget].
 apply and_intro;[exact guards|]. unfold labels14;cbn [ArithmeticClauseInvariant.formulas map].
 apply and_intro;[exact(project _ _ fn)|apply and_intro;[exact(project _ _ fn')|]].
 apply and_intro;[exact(project _ _ (and_left _ _ _ args))|apply and_intro;[exact(project _ _ (and_left _ _ _(and_right _ _ _ args)))|]].
 apply and_intro;[exact edge|apply and_intro;[exact(project _ _ formed)|apply eq_reflexivity]].
Qed.
Definition application_equality_shape := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts)))))))))))))).
Theorem application_equality_builder k (enough:795<=k):builder k original _ application_equality_shape.
Proof.
 open_rule application_equality_shape.
 pick_at f fits kids application_equality_shape 0 op. pick_at f fits kids application_equality_shape 1 arg.
 local_guards ArithmeticCheckerRules.rule_application_equality raw f V R data.
 pose(z:=fun i=>Var(f i)).
 assert(gd:derives G(guards14 (rn f V)(rn f R)z)).
 { unfold guards14,site14,AppGuards.packet;cbn [ArithmeticClauseInvariant.formulas];apply and_intro;
    [do 7 (apply and_intro;[pull data|]);apply eq_reflexivity|apply and_intro;pull data]. }
 eapply (with_pair14 G q);intros J h S N mv dst pt;rewrite completed_ren.
 moved mv M sm. moved mv fits inc. moved mv root src. moved mv budget bill.
 pose proof(mv _ gd)as g;rewrite guards14_ren in g.
 pose(v:=action h z). eapply (physical14 _ _ S N _ v);[exact dst|exact pt| | | | | |].
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc sm dst src).
 - exact(copy_guards14 _ _ _ _ _ _ sm dst inc g).
 - read_moved true mv op.
 - read_moved true mv arg.
 - pose proof(mv _ arg)as s;rewrite pick_ren in s. eapply project_pick;[apply reflexive|exact dst|exact pt|exact s].
 - eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact enough|exact bill].
Qed.
Print Assumptions physical14.
Print Assumptions application_equality_builder.
