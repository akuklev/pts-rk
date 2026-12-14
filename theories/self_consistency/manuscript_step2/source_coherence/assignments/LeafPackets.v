(** The changed-context variable leaves return the same pair of outputs as
    source comparison: numerical equality of full tags and a paid semantic
    classifier packet for independently selected erasures. *)
From Stdlib Require Import List.
From ManuscriptSourceAssignments Require LookupCut.
From ManuscriptUntaggedEquality Require Sites StagePacket Occurrence OccurrenceRows ReflexiveStep StagePrices.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSubstitutionVariableValues
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row Q R op xs := (fact R (Succ Q) op xs).
Local Abbreviation var := (unary TVar).
Local Abbreviation ext := (binary GExtend).
Section Branch.
Variables (G:list formula) (env:nat->term) (Q O W R z n D A :term).
Let e := Occurrence.sites env.
Let price := ArithmeticTermTowerBounds.iterate StagePrices.storage z.
Context (raw:derives G(model Q O(Succ Q))) (dst:derives G(model W R(Succ W)))
 (tables:derives G(Sites.tables e)) (rw:derives G(Le(e 2)z)) (rc:derives G(Le(e 3)z)) (sw:derives G(Le(e 4)z)).

Lemma equal_types l r (equal:derives G(Eq l r)) : derives G(StagePacket.packet e price n l r).
Proof.
 exact (OccurrenceRows.endpoints G env price n r r n l r (eq_reflexivity _ _) (symmetry _ _ _ equal)
   (eq_reflexivity _ _) (ReflexiveStep.reflexive G e z n r tables rw rc sw)).
Qed.

Theorem top a h u tag new_tag l (lk:derives G(row Q O Lookup[ext D A;Zero;h]))
 (ix:derives G(row W R Natural[a;Zero])) (cut:derives G(row W R Substitute[Zero;u;h;l]))
 (tag_cut:derives G(row W R Substitute[Zero;tag;var a;new_tag])) :
 derives G(And(Eq new_tag tag)(StagePacket.packet e price n l A)).
Proof.
 apply and_intro; [exact (ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ dst ix tag_cut)|].
 apply equal_types; exact (LookupCut.newest _ _ _ _ _ _ _ _ _ _ raw dst lk cut).
Qed.

Theorem older a b i h t u tag new_tag l
 (left:derives G(row Q O Lookup[ext D A;Succ i;h])) (right:derives G(row Q O Lookup[D;i;t]))
 (la:derives G(row W R Natural[a;Succ i])) (rb:derives G(row W R Natural[b;i]))
 (cut:derives G(row W R Substitute[Zero;u;h;l]))
 (tag_cut:derives G(row W R Substitute[Zero;tag;var a;new_tag])) :
 derives G(And(Eq new_tag(var b))(StagePacket.packet e price n l t)).
Proof.
 apply and_intro; [exact (ArithmeticSubstitutionVariableValues.above_value _ _ _ _ _ _ _ _ _ dst la rb (zero _ _) tag_cut)|].
 apply equal_types; exact (LookupCut.older _ _ _ _ _ _ _ _ _ _ _ _ raw dst left right cut).
Qed.
End Branch.
Print Assumptions top.
Print Assumptions older.
