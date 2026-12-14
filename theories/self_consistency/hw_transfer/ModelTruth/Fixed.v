(** A single bounded numerical check shared by every standard prefix. The
    listed index relation is an input field, so its faithfulness is separate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language Certificates GroundLogic.
From Uniform Require Validation.
From Fragments Require CodedFragments.
From ModelData Require Lookup.
From ModelPacking Require Reflection.
From ModelTruth Require Assignment Table Read.
Import FirstOrder FunctionalSyntax.

Definition test := within 6 (V 0) (within 7 (V 1)
 (Arr (row (V 3) (V 4) (V 6) (V 7)) (within 8 (V 2) (row (V 3) (V 5) (V 7) (V 8))))).
Definition bounded : Reflection.bounded test.
Proof.
 unfold test, row, factor, index. repeat first [apply Reflection.b_all|apply Reflection.b_ex|
 apply Reflection.b_arr|apply Reflection.b_eq|discriminate].
Defined.
Definition fields {X} (base score formulas assignments period indices truths : X) i :=
 match i with 0=>score|1=>formulas|2=>assignments|3=>period|4=>indices|5=>truths|_=>base end.
Definition seed k := fields 0 k (Table.window k) (Table.window k) (Table.period k) (Table.axioms k) (Table.truths k).
Definition predicate {n} (s f a c ix tr : term n) := fm (fields zero s f a c ix tr) test.

Lemma real k : Validation.holds (seed k) test.
Proof.
 apply (proj2 (Reflection.all_eval _ 6 0 _ ltac:(discriminate))).
 intros i I;apply (proj2 (Reflection.all_eval _ 7 1 _ ltac:(discriminate))).
 intros j J;cbn [Validation.holds]. intro ix.
 apply (proj2 (Reflection.all_eval _ 8 2 _ ltac:(discriminate))). intros e E.
 apply Validation.row_iff in ix; try discriminate; try solve [intros;reflexivity].
 apply Validation.row_iff; try discriminate; try solve [intros;reflexivity].
 change (Validation.entry (Table.period k) (Table.axioms k) i j) in ix.
 change (Validation.entry (Table.period k) (Table.truths k) j e).
 change (i<=k) in I. change(j<=Table.window k) in J. change(e<=Table.window k) in E.
 pose proof (Table.ceiling (Table.window k)) as cap.
 assert (fi:i<Table.Data.size(Table.window k)) by (unfold Table.window in *;lia).
 apply (proj1 (Table.Data.read _ Table.accepted i j fi ltac:(lia))) in ix.
 apply (proj2 (Table.Data.read (Table.window k) (Table.truth k) j e ltac:(lia) ltac:(lia))).
 unfold Table.accepted in ix. destruct(CodedFragments.axiom_at i) as [p|] eqn:ax; [|discriminate].
 apply Nat.eqb_eq in ix;subst j. apply Table.actual.
 exact(CodedFragments.prefix_valid k i p I ax (Assignment.get k e)).
Qed.
Theorem ground k : proves (seed k) test.
Proof. exact (proj1 (Reflection.ground test bounded _) (real k)). Qed.

Theorem read {n} G (s f a c ix tr i j e:term n) :
 derives G (predicate s f a c ix tr) -> derives G (less_equal i s) ->
 derives G (less_equal j f) -> derives G (less_equal e a) ->
 derives G (Lookup.row c ix i j) -> derives G (Lookup.row c tr j e).
Proof.
 intros P I J E listed. unfold predicate,test,within in P.
 pose (v:=fields (@zero n) s f a c ix tr).
 pose (look:=row(V 3)(V 5)(V 7)(V 8)).
 pose (listed_row:=row(V 3)(V 4)(V 6)(V 7)).
 pose (tail:=Arr listed_row (within 8 (V 2) look)).
 pose (at_i:=all_read G v 6 (Arr(Le(V 6)(V 0))(within 7 (V 1) tail)) i P).
 pose (at_j:=all_read G (set v 6 i) 7 (Arr(Le(V 7)(V 1))tail) j (implication_elim _ _ _ _ at_i I)).
 pose (line:=implication_elim _ _ _ _ at_j J).
 assert (view : forall A B X Y, forall (env:nat->term n) c b i j,
   env A=c -> env B=b -> env X=i -> env Y=j ->
   A<>10 -> B<>10 -> X<>10 -> Y<>10 ->
   fm env (row (V A)(V B)(V X)(V Y))=Lookup.row c b i j).
 { intros A B X Y env cc bb ii jj a0 b0 x0 y0 ca cb cx cy.
   unfold Lookup.row,Lookup.template,row,witness,factor,index;cbn [fm tm].
   unfold up,set;rewrite !(proj2(Nat.eqb_neq _ _) ca), !(proj2(Nat.eqb_neq _ _) cb),
     !(proj2(Nat.eqb_neq _ _) cx), !(proj2(Nat.eqb_neq _ _) cy).
   now rewrite a0,b0,x0,y0. }
 assert (left : derives G (fm (set (set v 6 i) 7 j) listed_row)).
 { unfold listed_row. rewrite (view 3 4 6 7 _ c ix i j); try reflexivity; try discriminate. exact listed. }
 pose (all:=implication_elim _ _ _ _ line left).
 pose proof (implication_elim _ _ _ _ (all_read G _ 8 (Arr(Le(V 8)(V 2))look) e all) E) as bit.
 change (derives G (fm (set(set(set v 6 i)7 j)8 e) look)) in bit.
 unfold look in bit; rewrite (view 3 5 7 8 _ c tr j e) in bit; try reflexivity;try discriminate;exact bit.
Qed.
Print Assumptions ground.
Print Assumptions read.
