(** On the open original law take a={empty}, b=empty. Prove each side
    positively, selecting z=empty under the actual Hw existential. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Theories.
From Uniform Require Selector.
From UniformEmpty Require Carrier.
From UniformLogic Require Branch.
From UniformTest Require Order Ordinal.
From HierarchyTest Require Graphs Language Names Controls.
Import ListNotations FirstOrder FunctionalSyntax Language.

Definition left := Theories.mem (H.Var 1) (Theories.vh (H.Var 0)).
Definition right := H.Ex (H.And (Theories.mem (H.Var 0) (H.Var 1))
 (Theories.subset (H.Var 2) (Theories.vh (H.Var 0)))).
Lemma source_shape : Theories.hierarchy_formula (H.Var 0) (H.Var 1)=H.Iff left right.
Proof. reflexivity. Qed.

Local Abbreviation point i := (L.N i,L.N i).
Local Definition finite i := match i with O=>point 1|_=>point 0 end.
Local Definition terms i := match i with O=>Controls.name 1|_=>Controls.name 0 end.
Local Definition atom {n} G : @derives n G (Graphs.member zero zero (numeral 1)(numeral 1)).
Proof.
 apply conjunction_intro;[apply (Order.named_member _ _ 0 1);[apply equality_refl|lia]|
 apply disjunction_left,equality_refl].
Qed.

Theorem stopped {n} G (g b:term n) (boundary:derives G(Selector.boundary g)) (cap:derives G(Selector.level g b)):
 derives G (conjunction (read (Carrier.segment b) L.empty (translate 0 finite left))
                        (read (Carrier.segment b) L.empty (translate 0 finite right))).
Proof.
 set(c:=Carrier.segment b). apply conjunction_intro;[apply atom|apply implication_intro].
 set (body:=andp (entry (L.V 0)(L.V 1)(L.N 1)(L.N 1))
   (all 2(all 3(arrow(accepts(L.V 2)(L.V 3))
    (arrow(entry(L.V 2)(L.V 3)(L.N 0)(L.N 0))(entry(L.V 2)(L.V 3)(L.V 1)(L.V 1))))))).
 set (allz:=all 0(all 1(arrow(accepts(L.V 0)(L.V 1))(notp body)))).
 change (derives (read c L.empty allz::G) falsity).
 pose proof (all_at _ c L.empty 0 _ zero (Branch.here G (read c L.empty allz))) as one.
 pose proof (all_at _ c _ 1 _ zero one) as two.
 assert (valid:derives G (Graphs.admitted c zero zero)) by
   (exact (Controls.finite_ranks G g b 0 boundary cap)).
 eapply implication_elim;[exact (implication_elim _ _ _ _ two (Branch.under _ _ _ valid))|].
 apply Ordinal.both;[apply atom|].
 apply universal_intro,universal_intro,implication_intro,implication_intro,Branch.here.
Qed.

Theorem continuing :
@derives 0 [] (conjunction (read Carrier.cut L.empty (Names.translate_term_model 0 terms left))
                         (read Carrier.cut L.empty (Names.translate_term_model 0 terms right))).
Proof.
 assert (positive:forall n G,@derives n G
   (read Carrier.cut L.empty (Names.named_edge (Controls.name 0)(Names.application (Controls.name 1))))).
 { intros. apply conjunction_intro;[apply atom|apply disjunction_left;exact (theory _ _ _ (ax_neq 1 0 ltac:(lia)))]. }
 apply conjunction_intro;[apply positive|apply implication_intro].
 set (z:=Names.fresh 0). set (w:=Names.fresh 3).
 set (body:=andp (Names.named_edge z (Controls.name 1))
   (Names.all_names 3 (arrow(Names.named_edge w (Controls.name 0))(Names.named_edge w (Names.application z))))).
 set (allz:=Names.all_names 0 (notp body)).
 change (@derives 0 [read Carrier.cut L.empty allz] falsity).
 pose proof (all_at _ Carrier.cut L.empty 0 _ zero (Branch.here [] (read Carrier.cut (@L.empty 0) allz))) as one.
 pose proof (all_at _ Carrier.cut _ 1 _ zero one) as two.
 pose proof (all_at _ Carrier.cut _ 2 _ zero two) as three.
 eapply implication_elim;[exact(implication_elim _ _ _ _ three (Branch.under _ _ _ (Controls.term_names 0)))|].
 apply Ordinal.both.
 - apply conjunction_intro;[apply atom|apply disjunction_right,conjunction_intro;apply implication_intro;apply atom].
 - apply universal_intro,universal_intro,universal_intro,implication_intro,implication_intro.
   apply conjunction_intro;[eapply conjunction_left;apply Branch.here|
      apply disjunction_left;exact (theory _ _ _ (ax_neq 1 0 ltac:(lia)))].
Qed.
Print Assumptions source_shape.
Print Assumptions stopped.
Print Assumptions continuing.
