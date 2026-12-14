(** Reconstitute the actual domain and family formations of the selected
    product, including both decoded grades, under the original root horizon. *)
From Stdlib Require Import List.
From ManuscriptTaggedProduct Require Parts Occurrence.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptArithmeticElaboration Require LeafOccurrence.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules Storage SubjectTags TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).

Lemma formed G W R H d C t rank c x m g
 (raw:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (tree:derives G(row W R Tree[c;tj d C t(unary TSort rank)]))
 (number:derives G(row W R Natural[rank;g]))
 (tag:derives G(SubjectTags.row(Storage.ceiling W)H c x m)):
 derives G(Faithful.formed W R H d C t rank c x m g).
Proof.
 apply and_intro;[exact tree|apply and_intro;[exact number|]].
 eapply TagPackets.open_packet;[exact(TagInduction.typing _ _ _ _ _ _ _ _ _ raw tags tree)|].
 intros J f mv y l saved. rewrite TagPackets.formula_ren.
 pose proof(mv _ tags)as M;rewrite TagInductionRules.model_ren in M.
 pose proof(mv _ tag)as selected;unfold SubjectTags.row in selected;rewrite fact_rename in selected;cbn [map]in selected.
 pose(ok:=LeafOccurrence.formula_of _ _ _ _ _ _ saved).
 pose(eq:=TaggerFunction.unique _ _ _ _ _ _ _ _ M(and_left _ _ _ ok)selected).
 pose(aligned:=LeafOccurrence.at_subject _ _ _ _ _ _ _ (and_left _ _ _ eq)ok).
 pose(transport:=eq_subst J l(rename_term f m)(TagPackets.ready_formula(shift_term(rename_term f W))
  (shift_term(rename_term f H))(shift_term(rename_term f c))(shift_term(rename_term f x))(Var 0))).
 unfold inst in transport;rewrite !TagPackets.formula_sub,!ArithmeticEquality.instantiate_shift_term in transport.
 exact(transport(and_right _ _ _ eq)aligned).
Qed.

Section Product.
Context G (e:env) H d C A B F l c (w:env)
 (world:Agreement.trace G e H)
 (fields:derives G(Parts.data(Occurrence.frame(e 0)(e 1)H d C A B F l c)w))
 (in_source:derives G(Le c(e 8))).
Local Ltac field := let t:=type of fields in
 let rec pick h:= first[exact h|exact(and_left _ _ _ h)| let h':=constr:(and_right _ _ _ h)in pick h']in
 unfold Parts.data in fields;cbn [ArithmeticClauseInvariant.formulas]in fields;pick fields.
Let entry:=Agreement.entry _ _ _ world.
Let models:=and_left _ _ _(and_right _ _ _ entry).
Let raw:=Resources.original _ _ models.
Let tagger:=Agreement.tagger _ _ _ world.
Lemma select_child d0 C0 t0 rank key x m g
 (tr:derives G(row(e 0)(e 1)Tree[key;tj d0 C0 t0(unary TSort rank)]))
 (num:derives G(row(e 0)(e 1)Natural[rank;g]))
 (tags:derives G(SubjectTags.row(Storage.ceiling(e 0))H key x m))
 (strict:derives G(Le(Succ key)c)):
 FormationChoice.selected G e H d0 C0 t0 x g.
Proof.
 refine(FormationChoice.Select _ _ _ _ _ _ _ _ key rank m key
  (formed _ _ _ _ _ _ _ _ _ _ _ _ raw tagger tr num tags)
  (Original.from_tree _ _ _ _ _ _ _ raw(Resources.depth _ _ models) _ tr)
  (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)in_source)).
 let rec pick h:=first[exact h|let r:=constr:(and_right _ _ _ h)in pick r]in pick entry.
Qed.
Theorem domain:FormationChoice.selected G e H d C A(w 8)(w 4).
Proof. apply(select_child d C A(w 2)(w 6)(w 8)(w 9)(w 4));field. Qed.
Theorem family:FormationChoice.selected G e H(w 0)(binary GExtend C A)B(w 10)(w 5).
Proof. apply(select_child (w 0)(binary GExtend C A)B(w 3)(w 7)(w 10)(w 11)(w 5));field. Qed.
End Product.
Print Assumptions domain.
Print Assumptions family.
