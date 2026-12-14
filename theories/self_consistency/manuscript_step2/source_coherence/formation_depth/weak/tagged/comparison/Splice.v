(** Read the destination key, height and wire from the same replay result.
    Charge its measured height to the literal extending declaration. *)
From Stdlib Require Import List.
From ManuscriptShiftComparison Require Independent Fee.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationGraph Require CutState.
From ManuscriptFormationHeight Require Depth.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Step.
From ManuscriptLookupFull Require Rows Carry.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticDigitBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation sort := (unary TSort).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.

Lemma previous G a c : le G c(Step.parent a c).
Proof. exact(transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(Succ c)c)
 (Step.height G a c c (fun _=>c) eq_refl eq_refl(reflexive _ _))). Qed.

Theorem at_parent G t tags (b a:env) q R H K c X Y u p h x l p' h' y l' left i right j
 (target:=tj(a 3)(ext(a 1)(a 4))Y(sort u))(parent:=Step.parent a c)
 (tr:Agreement.trace G t tags)
 (old_raw:derives G(raw q R))(old_depth:derives G(Depth.model(Schedule.depth q)H))
 (before:derives G(Carry.fixed q R H K(tj(a 0)(a 1)X(sort u))c p h x l))
 (old_num:derives G(row q R Natural[a 0;a 2]))(next:derives G(row q R Natural[a 3;Succ(a 2)]))
 (dst:derives G(raw(b 5)(b 6)))(dim:derives G(Depth.model(b 3)(b 4)))(tagger:derives G(Rows.tags(b 5)(b 22)))
 (graph:derives G(ArithmeticOffsetShiftProgram.model(b 23)(b 6)(Succ(b 5))(b 24)(Succ(b 23))))
 (stored:derives G(CutState.stored b target p' h'))
 (paid:le G h'(Site.height(Physical.layout a c X(sort u)p h)))
 (ready:derives G(TagPackets.ready_formula(b 5)(b 22)p' y l'))
 (offset:derives G(ArithmeticOffsetShiftProgram.fact(b 24)(Succ(b 23)) Zero(Succ Zero)x y))
 (seed:le G q(b 5))(old_dim:le G(Schedule.depth q)(t 18))
 (raw_room:le G(b 5)(t 0))(dim_room:le G(b 3)(t 18))
 (height_room:le G parent(t 8))(scheduled:le G(it Schedule.levels q)(t 0))
 (first:FormationChoice.selected G t tags(a 0)(a 1)X left i)
 (last:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j):
 derives G(And(Rows.rows(b 5)(b 6)(b 3)(b 4)target parent p' h'(b 22)y l')
   (And(row(t 0)(t 1)Shift[Zero;left;right])(Eq i j))).
Proof.
 pose(hc:=and_right _ _ _(and_right _ _ _(and_left _ _ _ before))).
 pose(charge:=transitive _ _ _ _ paid(Step.height _ a c h (Physical.layout a c X(sort u)p h)eq_refl eq_refl hc)).
 pose(core:=and_right _ _ _ stored).
 pose(after:=and_intro _ _ _ (and_intro _ _ _ (and_left _ _ _ core)(and_intro _ _ _(and_right _ _ _ core)charge))
  (and_intro _ _ _ tagger ready)).
 pose(ow:=transitive _ _ _ _ seed raw_room).
 pose(old:=Independent.LocalBank _ _ _ _ _ _ _ old_raw old_depth ow old_dim(transitive _ _ _ _(previous _ _ _)height_room)).
 pose(new:=Independent.LocalBank _ _ _ _ _ _ _ dst dim raw_room dim_room height_room).
 pose(final:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ tr)))).
 apply and_intro;[exact after|].
 eapply Independent.from_rows;[exact tr|exact old|exact new|exact before|exact after|exact old_num|
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ seed old_raw dst next)|exact first|exact last|
 exact dst|exact graph|exact offset|exact final|exact(Fee.paid _ _ _ _(reflexive _ _)scheduled)].
Qed.
Print Assumptions at_parent.
