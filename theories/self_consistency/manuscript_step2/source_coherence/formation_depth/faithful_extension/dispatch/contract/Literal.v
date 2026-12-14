(** Restrict a measured contract to a source width covered by the trace horizon.
    The offered proof code itself is the constructed height witness. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticTyping Require HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row Q R op xs:=(fact R(Succ Q)op xs).
Local Abbreviation ext:=(binary GExtend).
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptLookupFull Require Rows.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptFaithfulDispatch Require Banks Introduce.
From ManuscriptFaithfulMeasured Require Contract.
Local Abbreviation le G n m:=(derives G(Le n m)).

Theorem select G t tags q R H d C X k c A h g
 (entry:derives G(TraceEntry.entry t))(old:derives G(model q R(Succ q)))
 (src:derives G(Rows.tags q H))(dst:derives G(Rows.tags(t 0)tags))
 (inc:le G q(t 0))(paid:le G c(t 8))(form:derives G(Faithful.formed q R H d C X k c A h g)):
 FormationChoice.selected G t tags d C X A g.
Proof.
 pose(env:=and_left _ _ _(and_right _ _ _ entry)).
 pose(raw:=Resources.original _ _ env);pose(dim:=Resources.depth _ _ env).
 assert(room:le G(Workspace.price(t 0))(t 18)).
 { let rec last r:=first[exact r|let t:=constr:(and_right _ _ _ r)in last t]in last entry. }
 pose(tree:=Banks.formed G q R H(t 0)(t 1)tags d C X k c A h g old raw inc src dst form).
 exact(FormationChoice.Select _ _ _ _ _ _ _ _ c k h c tree
   (Original.from_tree _ _ _ _ _ _ _ raw dim room(and_left _ _ _ tree))paid).
Qed.

Theorem restrict G t tags q R H W P V K d C D E
 (entry:derives G(TraceEntry.entry t))(old:derives G(model q R(Succ q)))
 (src:derives G(Rows.tags q H))(dst:derives G(Rows.tags(t 0)tags))
 (width:le G q(t 8))(faithful:derives G(Contract.context t tags q R W P V K d C D E)):
 derives G(Faithful.faithful q R H W P V K d C D E).
Proof.
 pose(root:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(inc:=ArithmeticOrderDeductions.transitive _ _ _ _ width(Payment.within _ _ _ _ _ 0(and_right _ _ _ root))).
 apply Introduce.put;intros J f m p _ offered.
 pose proof(m _ entry)as en;rewrite TraceEntry.entry_ren in en.
 pose proof(m _ old)as raw;rewrite model_rename in raw.
 pose proof(m _ src)as s;pose proof(m _ dst)as t0;unfold Rows.tags in s,t0;rewrite TagInductionRules.model_ren in s,t0.
 pose proof(m _ faithful)as fn;rewrite Contract.context_ren in fn.
 pose(form:=and_right _ _ _ offered).
 pose(price:=ArithmeticOrderDeductions.transitive _ _ _ _ (Payment.within _ _ _ _ _ 0(and_left _ _ _ form))(m _ width)).
 exact(Contract.read J(act f t)(rn f tags)(rn f q)(rn f R)(rn f W)(rn f P)(rn f V)(rn f K)(rn f d)(rn f C)(rn f D)(rn f E)
  (p 0)(p 1)(p 4)(p 6)fn(and_left _ _ _ offered)
  (select J(act f t)(rn f tags)(rn f q)(rn f R)(rn f H)(rn f d)(rn f C)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)
   en raw s t0 (m _ inc)price form)).
Qed.
Print Assumptions select.
Print Assumptions restrict.
