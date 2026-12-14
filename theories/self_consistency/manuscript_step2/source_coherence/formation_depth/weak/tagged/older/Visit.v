(** Open the physical predecessor once. Its key and height fund the exact
    weakening board used for this older lookup. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupFull Require Carry Port Invariant Rows.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptLookupExtension Require Step.
From ManuscriptStandaloneWeak Require Input Lookup.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition layout a c X u p h:=Physical.layout a c X(U u)p h.
Record at_key G q R H K a c X Y u out p h x l : Type := Open {
 prior:derives G(Carry.fixed q R H K(tj(a 0)(a 1)X(U u))c p h x l);
 source_depth:derives G(row q R Natural[a 0;a 2]);
 target_depth:derives G(row q R Natural[a 3;Succ(a 2)]);
 raw_shift:derives G(row q R Shift[Zero;X;Y]);
 port:derives G(Port.result q(layout a c X u p h)Y u(Step.parent a c)out)
}.
Theorem from_frame G q R H K (a:env) c idx X Y u out Z
 (src:derives G(model q R(Succ q)))(dim:derives G(Depth.model(Schedule.depth q)H))
 (tags:derives G(Rows.tags q K))(site:Physical.frame G q R(Schedule.depth q)H a c)
 (tail:derives G(row q R Lookup[a 1;idx;X]))
 (look:derives G(row q R Lookup[ext(a 1)(a 4);Succ idx;Y]))
 (fee:le G(it Schedule.levels q)out)(old:derives G(Invariant.packet q(a 0)(a 1)X u c))
 (use:forall J f,mv G J f->forall p h x l,
   at_key J(rn f q)(rn f R)(rn f H)(rn f K)(act f a)(rn f c)(rn f X)(rn f Y)(rn f u)(rn f out)p h x l->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Carry.at_receiver _ _ _ _ _ _ _ _ _ _ _ src dim tags old).
 intros J f m p h x l chosen. rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in chosen.
 pose(F:=Step.move_frame _ _ _ _ _ _ _ _ m site).
 pose(b:=layout(act f a)(rn f c)(rn f X)(rn f u)p h).
 pose(body:=and_left _ _ _ chosen).
 pose(D:=Input.Source J(rn f q)(rn f R)(Schedule.depth(rn f q))(rn f H)(Lookup.at_sort b(rn f X)(rn f u))
   (Physical.extension F)(Physical.tree F)(Physical.height F)(and_left _ _ _ body)(and_left _ _ _(and_right _ _ _ body))).
 pose proof(m _ look)as lk;pose proof(m _ tail)as tl;rewrite fact_rename in lk,tl;
 cbn [map rename_term]in lk,tl;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose proof(m _ src)as raw;rewrite model_rename in raw.
 pose proof(m _ dim)as ht;rewrite Depth.model_ren in ht;unfold Schedule.depth,Workspace.price in ht;rewrite ArithmeticTermTowerBounds.iterate_rename in ht.
 pose proof(m _ fee)as bill;cbn [rename_formula]in bill;rewrite ArithmeticTermTowerBounds.iterate_rename in bill.
 apply(use J f m p h x l);constructor;[exact chosen|exact(Input.number D)|exact(Input.successor D)| |].
 - exact(Lookup.tail_shift _ _ _ _ _ _ _ _ raw tl lk).
 - exact(Port.older _ _ _ _ b _ _ _ _ _ _ D raw ht tl lk
   (Step.height J(act f a)(rn f c)h b eq_refl eq_refl(and_right _ _ _(and_right _ _ _ body)))bill).
Qed.
Print Assumptions from_frame.
