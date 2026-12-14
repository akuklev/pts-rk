(** Locate the physical declaration proof underneath the context of a
    variable. The predecessor context proof is no larger than that child. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticLookupCases ArithmeticClauseArguments ArithmeticHornCases
 ArithmeticTypedSourceContextStep ArithmeticTypedSourceContextOrigin ArithmeticContextSuccessorView ArithmeticCallArguments
 ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticTreeDeductions ArithmeticDomainSyntax ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation row W R:=(fact R(Succ W)).
Definition context_shape G W R C i X Z (raw:derives G(model W R(Succ W)))(looked:derives G(row W R Lookup[C;i;X]))
 (use:forall J f,mv G J f->forall D A,derives J(Eq(ext D A)(rn f C))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticHornCases.checker;[|exact raw|exact(and_left _ _ _ looked)|exact(and_right _ _ _ looked)].
 change(ArithmeticHornCases.branches[ArithmeticLookupCases.clause false;ArithmeticLookupCases.clause true] G W R(Succ W)(invoke Lookup[C;i;X])Z).
 split;[|split;[|exact tt]].
 all:match goal with |- ArithmeticHornCases.branch (ArithmeticLookupCases.clause ?s) _ _ _ _ _ _ =>
   let k:=eval cbv in (ArithmeticClauseFormula.local_count(ArithmeticLookupCases.clause s)) in
   eapply(use _ (fun j=>k+j)(ArithmeticSourceModelWitnesses.under_block k G W _)(Var 0)(Var 1));
   exact(ArithmeticClauseArguments.argument _ _ R(Succ W)Lookup _ [C;i;X] 0 (ArithmeticLookupCases.head_exact s)(here _ _)) end.
Qed.
Definition layer G W R b ds C i X Z
 (raw:derives G(model W R(Succ W)))(wf:derives G(row W R Tree[b;cj ds C]))(looked:derives G(row W R Lookup[C;i;X]))
 (use:forall J f,mv G J f->forall D A x d g n v,
 derives J(Eq(ext D A)(rn f C))->derives J(ArithmeticTypedSourceContextStep.point(rn f W)(rn f R)(rn f b)(rn f ds)D A x d g n v)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(context_shape _ _ _ _ _ _ _ raw looked);intros J f mf D A eqC.
 pose proof(mf _ raw)as src;rewrite model_rename in src.
 pose proof(mf _ wf)as tree;rewrite fact_rename in tree;cbn [map] in tree.
 assert(cur:derives J(row(rn f W)(rn f R)Tree[rn f b;cj(rn f ds)(ext D A)])).
 { eapply two_equal;[apply eq_reflexivity| |exact tree].
   unfold cj,unary;rewrite !ArithmeticCallSyntax.pair_rename.
   do 2 (apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|]);exact(ArithmeticEquality.symmetry _ _ _ eqC). }
 pose(h:=ArithmeticTypedSourceContextStep.extension _ _ _ _ _ _ _ src cur).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 5);[|exact h].
 match goal with |-derives (?B::?K) _=>pose(mg:=ArithmeticSourceModelWitnesses.under_block 5 J(rn f W)B)end.
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (fun F a=>ltac:(pose proof(mg _ (mf _ a))as z;rewrite ArithmeticDomainSyntax.rename_formula_comp in z;exact z))
   (rn(fun j=>5+j)D)(rn(fun j=>5+j)A)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
 - pose proof(mg _ eqC)as e;cbn [rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticEquality.rename_term_comp in e;exact e.
 - match goal with |-derives (?B::?K) _=>pose proof(here K B)as z end.
   unfold ArithmeticClauseFormula.up;rewrite !ArithmeticEquality.rename_term_comp;apply here.
Qed.
Print Assumptions layer.
