(** Lift the already measured changed-domain construction to a tagged
    right endpoint under the second declaration of rule 12 or rule 13. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedRetag Require Changed.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptBinderChangeInput Require Inputs.
From ManuscriptChangedBinders Require Change Window Funding Typed.
From ManuscriptChangedDomain Require Guards.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Formation TraceEntry.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).

Lemma board G t lo (entry:derives G(TraceEntry.entry t))(base:le G lo(t 16)):
 le G(Funding.middle lo)(t 0).
Proof.
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact base|].
 exact(Formation.reserve G(TraceEntry.initial t)(t 0)(512+2442+2442)7 ltac:(lia)ltac:(lia)
 (and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
Qed.

Theorem at_intake product G t tags W R lo a g k p q b S n full Z
 (v:=Fields.regs product a g k)(op:=Fields.op product)(ps:=Intake.list0 product p q b)
 (c:=RuleGraph.digit op a ps)(s:=Intake.side_r product v)(T:=Intake.type_of product v)
 (cap:=Inputs.clock product a p q b)
 (world:Agreement.trace G t tags)
 (raw:derives G(model W R(Succ W)))(mid:derives G(model(Funding.source lo)S(Succ(Funding.source lo))))
 (guard:derives G(RuleGraph.guard W R op a))(inc:le G W lo)(physical:le G c W)
 (norm:Guards.source G(Funding.source lo)S v)(site:Intake.physical G W R lo product v p q b)
 (space:le G(Funding.middle lo)(t 0))(root:le G c(t 8))
 (depth:derives G(fact(t 1)(Succ(t 0))Natural[v 3;n]))
 (right:Agreement.occurrence G t tags(v 3)(ext(v 1)(v 5))s full)
 (use:Changed.use G t tags(v 3)(ext(v 1)(v 5))s full T cap Z):derives G Z.
Proof.
 pose(ds:=Intake.domains _ _ _ _ _ _ _ _ _ site).
 pose(bs:=Intake.bodies _ _ _ _ _ _ _ _ _ site).
 assert(saved:derives G(Change.result lo v cap s T)).
 { destruct product.
   - apply(Change.from_saved G lo S v p q cap s T
     (Inputs.product_family G W R lo a g k p q b S raw mid guard inc physical norm site)
     (and_left _ _ _ ds)(and_right _ _ _ ds)(and_right _ _ _ bs)).
   - apply(Change.from_saved G lo S v p q cap s T
     (Inputs.lambda_body G W R lo a g k p q b S raw mid guard inc physical norm site)
     (and_left _ _ _ ds)(and_right _ _ _ ds)(and_right _ _ _ bs)). }
 pose(paid:=transitive _ _ _ _ (Walk.levels G 0 4 cap ltac:(lia))
   (transitive _ _ _ _ (Window.wrap G(RuleGraph.label op a)(RuleGraph.key op a)ps)root)).
 exact(Changed.from_saved G t tags (v 3)(ext(v 1)(v 5)) n s T full cap (Funding.middle lo) Z
    world depth right space paid saved use).
Qed.
Print Assumptions at_intake.
