(** At a copied call with an application-free original body, the captured
    typing has no outstanding application requests. Lambda paths and nested
    products retain their actual source subterms. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticFiniteComprehension
 ArithmeticBinderSkeletonGrammar ArithmeticBinderSkeletonCertified ArithmeticFusedSourceTreePaths ArithmeticFusedPathDeclarationFrontier
 ArithmeticFusedPathDeclarationTreeApplication ArithmeticFusedSymbolicCapturedFrontier ArithmeticFusedSymbolicCapturedRoot ArithmeticFusedSymbolicSiteGraph
 ArithmeticFusedSymbolicProductSubtree ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetProducts
 ArithmeticSourceBinderOffsets ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticSourceTypedEndpoint
 ArithmeticCapturedLowerEntry ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticBinaryConstructors ArithmeticSourceStageSelection.
Module ArithmeticFusedCapturedTreeReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation mark:=ArithmeticFusedSourceTreePaths.marked.
Local Abbreviation grammar:=ArithmeticBinderSkeletonGrammar.model. Local Abbreviation raw:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation applications:=ArithmeticFusedPathDeclarationFrontier.applications. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation live:=ArithmeticFusedSymbolicCapturedFrontier.live. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation endpoint:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi).

Lemma at_site G Q Z p q root D0 s D C W X (md:derives G(grammar W X))(base:derives G(mark W X(root 4)))
 (obs:derives G(live Q Z p q(vertex root D0)s D C)):derives G(mark W X(s 4)).
Proof. exact(ArithmeticFusedSourceTreePaths.retained G Q p q root D0 s D W X md base(and_left _ _ _ (and_right _ _ _ obs))). Qed.

Lemma products G Q Z p s D A B W X (md:derives G(grammar W X))(left:derives G(mark W X A))(right:derives G(mark W X B)):
 ArithmeticFusedSymbolicOffsetProducts.applications G Q Z p s D A B.
Proof.
 intros J f j a av b bv c cv v L K m age source ops l r.
 pose(gr:=ltac:(lift m md ArithmeticBinderSkeletonGrammar.model_rename):derives J(grammar(rn f W)(rn f X))).
 split;[intro ls|intros _ rs].
 - exact(ArithmeticFusedSourceTreePaths.no_projected_application J(rename_parameters f Q)(rename_parameters f Z)(rr f p)l(rn f W)(rn f X)gr ltac:(lift m left ArithmeticFusedSourceTreePaths.marked_ren)ls).
 - exact(ArithmeticFusedSourceTreePaths.no_projected_application J(rename_parameters f Q)(rename_parameters f Z)(rr f p)r(rn f W)(rn f X)gr ltac:(lift m right ArithmeticFusedSourceTreePaths.marked_ren)rs).
Qed.
Theorem methods G Q F T A r p q root W X (md:derives G(grammar W X))(base:derives G(mark W X(root 4))):
 applications G Q F T A r p q root.
Proof.
 constructor.
 - intros J f s D C a b m obs site shape;rewrite ArithmeticFusedSymbolicSiteGraph.vertex_ren in obs.
   pose(gr:=ltac:(lift m md ArithmeticBinderSkeletonGrammar.model_rename):derives J(grammar(rn f W)(rn f X))).
   pose(kept:=at_site J(rename_parameters f Q)(rename_parameters f(dst F T A))(rr f p)(rr f q)(rr f root)(rn f(r 1))s D C(rn f W)(rn f X)
   gr ltac:(lift m base ArithmeticFusedSourceTreePaths.marked_ren)obs).
   apply false_elim;exact(ArithmeticFusedSourceTreePaths.child J _ _ (s 4) ArithmeticBinaryConstructors.AppNode a b gr kept shape).
 - intros J f s D C a b m obs shape;rewrite ArithmeticFusedSymbolicSiteGraph.vertex_ren in obs.
   pose(gr:=ltac:(lift m md ArithmeticBinderSkeletonGrammar.model_rename):derives J(grammar(rn f W)(rn f X))).
   pose(kept:=at_site J(rename_parameters f Q)(rename_parameters f(dst F T A))(rr f p)(rr f q)(rr f root)(rn f(r 1))s D C(rn f W)(rn f X)
   gr ltac:(lift m base ArithmeticFusedSourceTreePaths.marked_ren)obs).
   pose(ch:=ArithmeticFusedSourceTreePaths.child J _ _ (s 4)ArithmeticBinaryConstructors.PiNode a b gr kept shape).
   exact(products _ _ _ _ _ D a b _ _ gr(and_left _ _ _ ch)(and_right _ _ _ ch)).
Qed.

Theorem captured G Q Z budget r p q t x h y j rounds L K W X
 (room:derives G(ArithmeticSourceBinderOffsets.limits Q Z budget))(call:derives G(raw Q r t x h y j))
 (lp:derives G(frame p))(rp:derives G(frame q))(fst0:derives G(next p(r 0)t(r 2)L rounds(r 5)))(snd0:derives G(next q(r 0)(r 4)(r 2)K rounds(r 6)))
 (md:derives G(grammar W X))(base:derives G(mark W X t)):derives G(endpoint Z(r 0)(r 1)(r 5)(r 6)(r 9)).
Proof.
 eapply(ArithmeticFusedPathDeclarationFrontier.captured G Q Z budget r p q t x h y j rounds L K room call lp rp fst0 snd0).
 intros J f F T A m made H g H0 K0 more src obs.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 eapply(methods _ _ _ _ _ _ _ _ _ (rn g(rn f W))(rn g(rn f X))).
 - rewrite !rename_term_comp;lift both md ArithmeticBinderSkeletonGrammar.model_rename.
 - change (derives H(mark(rn g(rn f W))(rn g(rn f X))(rn g(rn f t))));rewrite !rename_term_comp;lift both base ArithmeticFusedSourceTreePaths.marked_ren.
Qed.
End ArithmeticFusedCapturedTreeReturn.
Print Assumptions ArithmeticFusedCapturedTreeReturn.captured.
