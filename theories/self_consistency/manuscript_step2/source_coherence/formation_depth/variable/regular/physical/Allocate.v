(** Allocate only the height table when the raw receiver is already present.
    Measuring at the smaller source pays for both real input keys. *)
From Stdlib Require Import List.
From ManuscriptLookupPhysical Require Physical Cases.
From ManuscriptFormationGraph Require RuleGraph CutWalk.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptStandaloneWeak Require Input.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning ArithmeticLookupViews ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceContextStep ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation ext := (binary GExtend).

Theorem from_children G W R U P V H a c t T p
 (src : derives G (raw W R)) (dst : derives G (raw U P)) (dim : derives G (Depth.model V H))
 (grow : derives G (Le W U)) (room : derives G (Le (Workspace.price W) V))
 (guard : derives G (RuleGraph.guard W R RuleGraph.extend a))
 (declaration : derives G (row W R Tree [c;Physical.declaration a]))
 (other : derives G (row W R Tree [p;tj (a 0) (a 1) t T])) :
 Input.source G U P V H (Physical.layout a c t T p p).
Proof.
 exact (Physical.weakening _ _ _ _ _ _ _ _ _ _ _
   (Physical.at_receiver _ _ _ _ _ _ _ _ _ src dst dim grow room guard declaration)
   (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow src dst other)
   (Original.from_tree _ _ _ _ _ _ _ src dim room other)).
Qed.

Definition depth G W Z
 (use : forall J f, mv G J f -> forall H, derives J (Depth.model (Workspace.price (rn f W)) H) ->
  derives J (Le H (ArithmeticFiniteSetActions.capacity (Succ (Workspace.price (rn f W))))) ->
  derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ex_elim; [exact (Depth.build G (Workspace.price W))|].
 apply (use _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0)).
 - unfold Workspace.price; rewrite <-ArithmeticTermTowerBounds.iterate_rename; exact (and_right _ _ _ (here _ _)).
 - unfold Workspace.price; rewrite <-ArithmeticTermTowerBounds.iterate_rename; exact (and_left _ _ _ (here _ _)).
Qed.

Definition move G J f W R V H a c (m : mv G J f) (s : Physical.frame G W R V H a c) :
 Physical.frame J (rn f W) (rn f R) (rn f V) (rn f H) (act f a) (rn f c).
Proof.
 pose (v := Input.move _ _ _ _ _ _ _ _ m (Physical.newest _ _ _ _ _ _ _ s)).
 exact (Physical.Build_frame J (rn f W) (rn f R) (rn f V) (rn f H) (act f a) (rn f c) (Input.guards v) (Input.declaration v) (Input.charged v)).
Qed.

Theorem from_extension G W R U P a c i Y Z
 (src : derives G (raw W R)) (dst : derives G (raw U P)) (grow : derives G (Le W U))
 (guard : derives G (RuleGraph.guard W R RuleGraph.extend a))
 (child : derives G (row W R Tree [c;Physical.declaration a]))
 (hit : derives G (row W R Lookup [ext (a 1) (a 4);i;Y]))
 (use : forall J f, mv G J f -> forall H,
   derives J (Depth.model (Workspace.price (rn f W)) H) ->
   derives J (Le H (ArithmeticFiniteSetActions.capacity (Succ (Workspace.price (rn f W))))) ->
   Physical.frame J (rn f U) (rn f P) (Workspace.price (rn f W)) H (act f a) (rn f c) ->
   derives J (ArithmeticTypedSourceContextOrigin.found (rn f W) (rn f R) (rn f c) (rn f (a 0)) (rn f (a 1))) ->
   derives J (ArithmeticLookupViews.view (rn f W) (rn f R) (rn f (a 1)) (rn f (a 4)) (rn f i) (rn f Y)) ->
   derives J (row (rn f U) (rn f P) Lookup [ext (rn f (a 1)) (rn f (a 4));rn f i;rn f Y]) ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 pose (ctx := Physical.prefix G W R a c src child).
 pose (seen := ArithmeticLookupViews.lookup_view G W R (a 1) (a 4) i Y src hit).
 pose (target := ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow src dst hit).
 eapply (depth G W Z); intros J f m H model bound.
 pose proof (m _ src) as s; pose proof (m _ dst) as d; rewrite model_rename in s,d.
 pose proof (m _ child) as tr; rewrite fact_rename in tr; cbn [map] in tr.
 unfold Physical.declaration in tr; rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in tr.
 pose proof (m _ guard) as gd; unfold RuleGraph.guard in gd; rewrite CutWalk.values_ren in gd.
 apply (use J f m H model bound (Physical.at_receiver _ _ _ _ _ _ _ _ _ s d model (m _ grow)
        (reflexive _ _) gd tr)).
 - pose proof (m _ ctx) as found; rewrite ArithmeticTypedSourceContextOrigin.found_rename in found; exact found.
 - pose proof (m _ seen) as obs; rewrite ArithmeticLookupViews.view_rename in obs; exact obs.
 - pose proof (m _ target) as out; rewrite fact_rename in out; cbn [map] in out;
   rewrite ArithmeticBinaryConstructors.binary_rename in out; exact out.
Qed.
Print Assumptions from_children.
Print Assumptions from_extension.
