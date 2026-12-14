(** Synchronized readback at a positive index. Each parent chooses its own
    lower classifier and its own physical weakening edge. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptUntaggedEquality Require Family.
From ManuscriptLookupCoherence Require ContextLookup.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicDeclarationExtension
 ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row W R op args:=(fact R (Succ W) op args).

Lemma previous G W R D A i x Z (raw:derives G (model W R (Succ W)))
 (lk:derives G (row W R Lookup [ext D A;Succ i;x]))
 (use:forall J f t,mv G J f ->
  derives J (row (rn f W) (rn f R) Lookup [rn f D;rn f i;t]) ->
  derives J (row (rn f W) (rn f R) Shift [Zero;t;rn f x]) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 exact (ArithmeticFusedSymbolicDeclarationExtension.previous G
   (HereditaryNormalParameters W Zero Zero Zero R Zero Zero Zero) D A i x Z raw lk use).
Qed.

Theorem older G e W R V H z n D D' A A' i x y Z
 (raw:derives G (model W R (Succ W)))
 (corr:derives G (ContextLookup.corresponding e W R V H z n D D'))
 (left:derives G (row W R Lookup [ext D A;Succ i;x]))
 (right:derives G (row W R Lookup [ext D' A';Succ i;y]))
 (use:forall J f a b,mv G J f ->
  derives J (row (rn f W) (rn f R) Lookup [rn f D;rn f i;a]) ->
  derives J (row (rn f W) (rn f R) Lookup [rn f D';rn f i;b]) ->
  derives J (row (rn f W) (rn f R) Shift [Zero;a;rn f x]) ->
  derives J (row (rn f W) (rn f R) Shift [Zero;b;rn f y]) ->
  derives J (Family.family (act f e) (rn f V) (rn f H) (rn f z) (rn f n) a b) ->
  derives J (rename_formula f Z)):
 derives G Z.
Proof.
 eapply previous;[exact raw|exact left|].
 intros J f a m l sx. pose proof (m _ raw) as M;rewrite model_rename in M.
 pose proof (m _ right) as r;rewrite fact_rename in r;cbn [map rename_term] in r;rewrite ArithmeticBinaryConstructors.binary_rename in r.
 eapply previous;[exact M|exact r|].
 intros K g b move rb sy. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (h:=fun j=>g(f j)).
 assert (both:mv G K h) by (intros C d;unfold h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (move _ (m _ d))).
 pose proof (move _ l) as la;pose proof (move _ sx) as sa;rewrite fact_rename in la,sa;cbn [map rename_term] in la,sa.
 rewrite !rename_term_comp in la,sa,rb,sy.
 rewrite (rename_term_comp i g f) in la,rb.
 eapply (use K h (rn g a) b both);[exact la|exact rb|exact sa|exact sy|].
 pose proof (both _ corr) as C;rewrite ContextLookup.moved in C.
 exact (ContextLookup.read _ _ _ _ _ _ _ _ _ _ _ _ _ C la rb).
Qed.
Print Assumptions previous.
Print Assumptions older.
