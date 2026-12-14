(** The entering declaration is the source proof for lookup at zero. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticBinaryConstructors.
From ManuscriptFaithfulExtension Require Site Bindings.
From ManuscriptFaithfulNewest Require Frame.
From ManuscriptFaithfulPrefix Require Funds.
From ManuscriptLookupExtension Require Receiver.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).

Theorem write G t tags a c W P V K D E A g b i Y y h (s:Bindings.data G t tags a c W P V K D E A g b)
 (at_zero:derives G(Eq i Zero))(lookup:derives G(fact(t 21)(Succ(t 20))Lookup[ext(a 1)(a 4);Zero;Y]))
 (chosen:Bindings.offered G t tags a Y y h):derives G(Bindings.result W P V K D E A g i y h).
Proof.
 eapply(Receiver.tables G(t 20));intros J f m R H raw dim. rewrite Bindings.result_ren.
 pose(site:=Bindings.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s).
 pose(F:=Bindings.original site).
 pose(stage:=Site.staged _ _ _ _ _ _ _ _ F raw dim(reflexive _ _)
   (Funds.root _ _ _ _ (Site.entry _ _ _ _ _ F)(Site.parent F)(Site.occurrence F))).
 pose proof(m _ lookup)as actual;rewrite fact_rename in actual;cbn [map rename_term]in actual;rewrite ArithmeticBinaryConstructors.binary_rename in actual.
 pose(received:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (reflexive _ _)(Site.source _ _ _ _ _ F)raw actual).
 pose(new:=Bindings.next _ _ _ _ _ _ _ _ _ m chosen).
 pose(eq:=Frame.newest _ _ _ _ _ _ _ _ _ _ _ _ _ _ stage received(Bindings.entering site)new).
 exact(Bindings.zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ site _ _ _ _ new (m _ at_zero)eq).
Qed.
Print Assumptions write.
