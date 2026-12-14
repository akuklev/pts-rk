(** Recover the older declaration from the physical prefix. Its independently
    selected formation and the offered successor formation meet at the shift. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticDigitBounds ArithmeticBinaryConstructors.
From ManuscriptFaithfulExtension Require Site Bindings.
From ManuscriptFaithfulNewest Require Frame.
From ManuscriptFaithfulPrefix Require Read.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Step.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma child_budget G t tags a c (s:Site.original G t tags a c):derives G(Le c(t 8)).
Proof.
 eapply transitive;[|exact(Site.budget _ _ _ _ _ s)].
 eapply transitive;[apply (ArithmeticDigitBounds.extend_left G(Succ c)c)|].
 exact(Step.height G a c c (Physical.layout a c Zero Zero c c)eq_refl eq_refl(reflexive _ _)).
Qed.

Theorem write G t tags a c W P V K D E A g b i Y y h k X (s:Bindings.data G t tags a c W P V K D E A g b)
 (at_next:derives G(Eq i(Succ k)))
 (hit:derives G(row(t 20)(t 21)Lookup[ext(a 1)(a 4);i;Y]))
 (tail:derives G(row(t 20)(t 21)Lookup[a 1;k;X]))
 (shift:derives G(row(t 20)(t 21)Shift[Zero;X;Y]))
 (chosen:Bindings.offered G t tags a Y y h):derives G(Bindings.result W P V K D E A g i y h).
Proof.
 pose(F:=Bindings.original s).
 eapply(Read.from_extension G t tags a c k X _ (Site.world F)(Site.parent F)(Site.occurrence F)
   (Site.declaration F)tail(child_budget _ _ _ _ _ F)).
 intros J f m q R H u p depth x l raw dim inc fee tree ht paid before.
 rewrite Bindings.result_ren.
 pose(site:=Bindings.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s).
 pose(F':=Bindings.original site).
 pose(stage:=Site.staged _ _ _ _ _ _ _ _ F' raw dim inc fee).
 pose(new:=Bindings.next _ _ _ _ _ _ _ _ _ m chosen).
 pose proof(m _ shift)as sh;rewrite fact_rename in sh;cbn [map rename_term]in sh.
 pose(received:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc(Site.source _ _ _ _ _ F')raw sh).
 pose(eq:=Frame.at_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stage tree ht paid received before new).
 pose proof(m _ hit)as lk;rewrite fact_rename in lk;cbn [map rename_term]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose proof(m _ tail)as old;rewrite fact_rename in old;cbn [map rename_term]in old.
 exact(Bindings.successor _ _ _ _ _ _ _ _ _ _ _ _ _ _ site _ _ _ _ new _ _ _ _ (m _ at_next)lk old before eq).
Qed.
Print Assumptions write.
