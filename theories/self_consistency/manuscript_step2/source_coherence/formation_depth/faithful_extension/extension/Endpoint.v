(** Extend the measured context contract at its physical declaration. Each
    lookup uses the formation supplied for that occurrence in the trace. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallArguments.
From ManuscriptFaithfulExtension Require Site Bindings Zero Successor.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptLookupPhysical Require Cases.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Local Lemma write G t tags a c W P V K D E A g b i Y y h
 (s:Bindings.data G t tags a c W P V K D E A g b)
 (hit:derives G(row(t 20)(t 21)Lookup[ext(a 1)(a 4);i;Y]))
 (chosen:Bindings.offered G t tags a Y y h):derives G(Bindings.result W P V K D E A g i y h).
Proof.
 eapply(Cases.split G(t 20)(t 21)(a 1)(a 4)i Y _ (Site.source _ _ _ _ _ (Bindings.original s))hit).
 - intros J f m eq _. rewrite Bindings.result_ren.
   pose proof(m _ hit)as lk;rewrite fact_rename in lk;cbn [map]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
   eapply Zero.write;[exact(Bindings.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s)|exact eq| |
     exact(Bindings.next _ _ _ _ _ _ _ _ _ m chosen)].
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact eq|apply eq_reflexivity|exact lk].
 - intros J f m k X eq tail shift. rewrite Bindings.result_ren.
   pose proof(m _ hit)as lk;rewrite fact_rename in lk;cbn [map]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
   eapply Successor.write;[exact(Bindings.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s)|exact eq|exact lk|
     exact tail|exact shift|exact(Bindings.next _ _ _ _ _ _ _ _ _ m chosen)].
Qed.

Theorem from_parent G t tags a c W P V K D E A g b
 (s:Bindings.data G t tags a c W P V K D E A g b):
 derives G(Contract.context t tags(t 20)(t 21)W P V K(a 3)(ext(a 1)(a 4))(ext D A)(ext E g)).
Proof.
 apply Contract.put;intros J f m p offered.
 pose proof(and_left _ _ _ offered)as hit;pose proof(and_right _ _ _ offered)as formed.
 change(derives J(row(rn f(t 20))(rn f(t 21))Lookup[rn f(ext(a 1)(a 4));p 0;p 1]))in hit.
 rewrite ArithmeticBinaryConstructors.binary_rename in hit.
 change(derives J(And(ManuscriptSourceTyping.Faithful.formed(rn f(t 0))(rn f(t 1))(rn f tags)(rn f(a 3))
   (rn f(ext(a 1)(a 4)))(p 1)(p 2)(p 3)(p 4)(p 5)(p 6))
   (And(ManuscriptFormationHeight.Depth.tree(rn f(t 18))(rn f(t 19))(p 3)(p 7))(Le(p 7)(rn f(t 8))))))in formed.
 rewrite ArithmeticBinaryConstructors.binary_rename in formed.
 pose(choice:=FormationChoice.Select J(act f t)(rn f tags)(rn f(a 3))(ext(rn f(a 1))(rn f(a 4)))
   (p 1)(p 4)(p 6)(p 3)(p 2)(p 5)(p 7)(and_left _ _ _ formed)
   (and_left _ _ _(and_right _ _ _ formed))(and_right _ _ _(and_right _ _ _ formed))).
 change(derives J(ManuscriptSourceTyping.Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)
  (rn f(ext D A))(rn f(ext E g))(p 0)(p 4)(p 6))).
 rewrite !ArithmeticBinaryConstructors.binary_rename.
 exact(write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (Bindings.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s)hit choice).
Qed.
Print Assumptions from_parent.
