(** The lookup and its independently offered formation may originate in
    different original tables.  The prefix keeps its own output banks. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
From ManuscriptLookupFull Require Carry Rows.
Definition raw W R:=model W R(Succ W).

Theorem formed G B S F Q R H d C X k c A h g
 (old:derives G(raw B S))(new:derives G(raw Q R))(inc:derives G(Le B Q))
 (tags:derives G(Rows.tags B F))(target:derives G(Rows.tags Q H))
 (known:derives G(Faithful.formed B S F d C X k c A h g)):
 derives G(Faithful.formed Q R H d C X k c A h g).
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G B Q S R op xs inc old new).
 exact(and_intro _ _ _ (copy _ _(and_left _ _ _ known))(and_intro _ _ _
   (copy _ _(and_left _ _ _(and_right _ _ _ known)))
   (Carry.ready _ _ _ _ _ _ _ _ inc tags target(and_right _ _ _(and_right _ _ _ known))))).
Qed.

Theorem prefix G L T B S F Q R H W P V K d C D E i X k c A h g
 (lookup_raw:derives G(raw L T))(formation_raw:derives G(raw B S))(prefix_raw:derives G(raw Q R))
 (lookup_room:derives G(Le L Q))(formation_room:derives G(Le B Q))
 (tags:derives G(Rows.tags B F))(target:derives G(Rows.tags Q H))
 (faithful:derives G(Faithful.faithful Q R H W P V K d C D E))
 (tail:derives G(row L T Lookup[C;i;X]))(choice:derives G(Faithful.formed B S F d C X k c A h g)):
 derives G(Faithful.output W P V K D E i A g).
Proof.
 exact(Faithful.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ faithful
   (ArithmeticModelCarrier.original_fact G L Q T R _ _ lookup_room lookup_raw prefix_raw tail)
   (formed G B S F Q R H d C X k c A h g formation_raw prefix_raw formation_room tags target choice)).
Qed.
Print Assumptions prefix.
