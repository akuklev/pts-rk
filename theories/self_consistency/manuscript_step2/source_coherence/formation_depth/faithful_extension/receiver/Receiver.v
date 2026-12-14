(** The eight fields of the faithful extension receiver, priced independently
    of the models used to recover the transformed prefix. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFaithfulWrites Require Declaration Context.
From ManuscriptFaithfulReceiver Require Schedule Prefix.
From ManuscriptFaithfulExtension Require Site.
From ManuscriptFaithfulPrefix Require Funds.
From ManuscriptShiftFunding Require Price.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptCompactContext Require Support.
From ManuscriptProbeTelescope Require TypedContext.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W P:=(fact P(Succ W)).
Local Abbreviation raw W P:=(model W P(Succ W)).
Local Abbreviation ext:=(binary GExtend).

Section Offer.
Variables (G:list formula)(z:term)(t:env)(tags:term)(a:env)(c W P V K D E A g:term).
Context(site:Site.original G t tags a c)
 (enter:FormationChoice.selected G t tags(a 0)(a 1)(a 4) A g).
Context(dst:derives G(raw W P))(six:derives G(TypingProgram.model V P(Succ W)K))
 (trace_fit:le G(t 0)z)(types:le G D z)(grades:le G E z)
 (rw:le G(Schedule.fee z)W)(sw:le G(Schedule.fee z)V).
Local Definition original:=Site.trace_raw _ _ _ _ _ site.
Local Definition depth:derives G(row(t 0)(t 1)Natural[a 0;a 2]).
Proof.
 pose(fee:=Funds.root _ _ _ _ (Site.entry _ _ _ _ _ site)(Site.parent site)(Site.occurrence site)).
 pose(grow:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing Price.levels G(t 20))fee).
 exact(ArithmeticModelCarrier.original_fact G(t 20)(t 0)(t 21)(t 1)_ _ grow
 (Site.source _ _ _ _ _ site)original(fst(Physical.from_guards _ _ _ _(Site.guard site)))).
Qed.
Local Definition formation:=FormationChoice.formed _ _ _ _ _ _ _ _ enter.
Local Definition tag_fit:le G A(Storage.ceiling(t 0)):=
 Workspace.field _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _(and_right _ _ _ formation))).
Local Definition grade_fit:le G g(t 0):=Workspace.field _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ formation)).
Local Definition nfit:le G(a 2)z:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 depth)trace_fit.

Lemma pack (code:derives G(row W P Code[D])):Site.receiver G t W P V K D E A g(Schedule.board z).
Proof.
 pose(raw:=Schedule.raw _ _ _ trace_fit).
 pose(tag:=transitive _ _ _ _ (Schedule.tag _ _ _ trace_fit)(Schedule.widen G z)).
 assert(domain:derives G(row W P Code[A])).
 { eapply(Declaration.code G t tags(a 0)(a 1)(a 4) A g(a 2) W P original
   (Agreement.tagger _ _ _ (Site.world site))dst depth enter).
   eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact trace_fit|].
   exact(Schedule.below G z W Declaration.levels rw ltac:(vm_compute;lia)). }
 exact(Site.Receiver _ _ _ _ _ _ _ _ _ _ _ dst six
  (transitive _ _ _ _ raw(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G _)rw))tag raw
  (Schedule.addresses _ _ _ _ _ _ _ _ _ trace_fit types grades tag_fit grade_fit rw sw)code domain).
Qed.

Theorem from_context B R (src:derives G(raw B R))(ctx:derives G(row B R Context[a 2;D])):
 Site.receiver G t W P V K D E A g(Schedule.board z).
Proof. exact(pack(Prefix.code _ _ _ _ _ _ _ _ src dst nfit types rw ctx)). Qed.

Theorem from_wf U R S H (source:derives G(raw U R))(typed:derives G(TypingProgram.model S R(Succ U)H))
 (prefix:derives G(VariablePremises.wf S H(a 2)D E)):
 Site.receiver G t W P V K D E A g(Schedule.board z).
Proof. exact(pack(Prefix.from_wf _ _ _ _ _ _ _ _ _ _ _ _ _ source typed dst six nfit types grades rw sw prefix)). Qed.

Theorem with_children U R S H q F j (source:derives G(raw U R))(typed:derives G(TypingProgram.model S R(Succ U)H))
 (domain:derives G(GradeInduction.typed S H(a 2) D E q A F j)):
 (Site.receiver G t W P V K D E A g(Schedule.board z) *
 derives G(VariablePremises.wf V K(Succ(a 2))(ext D A)(ext E g)))%type.
Proof.
 split.
 - exact(from_wf U R S H source typed(TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ typed domain)).
 - pose(b:=it 64 z). assert(raw_room:le G(Support.width b)W)by
  (change(le G(it 320(it 64 z))W);rewrite <-ArithmeticTermTowerBounds.iterate_add;exact rw).
   assert(six_room:le G(Support.width b)V)by
  (change(le G(it 320(it 64 z))V);rewrite <-ArithmeticTermTowerBounds.iterate_add;exact sw).
   pose(grow:=ArithmeticTermTowerBounds.increasing 64 G z).
   assert(fit:ManuscriptFaithfulWrites.Context.fits G b(a 2)D E A g).
   { intros [|[|[|[|[|i]]]]];first[exact(transitive _ _ _ _ nfit grow)|exact(transitive _ _ _ _ types grow)|
     exact(transitive _ _ _ _ grades grow)|exact(transitive _ _ _ _ tag_fit(Schedule.tag G z(t 0)trace_fit))|
     exact(transitive _ _ _ _ grade_fit(transitive _ _ _ _ trace_fit grow))|destruct i;apply zero]. }
   exact(ManuscriptFaithfulWrites.Context.from_typing G b t tags(a 0)(a 1)(a 4) A g W P V K(a 2)D E U R S H q F j
    original source typed dst six raw_room six_room fit domain enter).
Qed.
End Offer.
Print Assumptions from_context.
Print Assumptions from_wf.
Print Assumptions with_children.
