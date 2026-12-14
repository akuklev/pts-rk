(** The fixed cap can fail even at the first extension of the empty telescope.
    All original and auxiliary table widths may be increased independently. *)
From Stdlib Require Import List Lia.
From ManuscriptSingleWeakening Require Floor SortOccurrence.
From ManuscriptChosenClassifier Require BinderStep.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptBottomFormation Require Original.
From ManuscriptFormationHeight Require Depth Construct DepthView.
From ManuscriptArithmeticDecoration Require Storage SubjectTags RuleStorage.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeEntry Require ProbeRaw.
From ManuscriptArithmeticTerminal Require ObserverRows.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticShiftConstructors ArithmeticDiscreteOrder ArithmeticInductionSyntax
 ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses
 ArithmeticSerializationBounds ArithmeticSerializationStructural ArithmeticSerializationAtoms.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U:=ProbeRaw.U.
Local Abbreviation E:=HeadFacts.empty.
Local Abbreviation z:=(nc 0).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Definition bank W R H V K Q P S L i:=nth i[W;R;H;one;V;K;Q;P;S;L;z;E;E;E]Zero.
Section Case.
Context (G:list formula)(W R H V K Q P S L:term).
Local Notation b:=(bank W R H V K Q P S L).
Context (raw:derives G(model W R(Succ W)))(tagger:derives G(SubjectTags.model(Storage.ceiling W)H))
 (depth:derives G(Depth.model V K))(width:derives G(Le Original.width W))
 (depth_room:derives G(Le(Workspace.price W)V)).
Local Definition old:=and_left _ _ _(and_right _ _ _(and_right _ _ _(Original.tree G W R raw width))).
Local Definition probe_room:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)width
 : derives G(Le ProbeRaw.width W).
Local Definition natural:=and_left _ _ _(ProbeRaw.construct _ _ _ raw probe_room).
Local Definition proof_bound:=Payment.within _ _ _ _ _ 0 old.
Local Definition one_bound:derives G(Le one W):=
 transitive _ _ _ _ (ArithmeticTreeDeductions.numeral_order 1 32 ltac:(lia) G)
 (transitive _ _ _ _ (ArithmeticPairDeductions.tag_bound _ _ _)proof_bound).
Lemma selected:derives G(BinderStep.chosen b U z Original.t1 U SubjectTags.zero_sort Zero one).
Proof.
 assert(nilfit:derives G(Le Original.t0 W)).
 { exact(Construct.left_bound _ _ _ _ (Construct.right_bound _ _ _ _ (Construct.right_bound _ _ _ _ proof_bound))). }
 assert(empty_node:derives G(Depth.tree V K Original.t0 Zero)).
 { eapply(Construct.node G V K _ _ [] Zero W depth depth_room(zero _ _)nilfit).
   intros [|i] p entry;discriminate. }
 assert(at_one:derives G(Depth.tree V K Original.t1 one)).
 { apply(Construct.node G V K _ _ [Original.t0] one W depth depth_room one_bound proof_bound).
   intros [|[|i]] p entry;inversion entry;subst;exact(DepthView.put _ _ _ _ _ _ (reflexive _ _)empty_node). }
 pose(tags:=and_left _ _ _(SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ raw tagger old)).
 exact(and_intro _ _ _ (and_intro _ _ _ old(and_intro _ _ _ natural tags))(and_intro _ _ _ at_one(reflexive _ _))).
Qed.
Lemma shift:derives G(rr W R Shift[Zero;U;U]).
Proof. exact(ArithmeticShiftConstructors.copy G false W R Zero z Zero raw natural(eq_reflexivity _ _)
 (transitive _ _ _ _ (ObserverRows.at_sum ProbeRaw.requests 8 G)probe_room)). Qed.

Theorem resources
 (dst:derives G(model Q P(Succ Q)))(six:derives G(TypingProgram.model S P(Succ Q)L))
 (rq:derives G(Le(Workspace.price(Storage.ceiling W))Q))(rs:derives G(Le(Workspace.price(Storage.ceiling W))S)):
 derives G(BinderStep.resources b(Storage.ceiling W)U Zero).
Proof.
 pose(carrier:=RuleStorage.carrier G W).
 pose(efit:=transitive _ _ _ _ (snd(fst(CutCodomain.label_fields _ _ _ _ _ _ _ _ old)))carrier).
 pose(ufit:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 shift)carrier).
 assert(price:forall t,derives G(Le t(Storage.ceiling W))->derives G(Le(ArithmeticSerializationBounds.limit t)Q)).
 { intros t fit;pose proof(Workspace.pay G(ArithmeticSerializationBounds.limit(Var 0))(fun _=>t)(Storage.ceiling W)
   ltac:(vm_compute;lia)(fun _=>fit))as bill.
   rewrite ArithmeticSerializationBounds.limit_subst in bill;exact(transitive _ _ _ _ bill rq). }
 assert(empty_code:derives G(rr Q P Code[E])).
 { apply ArithmeticSerializationStructural.certificate_code;[exact dst|exact(price E efit)|].
   exact(ArithmeticSerializationAtoms.atom_certificate G GEmpty Q P dst(price E efit)). }
 assert(sort_code:derives G(rr Q P Code[U])).
 { apply ArithmeticSerializationStructural.certificate_code;[exact dst|exact(price U ufit)|].
   apply ArithmeticSerializationStructural.unary_certificate;[exact dst|exact(price U ufit)|].
   apply ArithmeticSerializationAtoms.atom_certificate;[exact dst|]. apply price.
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact ufit]. }
 unfold BinderStep.resources;repeat first[exact raw|exact dst|exact six|exact rq|exact rs|exact one_bound|exact carrier|
 exact efit|exact ufit|exact empty_code|exact sort_code|apply reflexive|apply zero|apply and_intro].
Qed.

Theorem refute (weak:BinderStep.lift G b (BinderStep.next b(nc 1)U U Zero)):derives G Bot.
Proof.
 pose(idmove:=ltac:(intros F H0;rewrite ArithmeticInductionSyntax.rename_identity;exact H0):ArithmeticSourceModelWitnesses.extends G G id).
 pose proof(idmove _ selected)as old0;rewrite BinderStep.chosen_ren in old0.
 eapply(weak G id idmove _ _ _ _ _ _ _ _ Bot old0).
 - pose proof(idmove _ shift)as edge;rewrite fact_rename in edge;exact edge.
 - intros J f moved a p A l h chosen projected.
   pose(C:=and_left _ _ _ chosen);pose(B:=and_right _ _ _ chosen).
   pose proof(moved _ (idmove _ raw))as R0;repeat rewrite model_rename in R0.
   pose proof(moved _ (idmove _ depth))as D0;repeat rewrite Depth.model_ren in D0.
   pose(big:=Floor.extended _ _ _ _ _ p _ _ _ _ _ h R0 D0(and_left _ _ _ C)(and_left _ _ _ B)).
   exact(imp_elim _ _ _ (ArithmeticDiscreteOrder.successor_impossible J one)(transitive _ _ _ _ big(and_right _ _ _ B))).
Qed.
End Case.
Print Assumptions selected.
Print Assumptions resources.
Print Assumptions refute.
