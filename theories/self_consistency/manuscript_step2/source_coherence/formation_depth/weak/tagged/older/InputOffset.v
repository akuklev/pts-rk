(** Write the literal previous lookup shift to any funded observer. Its
    imported raw width and its offset width are independent. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticLookupScope ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticOffsetShiftEnvelopes ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallBounds.
From ManuscriptCutOffset Require Allocate Bank Mixed Price.
From ManuscriptFundedLookup Require Offsets.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptShiftNodes Require Space.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw q R:=(model q R(Succ q)).
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Local Abbreviation graph V P S K:=(ArithmeticOffsetShiftProgram.model V S(Succ P)K(Succ V)).
Local Abbreviation edge V K:=(ArithmeticOffsetShiftProgram.fact K(Succ V)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma paid G q z (fee:le G(it Schedule.levels q)z):le G(Bank.images q)z.
Proof. eapply transitive;[apply Price.images|];eapply transitive;[|exact fee].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Lemma amount G q:le G(Succ Zero)(Bank.source q).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|
 exact(ArithmeticPairDeductions.left_bound _ _ _)]. Qed.
Theorem from_shift G q R P S V K n D i X Y
 (src:derives G(raw q R))(dest:derives G(raw P S))(observer:derives G(graph V P S K))
 (raw_room:le G(Bank.images q)P)(edge_room:le G(Bank.images q)V)
 (ctx:derives G(row q R Context[n;D]))(look:derives G(row q R Lookup[D;i;X]))
 (shifted:derives G(row q R Shift[Zero;X;Y])):derives G(edge V K Zero(Succ Zero)X Y).
Proof.
 eapply(OriginalPackets.at_model G(it 1024 q));intros J f T m _ md;rewrite ArithmeticTermTowerBounds.iterate_rename in md.
 eapply(Allocate.with_bank J(rn f q)(it 1024(rn f q))T _ md(Price.scheduled _ _)).
 intros I u mu v bank. unfold shift_formula;rewrite !ArithmeticOffsetShiftProgram.fact_rename.
 pose(W:=rn u(rn f q)). pose(F:=Bank.instance W(rn u(it 1024(rn f q)))(rn u T)v).
 change(derives I(ArithmeticOffsetSubstitutionSetup.conditions F))in bank.
 pose proof(mu _ (m _ src))as s;pose proof(mu _ (m _ dest))as d;rewrite !model_rename in s,d.
 pose proof(mu _ (m _ observer))as o;rewrite !ArithmeticOffsetShiftProgram.model_rename in o.
 pose proof(mu _ (m _ ctx))as c;pose proof(mu _ (m _ look))as l;pose proof(mu _ (m _ shifted))as sh;rewrite !fact_rename in c,l,sh.
 pose proof(mu _ (m _ raw_room))as rp;pose proof(mu _ (m _ edge_room))as rv;cbn [rename_formula]in rp,rv;rewrite !Allocate.images_ren in rp,rv.
 pose(sc:=ArithmeticLookupScope.scope_lookup _ _ _ _ _ _ _ _ _ (reflexive I(Bank.source W))s
  (ArithmeticOffsetSubstitutionSetup.source_model _ _ bank)c l).
 pose(co:=ArithmeticOffsetSubstitutionSetup.coherence_conditions I F bank).
 pose proof(mu _ (ArithmeticTermTowerBounds.increasing 1024 J(rn f q)))as up.
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ up s(ArithmeticOffsetSubstitutionSetup.target_model I F bank)sh).
 pose(done:=Offsets.next I F _ _ Zero _ _ bank(amount I W)sc(Offsets.start I F _ _ bank sc)copy).
 exact(Mixed.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ co)
  (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ co)d o rp rv done).
Qed.
Theorem at_schedule G q R P S V K n D i X Y z
 (src:derives G(raw q R))(dst:derives G(raw P S))(obs:derives G(graph V P S K))
 (fee:le G(it Schedule.levels q)z)(step:le G z P)(cap:le G(Space.width q P)V)
 (ctx:derives G(row q R Context[n;D]))(tail:derives G(row q R Lookup[D;i;X]))
 (sh:derives G(row q R Shift[Zero;X;Y])):derives G(edge V K Zero(Succ Zero)X Y).
Proof.
 pose(fits:=transitive _ _ _ _ (paid _ _ _ fee)step).
 exact(from_shift _ _ _ _ _ _ _ _ _ _ _ _ src dst obs fits
  (transitive _ _ _ _ fits(transitive _ _ _ _ (Space.raw_room _ _ _)cap))ctx tail sh).
Qed.
Print Assumptions from_shift.
Print Assumptions at_schedule.
