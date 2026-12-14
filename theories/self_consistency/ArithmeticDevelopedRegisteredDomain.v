(** Read the stored declaration at the selected original variable. When
    the initial insertion is zero the caller domain and codomain each
    have a certified weakening from the physical lambda's product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetSetup ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationTransport ArithmeticTypedSourcePackets ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent
 ArithmeticFusedPathDeclarationSelectedSpine ArithmeticFusedPathDeclarationSelectedQuery ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedTerminalGrades ArithmeticDevelopedCertifiedShift ArithmeticDevelopedDeclarationLink ArithmeticDevelopedDomainGap
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRegisteredDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation prefix:=ArithmeticSelectedStampWitness.prefixes.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar).
Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation declared:=ArithmeticDevelopedDeclarationLink.declared. Local Abbreviation parts:=ArithmeticDevelopedDomainGap.components.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Lemma at_name G X n k C d N E fn x T o c V A B(mx:derives G(ready X))(link:derives G(declared(obs X)n k C V))
 (path0:derives G(pre(prefix X)(Succ n)C d E))(depth:derives G(Eq(Add(Succ n)d)N))
 (old:derives G(orig X N E fn x T o))(head:derives G(Eq fn(var c)))(idx:derives G(num(obs X)c(Add k d)))(z:derives G(Eq d Zero))
 (product:derives G(Eq V(pi A B))):derives G(parts k A B(o 0)(o 1)).
Proof.
 eapply(ArithmeticDevelopedDeclarationLink.open_link G(obs X)n k C V _ link);intros J f Y g more data;rewrite ArithmeticDevelopedDomainGap.components_ren.
 pose proof(more _ head)as hd;cbn[rename_formula]in hd;rewrite ArithmeticArgumentPruning.unary_rename in hd.
 assert(ck:derives J(ready(rx f X)))by(lift more mx ArithmeticSelectedStampLeaves.ready_ren).
 pose(offset:=ArithmeticFusedPathDeclarationSelectedSpine.local_offset J(rx f X)(rn f n)(rn f k)(rn f C)(rn f d)(rn f N)(rn f E)(rn f fn)(rn f x)(rn f T)(rr f o)(rn f c)Y g
 ck(and_left _ _ _ data)(and_left _ _ _ (and_right _ _ _ data))ltac:(lift more path0 ArithmeticTypedOffsetPrefix.state_rename)(more _ depth)
 ltac:(lift more old ArithmeticOriginalApplicationOccurrences.origin_ren)hd ltac:(unfold num,ArithmeticTypedSourcePackets.nat_value in idx|-*;lift more idx fact_rename)).
 pose(eq0:=ArithmeticDevelopedDomainGap.identity J(prefix(rx f X))(rn f d)Y(pi(rn f(o 0))(rn f(o 1)))
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ck))))(more _ z)offset).
 eapply ArithmeticDevelopedDomainGap.identify;[exact(and_right _ _ _ (and_right _ _ _ data))| |apply symmetry;exact eq0].
 pose proof(more _ product)as prod;cbn[rename_formula]in prod;rewrite ArithmeticBinaryConstructors.binary_rename in prod;exact prod.
Qed.
Theorem at_choice G X P w d N E c n y fn x T o V A B
 (mx:derives G(ready X))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))(link:derives G(declared(obs X)(w 3)(w 4)(w 1)V))
 (start:derives G(Eq(w 0)(Succ(w 3))))(loc:derives G(pos X P w N E d c n y))(old:derives G(orig X N E fn x T o))
 (chosen:derives G(picked(box w)c fn))(z:derives G(Eq d Zero))(product:derives G(Eq V(pi A B))):derives G(parts(w 4)A B(o 0)(o 1)).
Proof.
 pose(ty:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ old)))).
 pose(st:=and_right _ _ _ loc);pose(pre0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st))).
 pose(inc:=addition_left _ _ _ d start).
 assert(path:derives G(pre(prefix X)(Succ(w 3))(w 1)d E)).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pre0)];eqs|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ pre0))|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))]]].
  eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))];eqs. }
 eapply(ArithmeticFusedPathDeclarationSelectedQuery.named G(obs X)(box w)N E c fn(pi(o 0)(o 1))_ (and_left _ _ _ mx)machine chosen ty).
 intros J f name more head number;rewrite ArithmeticDevelopedDomainGap.components_ren.
 eapply(at_name J(rx f X)(rn f(w 3))(rn f(w 4))(rn f(w 1))(rn f d)(rn f N)(rn f E)(rn f fn)(rn f x)(rn f T)(rr f o)name(rn f V)(rn f A)(rn f B));
 [lift more mx ArithmeticSelectedStampLeaves.ready_ren|lift more link ArithmeticDevelopedDeclarationLink.declared_ren|lift more path ArithmeticTypedOffsetPrefix.state_rename|
 exact(more _ (transitivity _ _ _ _ (symmetry _ _ _ inc)(symmetry _ _ _ (and_left _ _ _ st))))|lift more old ArithmeticOriginalApplicationOccurrences.origin_ren|exact head|
 eapply ArithmeticFactTransport.transport;[|exact number];eqs;exact(more _ (and_left _ _ _ loc))|exact(more _ z)|].
 pose proof(more _ product)as prod;cbn[rename_formula]in prod;rewrite ArithmeticBinaryConstructors.binary_rename in prod;exact prod.
Qed.
Theorem whole G X P w d N E c n y fn x T o V
 (ck:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))
 (law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(loc:derives G(pos X P w N E d c n y))(old:derives G(orig X N E fn x T o))
 (chosen:derives G(picked(box w)c fn))(z:derives G(Eq d Zero)):derives G(ArithmeticDevelopedCertifiedShift.witnessed(w 4)V(pi(o 0)(o 1))).
Proof.
 eapply(ArithmeticDevelopedTerminalGrades.with_input G X P w N E d c n y fn x T o _ ck machine loc old chosen);intros J f name more data.
 rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(src:=ArithmeticDevelopedDeclarationPolicy.apply_at J(rx f X)(rr f w)(ArithmeticDevelopedTerminalGrades.fields(rn f N)(rn f E)(rn f d)name(rr f o))(rn f V)
 ltac:(lift more law ArithmeticDevelopedDeclarationPolicy.law_ren)data(more _ z)).
 exact src.
Qed.
Theorem from_policy G X P w d N E c n y fn x T o V A B
 (ck:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))
 (law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(loc:derives G(pos X P w N E d c n y))(old:derives G(orig X N E fn x T o))
 (chosen:derives G(picked(box w)c fn))(z:derives G(Eq d Zero))(product:derives G(Eq V(pi A B))):derives G(parts(w 4)A B(o 0)(o 1)).
Proof. eapply ArithmeticDevelopedDomainGap.identify;[exact(whole G X P w d N E c n y fn x T o V ck machine law loc old chosen z)|exact product|apply eq_reflexivity]. Qed.
End ArithmeticDevelopedRegisteredDomain.
Print Assumptions ArithmeticDevelopedRegisteredDomain.at_choice.
Print Assumptions ArithmeticDevelopedRegisteredDomain.from_policy.
