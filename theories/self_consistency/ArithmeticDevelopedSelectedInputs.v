(** Source data shared by the two classifier purchases at a selected
    application. All five judgments come from its registered occurrence. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalCopyRules
 ArithmeticSelectedStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses
 ArithmeticBinaryConstructors ArithmeticUniformSweepBetaSource ArithmeticDevelopedPrefixedSpineFrame.
Module ArithmeticDevelopedSelectedInputs.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Record original G X Z P w (a p s:nat->term) fn x W (o:nat->term) l u m g h ux mx:=Original {
 caller:derives G(orig X(Succ(s 1))(a 1)fn x W o);
 parent:derives G(reg X Z P w(addr(s 1)a)(app fn x)l u m W g h);
 parent_path:track G p(a 4)u m(s 1)(phys s)(tag s);
 child:derives G(reg X Z P w(addr(s 1)a)x(o 12)ux mx(o 0)(o 3)(o 13));
 child_path:track G p(a 4)ux mx(s 1)(s 3)(s 5) }.
Arguments Original {G X Z P w a p s fn x W o l u m g h ux mx}.
Lemma later G X Z P w a p s fn x W o l u m g h ux mx J f (move:mv G J f)(data:original G X Z P w a p s fn x W o l u m g h ux mx):
 original J(rx f X)(rn f Z)(rp f P)(rr f w)(rr f a)(rr f p)(rr f s)(rn f fn)(rn f x)(rn f W)(rr f o)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f ux)(rn f mx).
Proof.
 destruct data as [old par path kid side];constructor.
 - lift move old ArithmeticOriginalApplicationOccurrences.origin_ren.
 - pose proof(move _ par)as z;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move path)as z;unfold phys,tag in z;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in z;exact z.
 - pose proof(move _ kid)as z;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in z;exact z.
 - exact(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move side).
Qed.
Arguments later {G X Z P w a p s fn x W o l u m g h ux mx J f} _ _.
End ArithmeticDevelopedSelectedInputs.
Print Assumptions ArithmeticDevelopedSelectedInputs.later.
