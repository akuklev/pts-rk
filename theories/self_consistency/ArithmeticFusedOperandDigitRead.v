(** A normal digit of an operand history is its endpoint. The whole
    recorded history gives a read of the substituted operand to that
    digit, including at arbitrary interior positions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticLambdaWorkerProfile
 ArithmeticGuardedJointHistoryReturn ArithmeticFusedHigherNormalDigit ArithmeticFusedMarkedOperandHistory ArithmeticParallelPassObservation
 ArithmeticProjectedRawInput ArithmeticNeutralTraceReadback ArithmeticFusedPaidFiringRead ArithmeticFusedPaidCopyBounds ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticConstructedStandardReadbackSyntax ArithmeticFactTransport ArithmeticDomainSyntax.
Module ArithmeticFusedOperandDigitRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Opaque iterate.

Theorem terminal G M p n x last len L j y (mm:derives G(conditions M))(fp:derives G(frame p))
 (loc:derives G(pos p n x last len L j y))(normal:derives G(nf M n y)):derives G(Eq last y).
Proof.
 pose(h:=and_left _ _ _ loc). pose(fit:=and_left _ _ _ (and_right _ _ _ loc)).
 pose(tail:=ArithmeticLambdaWorkerProfile.trim G(p 0)(p 5)n L j y last
   (transitive _ _ _ _ fit(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ h))
   (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)(and_right _ _ _ (and_right _ _ _ loc))
   (ArithmeticNormalHistoryTraversal.shorten _ _ _ _ _ _ _ fit(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ h))).
 eapply(ArithmeticGuardedJointHistoryReturn.open_prefix G p n y last j _ tail).
 intros J f m K walk.
 pose(fixed0:=ArithmeticFusedHigherNormalDigit.at_digit J(rename_parameters f M)(rr f p)(rn f n)(rn f y)(rn f last)(rn f j)K Zero
   ltac:(lift m mm conditions_rename)ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)walk(zero _ _)).
 exact(ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ walk)fixed0).
Qed.

Lemma prefix_to_digit G M p n x last len L j y (mm:derives G(conditions M))(fp:derives G(frame p))
 (loc:derives G(pos p n x last len L j y))(normal:derives G(nf M n y)):derives G(prefix(p 0)(p 5)n x y len).
Proof.
 pose(e:=terminal _ _ _ _ _ _ _ _ _ _ mm fp loc normal). pose(h:=and_left _ _ _ loc).
 apply ArithmeticLambdaWorkerProfile.prefix_value with(P:=L).
 apply and_intro;[field h|apply and_intro;[field h|apply and_intro;[|field h]]].
 eapply ArithmeticLambdaWorkerProfile.digit_value;[exact e|exact(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)].
Qed.

Definition receipt G N M p v n x last len L j y Z (mn:derives G(conditions N))(mm:derives G(conditions M))(fp:derives G(frame p))
 (loc:derives G(pos p n x last len L j y))(normal:derives G(nf N n y))(sx:sc G n x)
 (nn:derives G(Le n(iterate 256 v)))(xx:derives G(Le x(iterate 256 v)))(yy:derives G(Le y(iterate 301 v)))
 (fits:derives G(Le x(p 0)))(budget:derives G(fee p len v))
 (bs:derives G(Le(iterate 1100 v)(syntax_bound M)))(bn:derives G(Le(iterate 1100 v)(normal_bound M)))
 (use:forall J f d,mv G J f->derives J(Le d(iterate 1100(rn f v)))->derives J(read(rename_parameters f M)(rn f n)(rn f x)d(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(walk:=prefix_to_digit _ _ _ _ _ _ _ _ _ _ mn fp loc normal).
 pose(package0:=ArithmeticNeutralTraceReadback.read _ _ _ _ _ _ _ _ fp mn normal sx nn xx fits walk).
 pose(hi:=transitive _ _ _ _ nn(height_monotone 256 301 ltac:(lia)G v)).
 pose(paid:=ArithmeticNeutralTraceReadback.price _ _ _ _ _ _ hi yy budget).
 eapply(ArithmeticFusedPaidFiringRead.open_paid _ _ _ _ _ _ _ _ mm package0 paid bs bn).
 intros J f d m lim rd;rewrite iterate_rename in lim;exact(use J f d m lim rd).
Qed.

Theorem physical G N M p v n x last len L j y Z (mn:derives G(conditions N))(mm:derives G(conditions M))(fp:derives G(frame p))
 (loc:derives G(pos p n x last len L j y))(normal:derives G(nf N n y))(sx:sc G n x)
 (nn:derives G(Le n v))(fits:derives G(Le x(p 0)))(budget:derives G(fee p len v))
 (bs:derives G(Le(iterate 1752 v)(syntax_bound M)))(bn:derives G(Le(iterate 1752 v)(normal_bound M)))
 (use:forall J f d,mv G J f->derives J(Le d(iterate 1752(rn f v)))->derives J(read(rename_parameters f M)(rn f n)(rn f x)d(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(w:=iterate 652 v).
 pose(bounds:=ArithmeticFusedPaidCopyBounds.position G p n x last len L j y v(and_left _ _ _ budget)loc).
 pose(h:=and_left _ _ _ loc).
 pose(funds:=ArithmeticFusedPaidCopyBounds.cost G p len len v budget(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ h)).
 eapply(receipt G N M p w n x last len L j y Z mn mm fp loc normal sx).
 - eapply transitive;[exact nn|unfold w;eapply transitive;apply increasing].
 - eapply transitive;[exact(and_left _ _ _ bounds)|apply increasing].
 - eapply transitive;[exact(and_right _ _ _ bounds)|apply increasing].
 - exact fits.
 - exact funds.
 - change 1752 with (1100+652) in bs;rewrite iterate_add in bs;exact bs.
 - change 1752 with (1100+652) in bn;rewrite iterate_add in bn;exact bn.
 - intros J g d m lim rd;unfold w in lim;rewrite iterate_rename,<-iterate_add in lim;exact(use J g d m lim rd).
Qed.
End ArithmeticFusedOperandDigitRead.
Print Assumptions ArithmeticFusedOperandDigitRead.terminal.
Print Assumptions ArithmeticFusedOperandDigitRead.physical.
