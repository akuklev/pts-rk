(** An application with a retained variable head can spend its predecessor
    reads immediately. Every remaining original application supplies strict
    descent at its own domain grade and its original classifier judgment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticBinaryConstructors ArithmeticParallelPassObservation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedReadFiringGrades ArithmeticFusedBinderOperatorOrigin ArithmeticTypedProductGrades ArithmeticNeutralSpineGrade
 ArithmeticDevelopedReadTreeApplicationSource ArithmeticDevelopedReadTreeVariableSpine ArithmeticDevelopedReadTreeWitness
 ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeNeutralApplication ArithmeticDevelopedReadTreeClock
 ArithmeticDevelopedTypingClockOffset ArithmeticDevelopedTypingReadClock ArithmeticDevelopedCompactPackage ArithmeticTypingRowDescent
 ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters.
Module ArithmeticDevelopedReadTreeGradedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation place:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation paid:=ArithmeticFusedBinderOperatorOrigin.paid. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation app:=(binary TApp).
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record.
Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room. Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap.
Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line. Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Lemma under_room G H K v n k u F a (s:room G K v n k u F a):room(H::G)K v n k u F a.
Proof. destruct s;constructor;apply under;assumption. Qed.

Definition alternatives K M v n k u fn a E W i l grade:=Or(result true K v n k u(app fn a))(paid M n E W i l grade).
Lemma alternatives_ren K M v n k u fn a E W i l grade f:rename_formula f(alternatives K M v n k u fn a E W i l grade)=
 alternatives(rm f K)(rm f M)(rn f v)(rn f n)(rn f k)(rn f u)(rn f fn)(rn f a)(rn f E)(rn f W)(rn f i)(rn f l)(rn f grade).
Proof. unfold alternatives,paid;cbn[rename_formula];rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticTypedProductGrades.bounds_rename,ArithmeticNeutralSpineGrade.priced_ren;reflexivity. Qed.

Lemma at_rows G Q K F T R b v r j n k E D u fn a W U V ca i cb l raw script fee (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(scene:derives G(place Q F v r n k E D u))(age:derives G(Le j(low Q)))
 (normal:derives G(nf M(Succ n)(app fn a)))(source:derives G(mix Q M j(Succ n)E fn a W U V ca i cb l raw script fee))
 (space:room G K v n k u fn a)(left:derives G(result true K v n k u fn))(right:derives G(result true K v n k u a)):
 derives G(alternatives K M v n k u fn a E W i l(r 8)).
Proof.
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ left);intros J f fr d z more row0;rewrite alternatives_ren.
 pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 pose proof(more _ normal)as norm;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in norm.
 pose(ch:=ArithmeticFusedReadFiringGrades.signed_choice J(rm f Q)(rm f K)(rm f M)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r)
  (rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f j)(rn f fn)(rn f a)(rn f W)(rn f U)(rn f V)(rn f ca)(rn f i)(rn f cb)(rn f l)
  (rn f raw)(rn f script)(rn f fee)fr fr rs ltac:(lift more scene ArithmeticFusedOperandScene.scene_ren)(more _ age)norm
  ltac:(lift more source ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)(and_left _ _ _ row0)(reflexive J fr)).
 eapply or_elim;[exact ch|apply or_right,here|apply or_left].
 eapply(ArithmeticDevelopedReadTreeVariableSpine.application _ true (rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f fn)(rn f a)fr d z fr
   (under_room _ _ _ _ _ _ _ _ _ (ArithmeticDevelopedReadTreeNeutralApplication.later more space)));
   [apply under;exact row0|apply under;lift more right ArithmeticDevelopedReadTreeWitness.result_ren|apply here].
Qed.

Theorem at_original G Q K F T R b v r j n k E D u fn a W goal (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(cost:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (previous:derives G(tick Q K M F v r(cap Q)j))(point:derives G(input Q M F v r(cap Q)(Succ j)n k E D u(app fn a)W))
 (go:forall J f U V ca i cb l raw script fee,ext G J f->
   derives J(mix(rm f Q)(rm f M)(rn f j)(Succ(rn f n))(rn f E)(rn f fn)(rn f a)(rn f W)U V ca i cb l raw script fee)->
   room J(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f fn)(rn f a)->
   derives J(result true(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f fn))->
   derives J(result true(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f a))->
   derives J(alternatives(rm f K)(rm f M)(rn f v)(rn f n)(rn f k)(rn f u)(rn f fn)(rn f a)(rn f E)(rn f W)i l(rn f(r 8)))->
   derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticDevelopedReadTreeApplicationSource.at_rule G Q K F T R b v r j n k E D u fn a W goal res cost previous point).
 intros J f U V ca i cb l raw script fee more source space op arg right.
 pose proof(more _ previous)as prev;rewrite ArithmeticDevelopedReadTreeClock.line_ren,ArithmeticDevelopedTypingClockOffset.cap_ren in prev.
 pose(left:=ArithmeticDevelopedReadTreeClock.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prev op).
 apply(go J f U V ca i cb l raw script fee more source space left right).
 pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 pose proof(more _ (and_right _ _ _ (and_left _ _ _ old)))as norm;
   rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in norm.
 eapply(at_rows J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)
   (rn f fn)(rn f a)(rn f W)U V ca i cb l raw script fee
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)
   (and_left _ _ _ op)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op)))norm source space left right).
Qed.
End ArithmeticDevelopedReadTreeGradedApplication.
Print Assumptions ArithmeticDevelopedReadTreeGradedApplication.at_original.
