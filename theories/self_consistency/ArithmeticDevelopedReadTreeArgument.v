(** The original argument typing supplies the scope and serialization of its
    replacement and of the unique raw child named by its purchased read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticDevelopedTypingClockOffset ArithmeticDevelopedTypingReadClock
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedReadTreeTypingHistory ArithmeticDevelopedReadTreeScope ArithmeticProjectedRawInput
 ArithmeticSubstitutionCrossModel ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeWitness ArithmeticDomainSyntax
 ArithmeticSourceModelWitnesses ArithmeticFactTransport ArithmeticRankStampNodes ArithmeticCallBounds.
Module ArithmeticDevelopedReadTreeArgument.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation it:=iterate. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Opaque iterate.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs. Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap.
Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record. Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation both K n x:=(And(fact(syntax_table K)(Succ(syntax_bound K))Scope[n;x])(fact(syntax_table K)(Succ(syntax_bound K))Code[x])).
Definition fields K v n u raw:=And(both K n u)(And(both K n raw)(Le raw(it 174 v))).
Lemma fields_ren K v n u raw f:rename_formula f(fields K v n u raw)=fields(rm f K)(rn f v)(rn f n)(rn f u)(rn f raw).
Proof. unfold fields;cbn[rename_formula];rewrite !fact_rename,iterate_rename;reflexivity. Qed.
Theorem at_read G Q K F T R b v r j n k E D u a U raw d y (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(state:derives G(input Q M F v r(cap Q)j n k E D u a U))
 (row:derives G(rec true K v n k u a raw d y)):derives G(fields K v n u raw).
Proof.
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state)));pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed))qb).
 pose(us:=transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ state))(monotone 21 _ _ _ qb)).
 eapply(ArithmeticDevelopedReadTreeTypingHistory.with_scoped_raw G Q K F T R b v r j n k E D u a U v _ res state qb).
 intros J f z more sc sc_a val;rewrite fields_ren;rewrite iterate_rename in val.
 pose proof(more _ (ArithmeticFusedPathDeclarationProductRanks.compact res))as mk;rewrite conditions_rename in mk.
 pose proof(more _ fund)as cash;rewrite ArithmeticDevelopedCompactPackage.funded_ren in cash.
 pose proof(more _ row)as r0;rewrite ArithmeticDevelopedReadTreeWitness.rec_ren in r0.
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique J _ _ _ _ (rn f k)(rn f u)(rn f a)z(rn f raw)
 (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ val)(original_model _ _ mk)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ val)(and_left _ _ _ r0)).
 pose proof(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ val)as small.
 change(derives J(Le z(it 174(rn f v))))in small.
 pose(depth:=transitive _ _ _ _ (more _ nn)(increasing 174 J(rn f v))).
 pose(zf:=ArithmeticDevelopedReadTreeScope.both J(rm f K)(rn f v)(rn f n)z mk cash(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ val)depth small).
 apply and_intro.
 - eapply ArithmeticDevelopedReadTreeScope.both;[exact mk|exact cash|exact sc|exact depth|].
   pose proof(more _ us)as h;cbn[rename_formula]in h;rewrite iterate_rename in h;eapply transitive;[exact h|apply height_monotone;lia].
 - apply and_intro;[apply and_intro|exact(left_equality _ _ _ _ eq0 small)].
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ zf)];repeat first[split|apply eq_reflexivity|exact eq0|exact tt].
   + eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ zf)];repeat first[split|apply eq_reflexivity|exact eq0|exact tt].
Qed.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Lemma input_ren Q M F v r limit j n k E D u a U f:rename_formula f(input Q M F v r limit j n k E D u a U)=
 input(rm f Q)(rm f M)(rf f F)(rn f v)(rr f r)(rn f limit)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f a)(rn f U).
Proof. unfold input;cbn[rename_formula];rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticFusedPathDeclarationApplicationSource.observed_ren;reflexivity. Qed.
Theorem use G Q K F T R b v r j n k E D u a U goal (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(state:derives G(input Q M F v r(cap Q)j n k E D u a U))
 (receipt:derives G(result true K v n k u a))
 (go:forall J f raw d y,ArithmeticSourceModelWitnesses.extends G J f->
  derives J(rec true(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f a)raw d y)->
  derives J(fields(rm f K)(rn f v)(rn f n)(rn f u)raw)->derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ receipt);intros J f raw d y more row;eapply(go J f raw d y more row).
 pose proof(more _ state)as point;rewrite input_ren,ArithmeticDevelopedTypingClockOffset.cap_ren in point.
 eapply(at_read J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f a)(rn f U)raw d y
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res));[|exact point|exact row].
 pose proof(more _ fund)as z;rewrite ArithmeticDevelopedCompactPackage.funded_ren in z;exact z.
Qed.
End ArithmeticDevelopedReadTreeArgument.
Print Assumptions ArithmeticDevelopedReadTreeArgument.at_read.
