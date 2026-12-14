(** At a nested physical return, the enclosing application's earlier
    typing stamp supplies both typed components and the operator's proper
    typing. Identify the callee classifier at its actual operand digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedCalleeProductRead ArithmeticFusedExposedCalleeRow ArithmeticFusedSortGradeInduction ArithmeticFusedMarkedCallee
 ArithmeticSourceBinderOffsets ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent ArithmeticFusedSymbolicOffsetRoot ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticFusedOperandNeutralChildren ArithmeticDevelopedOperandComparison ArithmeticDevelopedClassifierGrades ArithmeticFusedMarkedOperandHistory
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces ArithmeticParallelPassObservation
 ArithmeticProjectedRawInput ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticDiscreteOrder
 ArithmeticRankStampNodes ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedRetainedPaidReturn ArithmeticHereditaryNormalSyntax ArithmeticCapturedDependentApplication.
Module ArithmeticFusedPhysicalCalleePair.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs).
Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation inputs:=ArithmeticFusedMarkedCallee.inputs. Local Abbreviation output:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation loc:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation interface:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation bounds:=ArithmeticFusedCalleeProductRead.bounds. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Opaque iterate.

Lemma copy G K M s t x h y j (inc:derives G(incl K M))(entry:derives G(inputs K s t x h y j)):
 derives G(inputs M s t x h y j).
Proof.
 pose(arg:=and_left _ _ _ entry). pose(rest:=and_right _ _ _ entry).
 unfold inputs,ArithmeticFusedMarkedCallee.inputs,ArithmeticSourceBinderOffsets.input.
 repeat first[solve[eapply ArithmeticCapturedDependentApplication.typed_up;[exact inc|first[field arg|field rest]]]|
 solve[eapply(ArithmeticTypedSourceTransfer.numeric G K M Natural);[exact inc|first[field arg|field rest]]]|
 solve[eapply ArithmeticFusedMarkedCallee.pair_up;[exact inc|field rest]]|apply and_intro].
Qed.

Definition returned M (s:nat->term) t x h y j a b i k:=And(output M s t x h y j)
 (And(ty M(s 0)(s 1)(s 5)(s 6))(And(Eq(s 6)(pi a b))(raw M Maximum[Succ i;k;s 10]))).

Theorem at_predecessor G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 arg ann B cls ca0 av0 cb0 bv0 body xr hr yr jr pass initial last len L ix old new U0 t A0 C0 price terminal dom cod sh root count script rank
 (M:=dst F T R)(c:=slots n D arg ann B fn cls ca0 av0 cb0 bv0)
 (res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))
 (product:derives G(row K n k u(pi U V)xp dp P))(kids:derives G(fields K false n k u U V xp dp P l))(cls0:derives G(row K n k u X z d A))
 (entry:derives G(inputs K c body xr hr yr jr))(pass0:derives G(frame pass))(scope:sc G n initial)(sb:sc G(Succ n)B)
 (pos:derives G(loc pass n initial last len L ix arg))(ad:adv G n B initial old new)
 (path:prod G n U0 t A0 C0 price old terminal dom cod sh)(caller:interface G root n D dom cod(pi(l 5)(l 6))count script(l 5)(l 6)av bv)
 (ih:derives G(prior M rank))(lower:derives G(Le(Succ av0)rank)):derives G(returned M c body xr hr yr jr(l 5)(l 6)av bv).
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(sk:=ArithmeticFusedPathDeclarationProductRanks.ksize res). pose(sq:=ArithmeticFusedPathDeclarationProductRanks.qsize res).
 pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid res). pose(iq:=ArithmeticFusedPathDeclarationProductRanks.incl res).
 assert(ik:derives G(incl K M)).
 {apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mk|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mm|apply and_intro]].
  all:eapply transitive;[field sk|eapply transitive;[apply(height_monotone 1150 3413);lia|field pay]]. }
 pose(obs:=ArithmeticFusedOperandNeutralChildren.at_product G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 res prev geo fit source rf ra product kids cls0).
 pose(got:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry))))).
 pose(shape:=ArithmeticDevelopedOperandComparison.caller G K pass(syntax_bound K)(syntax_table K)n B initial old new U0 t A0 C0 price terminal dom cod sh root D(l 5)(l 6)count script av bv last len L ix arg yr jr cls
 mk pass0 scope sb ad path caller(and_left _ _ _ pos)(and_left _ _ _ (and_right _ _ _ pos))(and_right _ _ _ (and_right _ _ _ pos))
 (original_model _ _ mk)(and_left _ _ _ got)(and_right _ _ _ got)).
 pose(proper:=and_left _ _ _ obs).
 assert(ranks:derives G(grades M n D(l 5)(l 6)ca av cb bv)).
 {apply and_intro;apply and_intro;first[field obs|eapply(ArithmeticTypedSourceTransfer.numeric G Q M Natural _ iq);field source]. }
 pose(typedarg:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ entry))).
 pose(w:=iterate 1200 v). pose(cap:=height_monotone 1150 1200 ltac:(lia)G v).
 pose(fld:=fun i=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible G K n D arg ann i typedarg)(transitive _ _ _ _ (and_right _ _ _ sk)cap)).
 pose(b0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 pose(qnum:=fun u0 v0 (code:derives G(num Q u0 v0))=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G _ _ Natural[u0;v0]1 code))
 (transitive _ _ _ _ (and_left _ _ _ sq)(increasing 1200 G v))).
 pose(readb:=fun t0 h0 z0 (rd:derives G(ArithmeticTypedSourcePackets.read K n t0 h0 z0))=>transitive _ _ _ _
 (ArithmeticSourceSubstitutionReadbackPrice.read_field G K n t0 h0 z0 3 rd)(transitive _ _ _ _ (and_right _ _ _ sk)cap)).
 assert(sz:bounds G w[c 0;c 1;c 2;c 3;c 5;c 6;c 10;av;bv]).
 {intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];first[exact(fld 0)|exact(fld 1)|exact(fld 2)|exact(fld 3)|
 exact(readb _ _ _ (and_right _ _ _ rf))|exact(readb _ _ _ (and_right _ _ _ got))|
 exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G _ _ Natural[cb0;bv0]1 b0))(transitive _ _ _ _ (and_left _ _ _ sk)cap))|
 exact(qnum ca av ltac:(field source))|exact(qnum cb bv ltac:(field source))|destruct i;apply zero]. }
 pose(call:=ArithmeticFusedExposedCalleeRow.at_product G M w c body xr hr yr jr(l 5)(l 6)ca av cb bv rank mm(ArithmeticFusedExposedCalleeRow.at_window G M v pay)sz
 (copy G K M c body xr hr yr jr ik entry)shape ranks ih lower).
 unfold returned;apply and_intro;[exact call|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact proper];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact shape].
 - exact(ArithmeticDevelopedClassifierGrades.formed_row G M c body xr hr yr jr dom cod root(l 5)(l 6)count script av bv mm call caller shape).
Qed.
End ArithmeticFusedPhysicalCalleePair.
Print Assumptions ArithmeticFusedPhysicalCalleePair.at_predecessor.
