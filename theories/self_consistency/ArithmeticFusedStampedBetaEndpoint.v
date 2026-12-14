(** Discharge the generated substitution in the original source destination
    when the exposed callee's domain has grade at most one. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticSourceTypedEndpoint
 ArithmeticFusedStampedBetaEntry ArithmeticFusedCopiedBetaFactors ArithmeticCapturedDependentApplication ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry
 ArithmeticGuardedCapturedOne ArithmeticFusedReturnGradeInduction ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationAllocation ArithmeticFusedResidentDestinationRoom ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticCapturedInnerReadCases.
Module ArithmeticFusedStampedBetaEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation one:=(Succ Zero). Local Abbreviation rn:=rename_term. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Abbreviation pi:=(binary TPi). Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation reserve:=ArithmeticGuardedCapturedOne.reserve.
Local Abbreviation upper:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows. Local Abbreviation answer:=ArithmeticFusedCopiedBetaFactors.answer.
Local Ltac carry m h:=let p:=fresh in pose proof(m _ h)as p;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in p;exact p.
Local Opaque iterate.

Lemma bounded G M N v s t (mm:derives G(conditions M))(mn:derives G(conditions N))
 (cap:derives G(upper M(iterate 3590 v)))(pr:derives G(reserve N v))(call:derives G(rows M v s t))(small:derives G(Le(s 8)one)):
 derives G(typed N(s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 eapply(ArithmeticCapturedDependentApplication.open_rows G M v s t _ call);intros J g x h y j m old.
 rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof(m _ cap)as c;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in c.
 pose(fit:=height_monotone 3590 3669 ltac:(lia) J(rn g v)).
 eapply(ArithmeticGuardedCapturedOne.result J(rename_parameters g M)(rename_parameters g N)(rn g v)(fun i=>rn g(s i))(rn g t)x h y j);
 [lift m mm conditions_rename|lift m mn conditions_rename|eapply transitive;[exact(and_left _ _ _ c)|exact fit]|
 eapply transitive;[exact(and_right _ _ _ c)|exact fit]|lift m pr ArithmeticGuardedCapturedOne.reserve_ren|exact old|exact(m _ small)].
Qed.

Lemma consume G M N v n D an A C y z ca av cb bv fn (mm:derives G(conditions M))(mn:derives G(conditions N))
 (cap:derives G(upper M(iterate 3590 v)))(pr:derives G(reserve N v))(small:derives G(Le av one)):
 answer G M v n D an A C y z ca av cb bv fn (typed N n D y z cb).
Proof.
 intros J g ann t m shape old;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose(s:=slots(rn g n)(rn g D)(rn g an)(rn g A)(rn g C)(rn g y)(rn g z)(rn g ca)(rn g av)(rn g cb)(rn g bv)).
 exact(bounded J(rename_parameters g M)(rename_parameters g N)(rn g v)s t ltac:(lift m mm conditions_rename)ltac:(lift m mn conditions_rename)
 ltac:(carry m cap)ltac:(lift m pr ArithmeticGuardedCapturedOne.reserve_ren)old(m _ small)).
Qed.

Definition payment G M N av:Type:=(derives G(Le av one)+{i:term & (derives G(ArithmeticFusedReturnGradeInduction.prior M N i)*derives G(Le(Succ av)i))%type})%type.

Lemma paid_return G M N v n D an A C y z ca av cb bv fn (mm:derives G(conditions M))(mn:derives G(conditions N))
 (cap:derives G(upper M(iterate 3590 v)))(pr:derives G(reserve N v))(pay:payment G M N av):
 answer G M v n D an A C y z ca av cb bv fn (typed N n D y z cb).
Proof.
 destruct pay as [small|[i [ih strict]]];[exact(consume G M N v n D an A C y z ca av cb bv fn mm mn cap pr small)|].
 pose(fit:=height_monotone 3590 13669 ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) G v).
 assert(incl:derives G(ArithmeticTypedSourceTransfer.includes M N)).
 {apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mm|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|]].
  apply and_intro;eapply transitive;[exact(and_left _ _ _ cap)|eapply transitive;[exact fit|exact(and_left _ _ _ pr)]|
  exact(and_right _ _ _ cap)|eapply transitive;[exact fit|exact(and_right _ _ _ pr)]]. }
 intros J g ann t m shape rows0;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose(s:=slots(rn g n)(rn g D)(rn g an)(rn g A)(rn g C)(rn g y)(rn g z)(rn g ca)(rn g av)(rn g cb)(rn g bv)).
 exact(ArithmeticFusedReturnGradeInduction.at_lower_row J(rename_parameters g M)(rename_parameters g N)(rn g i)(rn g v)s t
 ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m ih ArithmeticFusedReturnGradeInduction.prior_ren)(m _ strict)rows0).
Qed.

Theorem at_firing_by G Q K N F T R v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A script y w
 (M:=dst F T R)(rs:res G Q K M F T R(wide v)v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))
 (fit:derives G(Le j(low Q)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls:derives G(row K n k u X z d A))(edge:derives G(beta K n fr ar script y w))
 (mn:derives G(conditions N))(pr:derives G(reserve N v))(pay:payment G M N av):
 derives G(typed N n D y A cb).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)))).
 eapply(ArithmeticFusedStampedBetaEntry.at_firing G Q K F T R(wide v)v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A script y w _
 rs prev geo fit src rf ra product kids cls edge).
 exact(paid_return G M N v n D an(l 5)(l 6)y A ca av cb bv fn(ArithmeticFusedPathDeclarationProductRanks.normal rs)mn
 (ArithmeticFusedResidentDestinationRoom.upper G F T R v alloc)pr pay).
Qed.
Theorem at_firing G Q K N F T R v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A script y w
 (M:=dst F T R)(rs:res G Q K M F T R(wide v)v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))
 (fit:derives G(Le j(low Q)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls:derives G(row K n k u X z d A))(edge:derives G(beta K n fr ar script y w))
 (mn:derives G(conditions N))(pr:derives G(reserve N v))(small:derives G(Le av one)):
 derives G(typed N n D y A cb).
Proof.
 exact(at_firing_by G Q K N F T R v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A script y w rs prev geo fit src rf ra product kids cls edge mn pr(inl small)).
Qed.
End ArithmeticFusedStampedBetaEndpoint.
Print Assumptions ArithmeticFusedStampedBetaEndpoint.at_firing.
Print Assumptions ArithmeticFusedStampedBetaEndpoint.at_firing_by.
