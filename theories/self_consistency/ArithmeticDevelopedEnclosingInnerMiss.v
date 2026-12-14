(** Buy the second enclosing application when the preceding right endpoint
    exposes a lambda with a missed variable at the head of its body. The
    next right endpoint can itself be a lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds
 ArithmeticFusedZeroHead ArithmeticFusedZeroSelection ArithmeticCapturedBinderRows ArithmeticFusedCalleeReceipt
 ArithmeticFusedCalleeReadNormal ArithmeticTypedSourcePackets ArithmeticDevelopedEnclosingVariablePayment
 ArithmeticDevelopedEnclosingNextPurchase ArithmeticDevelopedEnclosingVariableSpine ArithmeticDevelopedEnclosingSpineReads
 ArithmeticDevelopedEnclosingApplicationPayment ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedEnclosingMissedSpine
 ArithmeticDevelopedEnclosingSiblingCall ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint
 ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticDevelopedEnclosingInnerMiss.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation app:=(binary TApp). Local Abbreviation vt:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation charged:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation price:=ArithmeticDevelopedEnclosingApplicationPayment.price. Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap.
Local Abbreviation buy:=ArithmeticDevelopedEnclosingVariablePayment.purchase. Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base.
Local Abbreviation hit Q i:=(fact(syntax_table Q)(Succ(syntax_bound Q))Natural[i;Zero]).
Local Abbreviation response:=ArithmeticDevelopedEnclosingVariableSpine.response. Local Abbreviation req:=ArithmeticDevelopedEnclosingVariableSpine.request.
Local Abbreviation term0:=ArithmeticDevelopedEnclosingMissedSpine.subject. Local Abbreviation final:=ArithmeticDevelopedEnclosingMissedSpine.final.
Local Abbreviation assemble:=ArithmeticDevelopedEnclosingMissedSpine.assemble. Local Abbreviation jobs:=ArithmeticDevelopedEnclosingSpineReads.scheduled.
Local Abbreviation size:=ArithmeticDevelopedEnclosingNextPurchase.size. Local Abbreviation room:=ArithmeticDevelopedEnclosingNextPurchase.room.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

(** Read both endpoints in one funded checker. Normality of the binder
    body follows from the first read. Every right row of its variable
    spine is reconstructed from a raw computation and a subject read. *)
Theorem at_body G Q H M S n V X raw1 d1 raw2 d2 A i x tail
 (cells:=x::tail)(body:=assemble term0(vt i)cells)(v:=base n X i(term0 x))
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mm:derives G(conditions M))(ms:derives G(conditions S))
 (previous:derives G(rd Q n raw1 d1 V))(next:derives G(rd H n raw2 d2 X))(capacity:derives G(room M n V X))
 (shape:derives G(Eq V(lam A body)))(miss:derives G(Not(hit S i)))
 (syntax_room:derives G(Le(it 306 v)(syntax_bound S)))(normal_room:derives G(Le(it 306 v)(normal_bound S)))
 (scheduled:jobs G S n X cells):buy G(final S cells)n X body.
Proof.
 pose(w:=size n V X).
 assert(dn:derives G(Le n w))by(unfold w,size,ArithmeticFusedZeroSelection.sum;ArithmeticFusedZeroSelection.pick).
 assert(dv:derives G(Le V w))by(unfold w,size,ArithmeticFusedZeroSelection.sum;ArithmeticFusedZeroSelection.pick).
 assert(dx:derives G(Le X w))by(unfold w,size,ArithmeticFusedZeroSelection.sum;ArithmeticFusedZeroSelection.pick).
 pose(top:=ArithmeticTermTowerBounds.height_monotone 128 306 ltac:(lia) G w).
 pose(sy:=transitive _ _ _ _ top(and_left _ _ _ capacity));pose(au:=transitive _ _ _ _ top(and_right _ _ _ capacity)).
 pose(nv:=ArithmeticFusedCalleeReadNormal.from_read G Q M w n raw1 d1 V mq mm sy au dn dv previous).
 pose(nx:=ArithmeticFusedCalleeReadNormal.from_read G H M w n raw2 d2 X mh mm sy au dn dx next).
 assert(whole:derives G(nf M n(lam A body)))by(eapply ArithmeticFactTransport.transport;[|exact nv];eqs).
 pose(nb:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A body mm whole).
 pose(rows:=ArithmeticDevelopedEnclosingSpineReads.at_rows G M M n X cells mm mm nx S(vt i)ms nb scheduled).
 intros W go;eapply(ArithmeticDevelopedEnclosingMissedSpine.at_miss G M M S n X i x tail W mm mm ms nx nb syntax_room normal_room miss rows).
 intros J f F d more left neutral paid;exact(go J f _ more paid).
Qed.

Local Lemma receipt_request G Q R P n c j V X A b y
 (sh:derives G(Eq V(lam A b)))(paid:derives G(charged P(normal_bound P)n X b y)):req G Q R P n c j V X.
Proof.
 intros J f A1 b1 m _ _ found.
 pose proof(m _ sh)as known;cbn[rename_formula]in known;rewrite ArithmeticBinaryConstructors.binary_rename in known.
 pose(same:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ known)found)).
 apply(ArithmeticDevelopedEnclosingSiblingCall.at_equal J(rm f P)(rn f n)(rn f X)(rn f b)b1 same).
 intros W use;pose proof(m _ paid)as p;rewrite ArithmeticFusedCalleeReceipt.priced_ren in p.
 eapply(ArithmeticFusedCalleeReceipt.open_pair _ _ _ _ _ _ _ W p);intros B g raw0 d more br bd pair.
 eapply(use B g _ more);exact(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ raw0 d br bd pair).
Qed.

Theorem at_bought G Q R H P N n z c a j y V k t raw2 d2 X A b
 (mh:derives G(conditions H))(mp:derives G(conditions P))(mn:derives G(conditions N))
 (cash:derives G(price N(cap H(normal_bound P))))(first:derives G(charged H k n z(app(vt c)a)y))
 (found:derives G(response Q R c j y V))(right:derives G(row H n Zero z t raw2 d2 X))
 (shape:derives G(Eq V(lam A b)))(inner:buy G P n X b):buy G N n z(app(app(vt c)a)t).
Proof.
 intros W go;eapply(inner W);intros J f w m paid.
 pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof(m _ cash)as bill;unfold price in bill;rewrite ArithmeticDevelopedEnclosingReplay.price_ren,ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in bill.
 pose proof(m _ first)as old;rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in old.
 eapply(ArithmeticDevelopedEnclosingVariableSpine.at_next J(rm f Q)(rm f R)(rm f H)(rm f P)(rm f N)
  (rn f n)(rn f z)(rn f c)(rn f a)(rn f j)(rn f y)(rn f V)(rn f k)(rn f t)(rn f raw2)(rn f d2)(rn f X)
  ltac:(lift m mh conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m mn conditions_rename)bill old
  ltac:(lift m found ArithmeticDevelopedEnclosingVariableSpine.response_ren)ltac:(lift m right ArithmeticCapturedBinderRows.row_ren)
  (receipt_request J(rm f Q)(rm f R)(rm f P)(rn f n)(rn f c)(rn f j)(rn f V)(rn f X)(rn f A)(rn f b)w sh paid)(rename_formula f W)).
 intros B g out more p;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go B _ out(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)).
 rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in p.
 change (normal_bound(rm f N))with(rn f(normal_bound N))in p;repeat rewrite rename_term_comp in p;exact p.
Qed.

Local Lemma receiver_model G n X cells:forall S,derives G(conditions S)->jobs G S n X cells->derives G(conditions(final S cells)).
Proof.
 induction cells as[|x tail ih];intros S ms schedule;[exact ms|].
 destruct schedule as[model[_[_[_[_ after]]]]];exact(ih _ model after).
Qed.

Theorem at_next G Q R H M S N n z c a j y V k t raw1 d1 raw2 d2 X A i x tail
 (cells:=x::tail)(body:=assemble term0(vt i)cells)(P:=final S cells)(v:=base n X i(term0 x))
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mm:derives G(conditions M))(ms:derives G(conditions S))(mn:derives G(conditions N))
 (cash:derives G(price N(cap H(normal_bound P))))(first:derives G(charged H k n z(app(vt c)a)y))
 (found:derives G(response Q R c j y V))(previous:derives G(rd Q n raw1 d1 V))(right:derives G(row H n Zero z t raw2 d2 X))
 (capacity:derives G(room M n V X))(shape:derives G(Eq V(lam A body)))(miss:derives G(Not(hit S i)))
 (syntax_room:derives G(Le(it 306 v)(syntax_bound S)))(normal_room:derives G(Le(it 306 v)(normal_bound S)))
 (scheduled:jobs G S n X cells):buy G N n z(app(app(vt c)a)t).
Proof.
 pose(mp:=receiver_model G n X cells S ms scheduled).
 exact(at_bought G Q R H P N n z c a j y V k t raw2 d2 X A body mh mp mn cash first found right shape
   (at_body G Q H M S n V X raw1 d1 raw2 d2 A i x tail mq mh mm ms previous(and_right _ _ _ right)capacity shape miss syntax_room normal_room scheduled)).
Qed.
End ArithmeticDevelopedEnclosingInnerMiss.
Print Assumptions ArithmeticDevelopedEnclosingInnerMiss.at_body.
Print Assumptions ArithmeticDevelopedEnclosingInnerMiss.at_bought.
Print Assumptions ArithmeticDevelopedEnclosingInnerMiss.at_next.
