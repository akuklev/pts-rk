(** Pay an inner application of the second enclosing frame when the
    next physical right endpoint is a lambda with a variable body.
    Both of the inner variable lookups can select their arguments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticFusedZeroHead
 ArithmeticFusedZeroSelection ArithmeticCapturedBinderRows ArithmeticFusedCalleeReceipt ArithmeticFusedCalleeReadNormal
 ArithmeticTypedSourcePackets ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedEnclosingNextPurchase
 ArithmeticDevelopedEnclosingInnerMiss ArithmeticDevelopedEnclosingVariableSpine ArithmeticDevelopedEnclosingSpineReads
 ArithmeticDevelopedEnclosingApplicationPayment ArithmeticDevelopedEnclosingIdentitySpine.
Module ArithmeticDevelopedEnclosingInnerVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation app:=(binary TApp). Local Abbreviation vt:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation charged:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation price:=ArithmeticDevelopedEnclosingApplicationPayment.price. Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap.
Local Abbreviation buy:=ArithmeticDevelopedEnclosingVariablePayment.purchase. Local Abbreviation response:=ArithmeticDevelopedEnclosingVariableSpine.response.
Local Abbreviation answer:=ArithmeticDevelopedEnclosingVariableSpine.answer.
Local Abbreviation size:=ArithmeticDevelopedEnclosingNextPurchase.size. Local Abbreviation room:=ArithmeticDevelopedEnclosingNextPurchase.room.
Local Abbreviation lookup_room:=ArithmeticDevelopedEnclosingIdentitySpine.room.
Local Abbreviation width:=ArithmeticDevelopedEnclosingSpineReads.width.
Local Abbreviation recorded:=ArithmeticDevelopedEnclosingSpineReads.recorded. Local Abbreviation clocked:=ArithmeticDevelopedEnclosingSpineReads.clocked.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Theorem at_response G Q H M S T P n V X raw1 d1 raw2 d2 A i u B j raw3 d3 Y Z
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mm:derives G(conditions M))
 (ms:derives G(conditions S))(mt:derives G(conditions T))(mp:derives G(conditions P))
 (first:derives G(rd Q n raw1 d1 V))(next:derives G(rd H n raw2 d2 X))(capacity:derives G(room M n V X))
 (callee:derives G(Eq V(lam A(app(vt i)u))))(sibling:derives G(Eq X(lam B(vt j))))
 (inner_raw:recorded G X u raw3)(inner_read:clocked G S n raw3 d3 Y)
 (bound:derives G(Le(it 153(width n X u))(syntax_bound S)))
 (si:derives G(lookup_room S n X i))(tj:derives G(lookup_room T n Y j))(fee:derives G(price P(cap S(normal_bound T))))
 (go:answer G S T P n X i u j Y Z):derives G Z.
Proof.
 pose(w:=size n V X).
 assert(dn:derives G(Le n w))by(unfold w,size,ArithmeticFusedZeroSelection.sum;ArithmeticFusedZeroSelection.pick).
 assert(dv:derives G(Le V w))by(unfold w,size,ArithmeticFusedZeroSelection.sum;ArithmeticFusedZeroSelection.pick).
 assert(dx:derives G(Le X w))by(unfold w,size,ArithmeticFusedZeroSelection.sum;ArithmeticFusedZeroSelection.pick).
 pose(top:=ArithmeticTermTowerBounds.height_monotone 128 306 ltac:(lia) G w).
 pose(sy:=transitive _ _ _ _ top(and_left _ _ _ capacity));pose(au:=transitive _ _ _ _ top(and_right _ _ _ capacity)).
 pose(nv:=ArithmeticFusedCalleeReadNormal.from_read G Q M w n raw1 d1 V mq mm sy au dn dv first).
 pose(nx:=ArithmeticFusedCalleeReadNormal.from_read G H M w n raw2 d2 X mh mm sy au dn dx next).
 assert(whole:derives G(nf M n(lam A(app(vt i)u))))by(eapply ArithmeticFactTransport.transport;[|exact nv];eqs).
 pose(nb:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A(app(vt i)u)mm whole).
 pose(left:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.AppNode(Succ n)(vt i)u mm nb).
 pose(right:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.AppNode(Succ n)(vt i)u mm nb).
 pose(child:=ArithmeticDevelopedEnclosingSpineReads.at_clock G M M S n X u raw3 d3 Y mm mm ms right nx inner_raw inner_read bound).
 exact(ArithmeticDevelopedEnclosingVariableSpine.at_first G M M S T P n X B j i u raw3 d3 Y Z mm mm ms mt mp
   left nx sibling si tj fee child go).
Qed.

Theorem at_body G Q H M S T P n V X raw1 d1 raw2 d2 A i u B j raw3 d3 Y
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mm:derives G(conditions M))
 (ms:derives G(conditions S))(mt:derives G(conditions T))(mp:derives G(conditions P))
 (first:derives G(rd Q n raw1 d1 V))(next:derives G(rd H n raw2 d2 X))(capacity:derives G(room M n V X))
 (callee:derives G(Eq V(lam A(app(vt i)u))))(sibling:derives G(Eq X(lam B(vt j))))
 (inner_raw:recorded G X u raw3)(inner_read:clocked G S n raw3 d3 Y)
 (bound:derives G(Le(it 153(width n X u))(syntax_bound S)))
 (si:derives G(lookup_room S n X i))(tj:derives G(lookup_room T n Y j))(fee:derives G(price P(cap S(normal_bound T)))):
 buy G P n X(app(vt i)u).
Proof.
 intros Z go;eapply(at_response G Q H M S T P n V X raw1 d1 raw2 d2 A i u B j raw3 d3 Y Z mq mh mm ms mt mp
   first next capacity callee sibling inner_raw inner_read bound si tj fee).
 intros J f y more paid selected;apply(go J f y more).
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;exact paid.
Qed.

Theorem at_next G Q R H M S T P N n z c a j y V k t raw1 d1 raw2 d2 X A i u B l raw3 d3 Y
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mm:derives G(conditions M))(ms:derives G(conditions S))
 (mt:derives G(conditions T))(mp:derives G(conditions P))(mn:derives G(conditions N))
 (cash:derives G(price N(cap H(normal_bound P))))(old:derives G(charged H k n z(app(vt c)a)y))
 (found:derives G(response Q R c j y V))(first:derives G(rd Q n raw1 d1 V))(right:derives G(row H n Zero z t raw2 d2 X))
 (capacity:derives G(room M n V X))(callee:derives G(Eq V(lam A(app(vt i)u))))(sibling:derives G(Eq X(lam B(vt l))))
 (inner_raw:recorded G X u raw3)(inner_read:clocked G S n raw3 d3 Y)(bound:derives G(Le(it 153(width n X u))(syntax_bound S)))
 (si:derives G(lookup_room S n X i))(tl:derives G(lookup_room T n Y l))(fee:derives G(price P(cap S(normal_bound T)))):
 buy G N n z(app(app(vt c)a)t).
Proof.
 apply(ArithmeticDevelopedEnclosingInnerMiss.at_bought G Q R H P N n z c a j y V k t raw2 d2 X A(app(vt i)u)mh mp mn cash old found right callee).
 exact(at_body G Q H M S T P n V X raw1 d1 raw2 d2 A i u B l raw3 d3 Y mq mh mm ms mt mp
  first(and_right _ _ _ right)capacity callee sibling inner_raw inner_read bound si tl fee).
Qed.
End ArithmeticDevelopedEnclosingInnerVariable.
Print Assumptions ArithmeticDevelopedEnclosingInnerVariable.at_response.
Print Assumptions ArithmeticDevelopedEnclosingInnerVariable.at_body.
Print Assumptions ArithmeticDevelopedEnclosingInnerVariable.at_next.
