(** Buy the second enclosing application from its two right-child reads.
    Both the exposed binder and the next argument are normalized in the
    same chosen payer using only the measured endpoints and the depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticFusedZeroHead ArithmeticFusedZeroSelection ArithmeticCallBounds
 ArithmeticCapturedBinderRows ArithmeticFusedCalleeReceipt ArithmeticFusedCalleeReadNormal ArithmeticTypedSourcePackets ArithmeticBinderSkeletonCertified
 ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedEnclosingSpineDomain ArithmeticDevelopedEnclosingVariableSpine ArithmeticDevelopedEnclosingSpineReads
 ArithmeticDevelopedEnclosingApplicationPayment ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedEnclosingIdentitySpine ArithmeticDevelopedEnclosingOperandTyping
 ArithmeticDevelopedEnclosingMissedSpine ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingPayment ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticTypedSourceTransfer
 ArithmeticFusedExposedCalleeRow ArithmeticFusedReturnGradeInduction ArithmeticFusedCompactVariableOrigin ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedEnclosingNextPurchase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation vt:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation charged:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation price:=ArithmeticDevelopedEnclosingApplicationPayment.price.
Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap. Local Abbreviation buy:=ArithmeticDevelopedEnclosingVariablePayment.purchase.
Local Abbreviation hit Q j:=(fact(syntax_table Q)(Succ(syntax_bound Q))Natural[j;Zero]).
Local Abbreviation response:=ArithmeticDevelopedEnclosingVariableSpine.response. Local Abbreviation req:=ArithmeticDevelopedEnclosingVariableSpine.request.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Definition size n V X:=sum[n;V;X].
Definition room P n V X:=And(Le(it 306(size n V X))(syntax_bound P))(Le(it 306(size n V X))(normal_bound P)).
Lemma size_ren n V X f:rn f(size n V X)=size(rn f n)(rn f V)(rn f X).
Proof. unfold size,sum;reflexivity. Qed.
Lemma room_ren P n V X f:rename_formula f(room P n V X)=room(rename_parameters f P)(rn f n)(rn f V)(rn f X).
Proof. unfold room;cbn[rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename,size_ren;reflexivity. Qed.
Definition residual G Q R P n c j V X:=forall J f A b,mv G J f->derives J(hit(rename_parameters f Q)(rn f c))->
 derives J(hit(rename_parameters f R)(rn f j))->derives J(Eq(rn f V)(lam A b))->
 buy(Not(pure(rn f(normal_bound P))b)::lambda(rn f X)::J)(rename_parameters f P)(rn f n)(rn f X)b.

Theorem at_request G Q R H P n c j V X raw1 d1 raw2 d2
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mp:derives G(conditions P))
 (first:derives G(rd Q n raw1 d1 V))(next:derives G(rd H n raw2 d2 X))(cash:derives G(room P n V X))
 (hard:residual G Q R P n c j V X):req G Q R P n c j V X.
Proof.
 pose(w:=size n V X).
 assert(dn:derives G(Le n w))by(unfold w,size;ArithmeticFusedZeroSelection.pick).
 assert(dv:derives G(Le V w))by(unfold w,size;ArithmeticFusedZeroSelection.pick).
 assert(dx:derives G(Le X w))by(unfold w,size;ArithmeticFusedZeroSelection.pick).
 pose(top:=ArithmeticTermTowerBounds.height_monotone 128 306 ltac:(lia) G w).
 pose(sx:=transitive _ _ _ _ top(and_left _ _ _ cash));pose(sn:=transitive _ _ _ _ top(and_right _ _ _ cash)).
 pose(nv:=ArithmeticFusedCalleeReadNormal.from_read G Q P w n raw1 d1 V mq mp sx sn dn dv first).
 pose(nx:=ArithmeticFusedCalleeReadNormal.from_read G H P w n raw2 d2 X mh mp sx sn dn dx next).
 intros J f A b more sc sj shape.
 pose(p:=ltac:(lift more mp conditions_rename):derives J(conditions(rename_parameters f P))).
 pose proof(more _ nv)as nv1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nv1.
 assert(norm:derives J(nf(rename_parameters f P)(rn f n)(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact nv1];eqs).
 pose(nb:=ArithmeticFusedZeroHead.second J(rename_parameters f P)ArithmeticBinaryConstructors.LamNode(rn f n)A b p norm).
 assert(db:derives J(Le b(rn f w))).
 { eapply transitive;[|exact(more _ dv)];eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact shape|].
   apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound. }
 pose proof(more _ cash)as fee;rewrite room_ren in fee;unfold w in db;rewrite size_ren in db.
 apply(ArithmeticDevelopedEnclosingVariablePayment.at_residual J(rename_parameters f P)(rename_parameters f P)(rename_parameters f P)
   (rn f n)(rn f X)b(size(rn f n)(rn f V)(rn f X))p p p ltac:(lift more nx ArithmeticHereditaryNormalSyntax.normal_rename)nb).
 - pose proof(more _ dn)as h;unfold w in h;cbn[rename_formula]in h;rewrite size_ren in h;exact h.
 - pose proof(more _ dx)as h;unfold w in h;cbn[rename_formula]in h;rewrite size_ren in h;exact h.
 - exact db.
 - exact(and_left _ _ _ fee).
 - exact(and_right _ _ _ fee).
 - exact(hard J f A b more sc sj shape).
Qed.

Theorem at_next G Q R H P N n z c a j y V k t raw1 d1 raw2 d2 X
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mp:derives G(conditions P))(mn:derives G(conditions N))
 (cash:derives G(price N(cap H(normal_bound P))))(room0:derives G(room P n V X))
 (left:derives G(charged H k n z(app(vt c)a)y))(found:derives G(response Q R c j y V))
 (first:derives G(rd Q n raw1 d1 V))(right:derives G(row H n Zero z t raw2 d2 X))(hard:residual G Q R P n c j V X):
 buy G N n z(app(app(vt c)a)t).
Proof. exact(ArithmeticDevelopedEnclosingVariableSpine.at_next G Q R H P N n z c a j y V k t raw2 d2 X mh mp mn cash left found right
 (at_request G Q R H P n c j V X raw1 d1 raw2 d2 mq mh mp first(and_right _ _ _ right)room0 hard)). Qed.

Lemma at_neutral G Q R P n c j V X (no:derives G(Not(lambda X))):residual G Q R P n c j V X.
Proof.
 intros J f A b more sc sj head W go;apply false_elim.
 pose proof(more _ no)as nx;cbn[Not rename_formula]in nx;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nx.
 eapply imp_elim;[do 2 apply under;exact nx|apply under;apply here].
Qed.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned.
Local Abbreviation assemble:=ArithmeticDevelopedEnclosingMissedSpine.assemble. Local Abbreviation term0:=ArithmeticDevelopedEnclosingMissedSpine.subject.
Local Abbreviation raw0:=ArithmeticDevelopedEnclosingMissedSpine.raw_value. Local Abbreviation trace:=ArithmeticDevelopedEnclosingMissedSpine.steps.
Local Abbreviation value:=ArithmeticDevelopedEnclosingMissedSpine.outcome. Local Abbreviation width:=ArithmeticDevelopedEnclosingSpineReads.width.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation product:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.

(** Both registered applications and their marked predecessor identify the
    enclosing binder. For a neutral second right endpoint the second charge
    is constructed even when the first one has returned a lambda. *)
Theorem at_registered G X0 K L O Q R H P N S U n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A j raw1 d1 V cell tail Z
 (M:=obs X0)(X:=value cell)(t:=term0 cell)(body:=assemble term0(app(vt c)a)(cell::tail))
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (mp:derives G(conditions P))(pn:derives G(inc P N))(ms:derives G(conditions S))(mu:derives G(conditions U))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))
 (cost:derives G(ArithmeticFusedExposedCalleeRow.space(ArithmeticDevelopedEnclosingOperandTyping.budget O Q)P))
 (inner:derives G(orig X0 n D fn x C r))(outer:derives G(orig X0 n D(app fn x)z T o))(prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))
 (head:derives G(Eq endpoint(lam ann body)))(shape:derives G(Eq z(lam A(vt j))))
 (cq:derives G(ArithmeticDevelopedEnclosingIdentitySpine.room Q n z c))(cr:derives G(ArithmeticDevelopedEnclosingIdentitySpine.room R n V j))
 (cash:derives G(price H(cap Q(normal_bound R))))(raw:ArithmeticDevelopedEnclosingSpineReads.recorded G z a raw1)
 (clock:ArithmeticDevelopedEnclosingSpineReads.clocked G Q n raw1 d1 V)(limit:derives G(Le(it 153(width n z a))(syntax_bound Q)))
 (ih:derives G(ArithmeticFusedReturnGradeInduction.prior P N(o 9)))
 (right:ArithmeticDevelopedEnclosingSpineReads.recorded G z t(raw0 cell))(clock2:ArithmeticDevelopedEnclosingSpineReads.clocked G H n(raw0 cell)(trace cell)X)
 (limit2:derives G(Le(it 153(width n z t))(syntax_bound H)))(cost2:derives G(price U(cap H(normal_bound S))))(capacity:derives G(room S n V X))
 (neutral:derives G(Not(lambda X)))
 (go:forall J f y,mv G J f->derives J(response(rename_parameters f Q)(rename_parameters f R)(rn f c)(rn f j)y(rn f V))->
  derives J(Imp(lambda y)(And(typed(rename_parameters f N)(rn f n)(rn f D)y(rn f A))(product(rn f A))))->
  buy J(rename_parameters f U)(rn f n)(rn f z)(app(app(vt(rn f c))(rn f a))(rn f t))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(arg:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X0 n D fn x z C T r o mm inner outer).
 pose(nz:=and_right _ _ _ (and_left _ _ _ arg)).
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X0 K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body mm mo ko lo so inner outer prev head).
 pose(norm:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ binder))))).
 pose(np:=ArithmeticDevelopedEnclosingMissedSpine.head_normal G O(Succ n)tail mo(app(app(vt c)a)t)norm).
 pose(nt:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)(app(vt c)a)t mo np).
 pose(kid:=ArithmeticDevelopedEnclosingSpineReads.at_clock G O M H n z t(raw0 cell)(trace cell)X mo mm mh nt nz right clock2 limit2).
 pose(rd1:=ArithmeticDevelopedEnclosingSpineReads.project G Q n raw1 d1 V mq clock).
 eapply(ArithmeticDevelopedEnclosingSpineDomain.at_registered G X0 K L O Q R H P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A j raw1 d1 V(cell::tail)Z
  mm mo mq mr mh mp pn ko lo so cost inner outer prev head shape cq cr cash raw clock limit ih).
 intros J f y more first result known;apply(go J f y more result known).
 pose proof(more _ cost2)as fee;unfold price in fee;rewrite ArithmeticDevelopedEnclosingReplay.price_ren,ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in fee.
 pose proof(more _ neutral)as no;cbn[Not rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no.
 exact(at_next J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f H)(rename_parameters f S)(rename_parameters f U)
  (rn f n)(rn f z)(rn f c)(rn f a)(rn f j)y(rn f V)(rn f(normal_bound H))(rn f t)(rn f raw1)(rn f d1)(rn f(raw0 cell))(rn f(trace cell))(rn f X)
  ltac:(lift more mq conditions_rename)ltac:(lift more mh conditions_rename)ltac:(lift more ms conditions_rename)ltac:(lift more mu conditions_rename)
  fee ltac:(lift more capacity room_ren)first result ltac:(lift more rd1 ArithmeticTypedSourcePackets.read_rename)ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)
  (at_neutral J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f S)(rn f n)(rn f c)(rn f j)(rn f V)(rn f X)no)).
Qed.
End ArithmeticDevelopedEnclosingNextPurchase.
Print Assumptions ArithmeticDevelopedEnclosingNextPurchase.at_request.
Print Assumptions ArithmeticDevelopedEnclosingNextPurchase.at_next.
Print Assumptions ArithmeticDevelopedEnclosingNextPurchase.at_neutral.
Print Assumptions ArithmeticDevelopedEnclosingNextPurchase.at_registered.
