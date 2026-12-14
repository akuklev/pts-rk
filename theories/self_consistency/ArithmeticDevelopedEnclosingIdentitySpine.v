(** The enclosing operator selects a lambda whose body selects its own
    argument. Construct the positive firing at the first application from
    these two original lookups. The returned argument can have any syntax,
    and its physical substitution can still reduce before the return. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticFusedZeroSelection ArithmeticFusedZeroHead ArithmeticFusedCalleeReceipt
 ArithmeticCapturedBinderRows ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds
 ArithmeticNormalizedProgram ArithmeticSourceSubstitutionReadbackPrice ArithmeticSelectedSubstitutionLeaves ArithmeticFusedCalleeReadNormal
 ArithmeticDevelopedEnclosingApplicationPayment ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedEnclosingSiblingCall ArithmeticDevelopedEnclosingMissedSpine
 ArithmeticDevelopedEnclosingSpineReads ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint ArithmeticSelectedStampWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingPayment
 ArithmeticTypedSourceTransfer ArithmeticLiftedPassAgreementEffects ArithmeticDevelopedSignedEnclosingReturn ArithmeticWorkerBodyParallelProgram
 ArithmeticFusedFixedStandardRead ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedReturnGradeInduction ArithmeticDevelopedEnclosingContinuation
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCapturedLowerEntry ArithmeticTypedSourcePackets.
Module ArithmeticDevelopedEnclosingIdentitySpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation vt:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation charged:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation price:=ArithmeticDevelopedEnclosingApplicationPayment.price. Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation nl t:=(Not(ArithmeticTypedEnvironmentSyntax.lambda t)).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Definition width n u j:=sum[n;u;vt j].
Definition room K n u j:=And(Le(it 306(width n u j))(syntax_bound K))(Le(it 306(width n u j))(normal_bound K)).
Record selected G j:=Selected {
 bound:term; table0:term; original:derives G(model bound table0(Succ bound));
 number0:derives G(fact table0(Succ bound)Natural[j;Zero]) }.

(** Construct the substitution and trace of the selected binder, with its
    literal endpoint, in the checker that pays for this call. *)
Theorem at_number G O M K n u j (mo:derives G(conditions O))(mm:derives G(conditions M))(mk:derives G(conditions K))
 (nt:derives G(nf O(Succ n)(vt j)))(nu:derives G(nf M n u))(sel:selected G j)(cash:derives G(room K n u j)):
 derives G(charged K(normal_bound K)n u(vt j)u).
Proof.
 destruct sel as[B R mr num].
 pose(b:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[Succ n;vt j]1 nt).
 assert(tree:derives G(ArithmeticBinderSkeletonCertified.pure(normal_bound O)(vt j)))by(eapply(ArithmeticBinderSkeletonCertified.leaf G(normal_bound O)true j);
   eapply transitive;[exact b|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]).
 eapply(ArithmeticFusedBinderClassifierRows.fixed G K O M(normal_bound O)(width n u j)n Zero u(vt j)_ mk mo mm nu nt b tree(zero _ _)).
 - unfold width;ArithmeticFusedZeroSelection.pick.
 - unfold width;ArithmeticFusedZeroSelection.pick.
 - unfold width;ArithmeticFusedZeroSelection.pick.
 - exact(and_left _ _ _ cash).
 - exact(and_right _ _ _ cash).
 - intros J f y d more pair;rewrite ArithmeticArgumentPruning.unary_rename in pair.
   pose(mk1:=ltac:(lift more mk conditions_rename):derives J(conditions(rename_parameters f K))).
   pose(e:=ArithmeticSelectedSubstitutionLeaves.selected_cross J(rn f B)(rn f R)(syntax_bound(rename_parameters f K))(syntax_table(rename_parameters f K))
    (rn f j)(rn f u)y ltac:(lift more mr model_rename)(original_model _ _ mk1)ltac:(lift more num fact_rename)(and_left _ _ _ pair)).
   rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticArgumentPruning.unary_rename.
   assert(read1:derives J(ArithmeticTypedSourcePackets.read(rename_parameters f K)(rn f n)y d(rn f u)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ pair)];eqs).
   eapply(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ y d);[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 read1)|
    exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 read1)|apply and_intro;[exact(and_left _ _ _ pair)|exact read1]].
Qed.

Theorem at_first G O M Q R H n z A j c a raw0 d V
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (nt:derives G(nf O(Succ n)(vt c)))(nz:derives G(nf M n z))(shape:derives G(Eq z(lam A(vt j))))
 (outer:selected G c)(inner:selected G j)(cq:derives G(room Q n z c))(cr:derives G(room R n V j))
 (cash:derives G(price H(cap Q(normal_bound R))))(kid:derives G(row Q n Zero z a raw0 d V)):
 derives G(charged H(normal_bound H)n z(app(vt c)a)V).
Proof.
 pose(v:=width n V j).
 assert(nv:derives G(nf R n V)).
 { eapply(ArithmeticFusedCalleeReadNormal.from_read G Q R v n raw0 d V mq mr).
   - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 128 306 ltac:(lia))|exact(and_left _ _ _ cr)].
   - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 128 306 ltac:(lia))|exact(and_right _ _ _ cr)].
   - unfold v,width;ArithmeticFusedZeroSelection.pick.
   - unfold v,width;ArithmeticFusedZeroSelection.pick.
   - exact(and_right _ _ _ kid). }
 assert(nz1:derives G(nf M n(lam A(vt j))))by(eapply ArithmeticFactTransport.transport;[|exact nz];eqs).
 pose(body:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A(vt j)mm nz1).
 pose(sub:=at_number G M R R n V j mm mr mr body nv inner cr).
 pose(seed:=at_number G O M Q n z c mo mm mq nt nz outer cq).
 eapply(ArithmeticFusedCalleeReceipt.open_pair G Q(normal_bound Q)n z(vt c)z _ seed).
 intros J f l e more _ _ left;rewrite ArithmeticArgumentPruning.unary_rename in left.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(more _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in sh.
 pose proof(more _ sub)as paid;rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticArgumentPruning.unary_rename in paid.
 pose proof(more _ cash)as bill;unfold price in bill;rewrite ArithmeticDevelopedEnclosingReplay.price_ren,ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in bill.
 apply(ArithmeticDevelopedEnclosingSiblingCall.at_radius J(rename_parameters f H)(it 2202(cap(rename_parameters f Q)(rn f(normal_bound R))))).
 exact(ArithmeticDevelopedEnclosingApplicationPayment.at_lambda J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f H)
  (rn f n)(rn f z)(vt(rn f c))(rn f a)l e(rn f z)(rn f raw0)(rn f d)(rn f V)(rn f A)(vt(rn f j))(rn f V)
  ltac:(lift more mq conditions_rename)ltac:(lift more mr conditions_rename)ltac:(lift more mh conditions_rename)bill left ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)sh paid).
Qed.
Local Abbreviation assemble:=ArithmeticDevelopedEnclosingMissedSpine.assemble. Local Abbreviation final:=ArithmeticDevelopedEnclosingMissedSpine.final.
Local Abbreviation subject:=ArithmeticDevelopedEnclosingMissedSpine.subject. Local Abbreviation outcome:=ArithmeticDevelopedEnclosingMissedSpine.outcome.
Local Abbreviation scheduled:=ArithmeticDevelopedEnclosingSpineReads.scheduled.

Definition continuation G (tail:list ArithmeticDevelopedEnclosingMissedSpine.argument) V:Type:=
 match tail with []=>unit|_::_=>derives G(nl V) end.

(** The first firing returns the read endpoint of its actual right child.
    If that value is neutral, every remaining enclosing application is a
    neutral application to its own independently observed right endpoint. *)
Theorem at_tail G O M Q R H n z A j c a raw0 d V tail (body:=assemble subject(app(vt c)a)tail)
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (nt:derives G(nf O(Succ n)body))(nz:derives G(nf M n z))(shape:derives G(Eq z(lam A(vt j))))
 (outer:selected G c)(inner:selected G j)(cq:derives G(room Q n z c))(cr:derives G(room R n V j))
 (cash:derives G(price H(cap Q(normal_bound R))))(kid:derives G(row Q n Zero z a raw0 d V))
 (rest:scheduled G H n z tail)(next:continuation G tail V):
 derives G(charged(final H tail)(normal_bound(final H tail))n z body(assemble outcome V tail)).
Proof.
 pose(np:=ArithmeticDevelopedEnclosingMissedSpine.head_normal G O(Succ n)tail mo(app(vt c)a)nt).
 pose(nc:=ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo np).
 pose(paid:=at_first G O M Q R H n z A j c a raw0 d V mo mm mq mr mh nc nz shape outer inner cq cr cash kid).
 destruct tail as[|x xs];[exact paid|].
 exact(ArithmeticDevelopedEnclosingSpineReads.after_charge G O M H n z(app(vt c)a)V(normal_bound H)(x::xs)mo mm mh nz nt rest paid next).
Qed.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Lemma ret_ren K L n D x C r a b i j g w h y f:rename_formula f(ret K L n D x C r a b i j g w h y)=
 ret(rename_parameters f K)(rename_parameters f L)(rn f n)(rn f D)(rn f x)(rn f C)(rr f r)(rn f a)(rn f b)(rn f i)(rn f j)(rn f g)(rn f w)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.

(** Restore the two source applications and the marked outer sibling.
    Build the first right row from its raw computation and its actual
    subject clock, then replay the stored whole in the physical checker. *)
Theorem at_kept G X K L O Q R H N F0 U q st n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A j raw0 d V tail
 child mark phys mark1 whole mark2 l Z (M:=obs X)(body:=assemble subject(app(vt c)a)tail)(Y:=assemble outcome V tail)(P:=final H tail)
 (total:=ArithmeticDevelopedEnclosingReplay.budget n whole ann body z l(o 8)(normal_bound P)(normal_bound P))
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (mf:derives G(conditions F0))(mu:derives G(conditions U))(ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(po:derives G(inc P O))
 (cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price P O))(fund:derives G(ArithmeticDevelopedEnclosingContinuation.price U total))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (shape:derives G(Eq z(lam A(vt j))))(sc:selected G c)(sj:selected G j)(cq:derives G(room Q n z c))(cr:derives G(room R n V j))
 (cash:derives G(price H(cap Q(normal_bound R))))(raw:ArithmeticDevelopedEnclosingSpineReads.recorded G z a raw0)
 (clock:ArithmeticDevelopedEnclosingSpineReads.clocked G Q n raw0 d V)
 (bound0:derives G(Le(it 153(ArithmeticDevelopedEnclosingSpineReads.width n z a))(syntax_bound Q)))
 (rest:scheduled G H n z tail)(next:continuation G tail V)
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (frame:ArithmeticDevelopedSignedEnclosingReturn.placement G q(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead)st n child mark z(o 12)phys mark1 whole mark2)
 (left:derives G(fee F0 l n phys endpoint))(ih:derives G(prior O N(o 9)))
 (go:forall J f u h,mv G J f->derives J(fee(rename_parameters f U)(it 2202(rn f total))(rn f n)(rn f whole)(rn f Y))->
   derives J(ret(rename_parameters f O)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)(rn f ann)(rn f body)
     (rn f(o 3))(rn f(o 5))(rn f(o 9))u h(rn f Y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(nz:=and_right _ _ _ (and_left _ _ _ src)).
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body mm mo ko lo so inner outer prev head).
 pose(nt:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ binder))))).
 pose(np:=ArithmeticDevelopedEnclosingMissedSpine.head_normal G O(Succ n)tail mo(app(vt c)a)nt).
 pose(na:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo np).
 pose(kid:=ArithmeticDevelopedEnclosingSpineReads.at_clock G O M Q n z a raw0 d V mo mm mq na nz raw clock bound0).
 pose(bought:=at_tail G O M Q R H n z A j c a raw0 d V tail mo mm mq mr mh nt nz shape sc sj cq cr cash kid rest next).
 pose(inputs:=ArithmeticDevelopedEnclosingSpineReads.at_rows G O M n z tail mo mm nz H(app(vt c)a)mh nt rest).
 pose(mp:=ArithmeticDevelopedEnclosingMissedSpine.final_model G n z tail H mh inputs).
 pose(right:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z T o(st 8)(st 10)mm outer valid
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 pose(fe:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(pe:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(stored:derives G(Eq(app phys(st 8))whole))by(eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact fe|apply eq_reflexivity]|exact pe]).
 eapply(ArithmeticFusedCalleeReceipt.open_pair G P(normal_bound P)n z body Y Z bought).
 intros J f u h more bu bh pair.
 pose(paid:=ArithmeticFusedCalleeReceipt.pack J(rename_parameters f P)(rn f(normal_bound P))(rn f n)(rn f z)(rn f body)(rn f Y)u h bu bh pair).
 pose proof(more _ outer)as src1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src1.
 pose proof(more _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof(more _ stored)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 apply(go J f u h more).
 - unfold total;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren.
   eapply(ArithmeticDevelopedEnclosingContinuation.at_booked J(rename_parameters f F0)(rename_parameters f M)(rename_parameters f P)(rename_parameters f U)
    (rn f n)(rn f phys)(rn f(st 8))(rn f whole)(rn f endpoint)(rn f ann)(rn f body)(rn f z)(rn f l)(rn f(o 8))(rn f(normal_bound P))(rn f Y)(rn f(normal_bound P))).
   + lift more mf conditions_rename.
   + lift more mm conditions_rename.
   + lift more mp conditions_rename.
   + lift more mu conditions_rename.
   + pose proof(more _ fund)as pay;rewrite ArithmeticDevelopedEnclosingContinuation.price_ren in pay;unfold total in pay;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren in pay;exact pay.
   + lift more left ArithmeticFusedFixedStandardRead.receipt_ren.
   + exact sh.
   + lift more right ArithmeticTypedSourcePackets.read_rename.
   + exact eq.
   + exact paid.
   + apply reflexive.
   + exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ pair)).
 - exact(ArithmeticDevelopedEnclosingOperator.at_application J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f K)(rename_parameters f L)
   (rename_parameters f O)(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f z)(rn f C)(rn f T)(rr f r)(rr f o)
   (rn f a0)(rn f b0)(rn f i0)(rn f j0)(rn f g0)(rn f w0)(rn f h0)(rn f endpoint)(rn f ann)(rn f body)u h(rn f Y)
   ltac:(lift more mm conditions_rename)ltac:(lift more mo conditions_rename)ltac:(lift more mp conditions_rename)
   ltac:(lift more ko ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more lo ArithmeticTypedSourceTransfer.includes_rename)
   ltac:(lift more so ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more po ArithmeticTypedSourceTransfer.includes_rename)
   ltac:(lift more cost ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)src1
   ltac:(lift more prev ret_ren)sh pair ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.
End ArithmeticDevelopedEnclosingIdentitySpine.
Print Assumptions ArithmeticDevelopedEnclosingIdentitySpine.at_number.
Print Assumptions ArithmeticDevelopedEnclosingIdentitySpine.at_first.
Print Assumptions ArithmeticDevelopedEnclosingIdentitySpine.at_tail.
Print Assumptions ArithmeticDevelopedEnclosingIdentitySpine.at_kept.
