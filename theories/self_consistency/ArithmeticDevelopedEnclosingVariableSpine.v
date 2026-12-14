(** Inspect both original substitutions at a variable-headed enclosing call
    with a variable-bodied lambda sibling. A further positive head forces
    both zero lookups and is literally the normalized first right child. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedEnclosingIdentitySpine ArithmeticRankedSubstitutionVariable
 ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticTypedLiftFresh ArithmeticFusedSpineImages ArithmeticTypedApplication ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticDevelopedEnclosingVariableSpine.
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
Local Abbreviation width:=ArithmeticDevelopedEnclosingIdentitySpine.width. Local Abbreviation room:=ArithmeticDevelopedEnclosingIdentitySpine.room.
Local Abbreviation hit Q j:=(fact(syntax_table Q)(Succ(syntax_bound Q))Natural[j;Zero]).
Local Abbreviation lam0:=ArithmeticTypedEnvironmentSyntax.lambda.
Definition response Q R c j y V:=Imp(lam0 y)(And(hit Q c)(And(hit R j)(Eq y V))).
Lemma width_ren n u j f:rn f(width n u j)=width(rn f n)(rn f u)(rn f j).
Proof. unfold width,ArithmeticDevelopedEnclosingIdentitySpine.width,sum;cbn[fold_right rename_term];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma room_ren K n u j f:rename_formula f(room K n u j)=room(rename_parameters f K)(rn f n)(rn f u)(rn f j).
Proof. unfold room,ArithmeticDevelopedEnclosingIdentitySpine.room;cbn[rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename,width_ren;reflexivity. Qed.
Lemma response_ren Q R c j y V f:rename_formula f(response Q R c j y V)=response(rename_parameters f Q)(rename_parameters f R)(rn f c)(rn f j)(rn f y)(rn f V).
Proof. unfold response;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,!fact_rename;reflexivity. Qed.
Local Ltac bill m h:=let v:=fresh in pose proof(m _ h)as v;unfold price in v;rewrite ArithmeticDevelopedEnclosingReplay.price_ren,ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in v;exact v.
Local Ltac variable_row m h:=let v:=fresh in pose proof(m _ h)as v;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in v;exact v.
Local Ltac lambda_shape m h:=let v:=fresh in pose proof(m _ h)as v;cbn[rename_formula]in v;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in v;exact v.
Local Ltac normal_var m h:=let v:=fresh in pose proof(m _ h)as v;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticArgumentPruning.unary_rename in v;exact v.
Local Lemma lookup G O M K n u j Z (mo:derives G(conditions O))(mm:derives G(conditions M))(mk:derives G(conditions K))
 (nt:derives G(nf O(Succ n)(vt j)))(nu:derives G(nf M n u))(cash:derives G(room K n u j))
 (go:forall J f y d,mv G J f->derives J(row(rename_parameters f K)(rn f n)Zero(rn f u)(vt(rn f j))y d y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(b:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[Succ n;vt j]1 nt).
 assert(tree:derives G(ArithmeticBinderSkeletonCertified.pure(normal_bound O)(vt j)))by(eapply(ArithmeticBinderSkeletonCertified.leaf G(normal_bound O)true j);
   eapply transitive;[exact b|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]).
 eapply(ArithmeticFusedBinderClassifierRows.fixed G K O M(normal_bound O)(width n u j)n Zero u(vt j)_ mk mo mm nu nt b tree(zero _ _)).
 - unfold width;ArithmeticFusedZeroSelection.pick.
 - unfold width;ArithmeticFusedZeroSelection.pick.
 - unfold width;ArithmeticFusedZeroSelection.pick.
 - exact(and_left _ _ _ cash).
 - exact(and_right _ _ _ cash).
 - intros J f y d more pair;rewrite ArithmeticArgumentPruning.unary_rename in pair;exact(go J f y d more pair).
Qed.

Lemma at_value G R n V j Y e (mr:derives G(conditions R))(sub:derives G(row R n Zero V(vt j)Y e Y)):
 derives G(Imp(lam0 Y)(And(hit R j)(Eq Y V))).
Proof.
 eapply(ArithmeticRankedSubstitutionVariable.view G(syntax_bound R)(syntax_table R)Zero V j Y _(original_model _ _ mr)(and_left _ _ _ sub)).
 - intros J f k more eq0;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,fact_rename.
   pose(no:=ArithmeticFusedSpineImages.transfer _ _ _ (symmetry _ _ _ eq0)(ArithmeticTypedLiftFresh.variable_not_lambda _ k)).
   apply imp_intro;apply false_elim;eapply imp_elim;[apply under;exact no|apply here].
 - intros J f more num same;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,fact_rename.
   apply imp_intro;apply under;apply and_intro;[exact num|apply symmetry;exact same].
Qed.

Definition answer G Q R H n z c a j V Z:=forall J f y,mv G J f->
 derives J(charged(rename_parameters f H)(rn f(normal_bound H))(rn f n)(rn f z)(app(vt(rn f c))(rn f a))y)->
 derives J(response(rename_parameters f Q)(rename_parameters f R)(rn f c)(rn f j)y(rn f V))->derives J(rename_formula f Z).

Theorem at_rows G Q R H n z A j c a raw0 d V F l Y e Z
 (mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (shape:derives G(Eq z(lam A(vt j))))(cash:derives G(price H(cap Q(normal_bound R))))
 (left:derives G(row Q n Zero z(vt c)F l F))(kid:derives G(row Q n Zero z a raw0 d V))(sub:derives G(row R n Zero V(vt j)Y e Y))
 (go:answer G Q R H n z c a j V Z):derives G Z.
Proof.
 pose(rd:=and_right _ _ _ sub).
 pose(paid:=ArithmeticFusedCalleeReceipt.pack G R(normal_bound R)n V(vt j)Y Y e(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 rd)
   (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 rd)sub).
 eapply(ArithmeticRankedSubstitutionVariable.view G(syntax_bound Q)(syntax_table Q)Zero z c F Z(original_model _ _ mq)(and_left _ _ _ left)).
 - intros J f k more eq0.
   pose(no:=ArithmeticFusedSpineImages.transfer _ _ _ (symmetry _ _ _ eq0)(ArithmeticTypedLiftFresh.variable_not_lambda _ k)).
   pose(val:=ArithmeticDevelopedEnclosingApplicationPayment.at_neutral J(rename_parameters f Q)(rename_parameters f H)(rn f(normal_bound R))
    (rn f n)(rn f z)(vt(rn f c))(rn f a)(rn f F)(rn f l)(rn f F)(rn f raw0)(rn f d)(rn f V)
    ltac:(lift more mq conditions_rename)ltac:(lift more mh conditions_rename)ltac:(bill more cash)ltac:(variable_row more left)ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)no).
   apply(go J f(app(rn f F)(rn f V))more);[exact(ArithmeticDevelopedEnclosingSiblingCall.at_radius _ _ _ _ _ _ _ val)|].
   apply imp_intro;apply false_elim;eapply imp_elim;[apply under;apply ArithmeticTypedApplication.not_lambda|apply here].
 - intros J f more num same.
   pose(sh:=ltac:(lambda_shape more shape):derives J(Eq(rn f z)(lam(rn f A)(vt(rn f j))))).
   pose proof(more _ paid)as p;rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticArgumentPruning.unary_rename in p.
   pose(val:=ArithmeticDevelopedEnclosingApplicationPayment.at_lambda J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f H)
    (rn f n)(rn f z)(vt(rn f c))(rn f a)(rn f F)(rn f l)(rn f F)(rn f raw0)(rn f d)(rn f V)(rn f A)(vt(rn f j))(rn f Y)
    ltac:(lift more mq conditions_rename)ltac:(lift more mr conditions_rename)ltac:(lift more mh conditions_rename)ltac:(bill more cash)
    ltac:(variable_row more left)ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)(transitivity _ _ _ _ (symmetry _ _ _ same)sh)p).
   apply(go J f(rn f Y)more);[exact(ArithmeticDevelopedEnclosingSiblingCall.at_radius _ _ _ _ _ _ _ val)|].
   pose(result:=at_value J(rename_parameters f R)(rn f n)(rn f V)(rn f j)(rn f Y)(rn f e)ltac:(lift more mr conditions_rename)ltac:(variable_row more sub)).
   apply imp_intro;apply and_intro;[apply under;exact num|eapply imp_elim;[apply under;exact result|apply here]].
Qed.
Local Lemma advance G J f Q R H n z c a j V Z(m:mv G J f)(go:answer G Q R H n z c a j V Z):
 answer J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f H)(rn f n)(rn f z)(rn f c)(rn f a)(rn f j)(rn f V)(rename_formula f Z).
Proof.
 intros B g y more paid found;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go B _ y(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)).
 - change (normal_bound(rename_parameters f H)) with (rn f(normal_bound H)) in paid;rewrite ArithmeticCapturedBetaEndpoint.model_comp in paid;repeat rewrite rename_term_comp in paid;exact paid.
 - rewrite !ArithmeticCapturedBetaEndpoint.model_comp in found;repeat rewrite rename_term_comp in found;exact found.
Qed.

Local Lemma with_body G M Q R H n z A j c a raw0 d V F l Z
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (body:derives G(nf M(Succ n)(vt j)))(nv:derives G(nf R n V))(shape:derives G(Eq z(lam A(vt j))))
 (cr:derives G(room R n V j))(cash:derives G(price H(cap Q(normal_bound R))))
 (left:derives G(row Q n Zero z(vt c)F l F))(kid:derives G(row Q n Zero z a raw0 d V))(go:answer G Q R H n z c a j V Z):derives G Z.
Proof.
 eapply(lookup G M R R n V j Z mm mr mr body nv cr);intros J f Y e more sub.
 eapply(at_rows J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f H)(rn f n)(rn f z)(rn f A)(rn f j)(rn f c)(rn f a)(rn f raw0)(rn f d)(rn f V)
   (rn f F)(rn f l)Y e(rename_formula f Z)ltac:(lift more mq conditions_rename)ltac:(lift more mr conditions_rename)ltac:(lift more mh conditions_rename)
   ltac:(lambda_shape more shape)ltac:(bill more cash)ltac:(variable_row more left)ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)sub).
 exact(advance G J f Q R H n z c a j V Z more go).
Qed.
(** Both variable lookups are computed from their actual normal inputs.
    The physical right substitution can have distinct raw and read values. *)
Theorem at_first G O M Q R H n z A j c a raw0 d V Z
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (nt:derives G(nf O(Succ n)(vt c)))(nz:derives G(nf M n z))(shape:derives G(Eq z(lam A(vt j))))
 (cq:derives G(room Q n z c))(cr:derives G(room R n V j))(cash:derives G(price H(cap Q(normal_bound R))))
 (kid:derives G(row Q n Zero z a raw0 d V))(go:answer G Q R H n z c a j V Z):derives G Z.
Proof.
 pose(v:=width n V j).
 assert(nv:derives G(nf R n V)).
 { eapply(ArithmeticFusedCalleeReadNormal.from_read G Q R v n raw0 d V mq mr).
   - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 128 306 ltac:(lia))|exact(and_left _ _ _ cr)].
   - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 128 306 ltac:(lia))|exact(and_right _ _ _ cr)].
   - unfold v,width,ArithmeticDevelopedEnclosingIdentitySpine.width;ArithmeticFusedZeroSelection.pick.
   - unfold v,width,ArithmeticDevelopedEnclosingIdentitySpine.width;ArithmeticFusedZeroSelection.pick.
   - exact(and_right _ _ _ kid). }
 assert(nz1:derives G(nf M n(lam A(vt j))))by(eapply ArithmeticFactTransport.transport;[|exact nz];eqs).
 pose(body:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A(vt j)mm nz1).
 eapply(lookup G O M Q n z c Z mo mm mq nt nz cq);intros J f F l more left.
 eapply(with_body J(rename_parameters f M)(rename_parameters f Q)(rename_parameters f R)(rename_parameters f H)
  (rn f n)(rn f z)(rn f A)(rn f j)(rn f c)(rn f a)(rn f raw0)(rn f d)(rn f V)F l(rename_formula f Z)
  ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more mr conditions_rename)ltac:(lift more mh conditions_rename)
  ltac:(normal_var more body)ltac:(lift more nv ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lambda_shape more shape)ltac:(lift more cr room_ren)
  ltac:(bill more cash)left ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)).
 exact(advance G J f Q R H n z c a j V Z more go).
Qed.

Local Abbreviation assemble:=ArithmeticDevelopedEnclosingMissedSpine.assemble. Local Abbreviation final:=ArithmeticDevelopedEnclosingMissedSpine.final.
Local Abbreviation subject:=ArithmeticDevelopedEnclosingMissedSpine.subject. Local Abbreviation outcome:=ArithmeticDevelopedEnclosingMissedSpine.outcome.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.

(** Only the two registered sources, the actual preceding return and the
    right child's physical observation supply the semantic inputs here. *)
Theorem at_source G X K L O Q R H n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A j raw0 d V tail Z
 (M:=obs X)(body:=assemble subject(app(vt c)a)tail)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (shape:derives G(Eq z(lam A(vt j))))(cq:derives G(room Q n z c))(cr:derives G(room R n V j))(cash:derives G(price H(cap Q(normal_bound R))))
 (raw:ArithmeticDevelopedEnclosingSpineReads.recorded G z a raw0)(clock:ArithmeticDevelopedEnclosingSpineReads.clocked G Q n raw0 d V)
 (bound0:derives G(Le(it 153(ArithmeticDevelopedEnclosingSpineReads.width n z a))(syntax_bound Q)))
 (go:answer G Q R H n z c a j V Z):derives G Z.
Proof.
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(nz:=and_right _ _ _ (and_left _ _ _ src)).
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body mm mo ko lo so inner outer prev head).
 pose(nt:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ binder))))).
 pose(np:=ArithmeticDevelopedEnclosingMissedSpine.head_normal G O(Succ n)tail mo(app(vt c)a)nt).
 pose(nc:=ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo np).
 pose(na:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo np).
 exact(at_first G O M Q R H n z A j c a raw0 d V Z mo mm mq mr mh nc nz shape cq cr cash
  (ArithmeticDevelopedEnclosingSpineReads.at_clock G O M Q n z a raw0 d V mo mm mq na nz raw clock bound0)go).
Qed.

Definition positive Q R c j V:=And(hit Q c)(And(hit R j)(lam0 V)).
Theorem at_tail G Q R H n z c a j y V k tail
 (first:derives G(charged H k n z(app(vt c)a)y))(result:derives G(response Q R c j y V))
 (jobs:ArithmeticDevelopedEnclosingMissedSpine.ready G H n z tail)(exclude:match tail with []=>unit|_::_=>derives G(Not(positive Q R c j V))end):
 derives G(charged(final H tail)(normal_bound(final H tail))n z(assemble subject(app(vt c)a)tail)(assemble outcome y tail)).
Proof.
 destruct tail as[|x xs];[exact(ArithmeticDevelopedEnclosingSiblingCall.at_radius _ _ _ _ _ _ _ first)|].
 eapply(ArithmeticDevelopedEnclosingMissedSpine.from_charge G H n z(app(vt c)a)y k(x::xs)jobs first).
 apply imp_intro;pose(h:=here G(lam0 y)).
 pose(found:=imp_elim _ _ _ (under _ _ _ result)h).
 eapply imp_elim;[apply under;exact exclude|].
 apply and_intro;[exact(and_left _ _ _ found)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ found))|]].
 exact(ArithmeticTypedShiftLambda.shape_equal _ y V(and_right _ _ _ (and_right _ _ _ found))h).
Qed.
Local Abbreviation purchase:=ArithmeticDevelopedEnclosingVariablePayment.purchase.
Definition request G Q R P n c j V X:=forall B f A b,mv G B f->derives B(hit(rename_parameters f Q)(rn f c))->
 derives B(hit(rename_parameters f R)(rn f j))->derives B(Eq(rn f V)(lam A b))->purchase B(rename_parameters f P)(rn f n)(rn f X)b.

Local Lemma booking G J f Q R P n c j y V X(m:mv G J f)(found:derives G(response Q R c j y V))(rec:request G Q R P n c j V X):
 ArithmeticDevelopedEnclosingApplicationPayment.booking J(rename_parameters f P)(rn f n)(rn f X)(rn f y).
Proof.
 intros B g A b Z more sh use;rewrite rename_term_comp in sh.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more);pose(fg:=fun i=>g(f i)).
 pose proof(both _ found)as response0;rewrite response_ren in response0.
 pose(islam:=ArithmeticTypedShiftLambda.shape_equal B _ _ (symmetry _ _ _ sh)(ArithmeticTypedEnvironment.lambda_intro B A b)).
 pose(pos:=imp_elim _ _ _ response0 islam).
 pose(sel:=and_right _ _ _ pos).
 pose(pay:=rec B fg A b both(and_left _ _ _ pos)(and_left _ _ _ sel)(transitivity _ _ _ _ (symmetry _ _ _ (and_right _ _ _ sel))sh)).
 eapply(pay Z);intros E h w last result;apply(use E h w last).
 rewrite !ArithmeticCapturedBetaEndpoint.model_comp;repeat rewrite rename_term_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in result;repeat rewrite rename_term_comp in result.
 change (normal_bound(rename_parameters fg P))with(rn fg(normal_bound P))in result;rewrite rename_term_comp in result.
 change (normal_bound(rename_parameters f P))with(rn f(normal_bound P));rewrite rename_term_comp;exact result.
Qed.

(** Enter the next application itself. A positive payment is requested
    only at the exposed binder of V and with that next right endpoint X. *)
Theorem at_next G Q R H P N n z c a j y V k t raw0 d X
 (mh:derives G(conditions H))(mp:derives G(conditions P))(mn:derives G(conditions N))
 (cash:derives G(price N(cap H(normal_bound P))))(first:derives G(charged H k n z(app(vt c)a)y))
 (found:derives G(response Q R c j y V))(right:derives G(row H n Zero z t raw0 d X))(rec:request G Q R P n c j V X):
 purchase G N n z(app(app(vt c)a)t).
Proof.
 intros Z go;eapply(ArithmeticFusedCalleeReceipt.open_pair G H k n z(app(vt c)a)y Z first).
 intros J f u e m _ _ left;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in left.
 eapply(ArithmeticDevelopedEnclosingApplicationPayment.at_children J(rename_parameters f H)(rename_parameters f P)(rename_parameters f N)
  (rn f n)(rn f z)(app(vt(rn f c))(rn f a))(rn f t)u e(rn f y)(rn f raw0)(rn f d)(rn f X)(rename_formula f Z)
  ltac:(lift m mh conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m mn conditions_rename)ltac:(bill m cash)left
  ltac:(lift m right ArithmeticCapturedBinderRows.row_ren)(booking G J f Q R P n c j y V X m found rec)).
 intros B g w more got;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go B _ w(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)).
 rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose(rad:=ArithmeticDevelopedEnclosingSiblingCall.at_radius _ _ _ _ _ _ _ got).
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in rad;repeat rewrite rename_term_comp in rad;exact rad.
Qed.
End ArithmeticDevelopedEnclosingVariableSpine.
Print Assumptions ArithmeticDevelopedEnclosingVariableSpine.at_value.
Print Assumptions ArithmeticDevelopedEnclosingVariableSpine.at_rows.
Print Assumptions ArithmeticDevelopedEnclosingVariableSpine.at_first.
Print Assumptions ArithmeticDevelopedEnclosingVariableSpine.at_source.
Print Assumptions ArithmeticDevelopedEnclosingVariableSpine.at_tail.
Print Assumptions ArithmeticDevelopedEnclosingVariableSpine.at_next.
