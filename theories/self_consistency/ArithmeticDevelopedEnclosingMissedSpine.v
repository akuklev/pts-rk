(** Pay a variable-headed enclosing body of arbitrary finite spine length.
    Each stored layer gives only its own right substitution/read and the
    receiving checker's numerical capacity. The successive operator rows and
    the final application read are constructed from those fields. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCapturedBinderRows ArithmeticFusedCalleeReceipt ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticDevelopedEnclosingApplicationPayment ArithmeticDevelopedEnclosingReplay ArithmeticTypedApplication ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax
 ArithmeticHereditaryNormalSyntax ArithmeticFusedZeroHead ArithmeticFusedSpineImages ArithmeticTypedLiftFresh ArithmeticRankedSubstitutionVariable
 ArithmeticDevelopedEnclosingOperandEndpoint ArithmeticDevelopedEnclosingVariablePayment ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticTermTowerBounds ArithmeticOrderDeductions
 ArithmeticCapturedLowerEntry ArithmeticDevelopedEnclosingContinuation ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedSignedEnclosingReturn ArithmeticFusedFixedStandardRead ArithmeticFusedReturnGradeInduction ArithmeticFusedSymbolicLambdaReturn ArithmeticLiftedPassAgreementEffects ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticWorkerBodyParallelProgram.
Module ArithmeticDevelopedEnclosingMissedSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation vt:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation nl t:= (Not(ArithmeticTypedEnvironmentSyntax.lambda t)).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation charged:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation price:=ArithmeticDevelopedEnclosingApplicationPayment.price. Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base.
Local Abbreviation hit Q c:=(fact(syntax_table Q)(Succ(syntax_bound Q))Natural[c;Zero]).
Local Opaque ArithmeticTermTowerBounds.iterate.

Record argument:=Argument { receiver:parameters; subject:term; raw_value:term; steps:term; outcome:term }.
Fixpoint final Q (cells:list argument):parameters:=match cells with []=>Q|x::tail=>final(receiver x)tail end.
Fixpoint assemble (field:argument->term)t(cells:list argument):term:=match cells with []=>t|x::tail=>assemble field(app t(field x))tail end.
Fixpoint moved f(field:argument->term)t(cells:list argument):term:=match cells with []=>t|x::tail=>moved f field(app t(rn f(field x)))tail end.
Lemma assemble_ren cells f field:forall t,rn f(assemble field t cells)=moved f field(rn f t)cells.
Proof. induction cells as[|x tail ih];intros t;cbn[assemble moved];[reflexivity|rewrite ih,ArithmeticBinaryConstructors.binary_rename;reflexivity]. Qed.
Lemma moved_ren cells f g field:forall t,rn g(moved f field t cells)=moved(fun i=>g(f i))field(rn g t)cells.
Proof. induction cells as[|x tail ih];intros t;cbn[moved];[reflexivity|rewrite ih,ArithmeticBinaryConstructors.binary_rename,rename_term_comp;reflexivity]. Qed.

(** No hypothesis in a layer mentions its accumulated left read. *)
Fixpoint ready G Q n z(cells:list argument):Type:=match cells with []=>unit|x::tail=>
 (derives G(conditions Q)*(derives G(conditions(receiver x))*(derives G(price(receiver x)(cap Q Zero))*
 (derives G(row Q n Zero z(subject x)(raw_value x)(steps x)(outcome x))*ready G(receiver x)n z tail))))%type end.

Theorem along G n z cells:forall Q,ready G Q n z cells->forall J f s F l d,mv G J f->
 derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)s l d F)->derives J(nl F)->
 derives J(charged(rename_parameters f(final Q cells))(rn f(normal_bound(final Q cells)))(rn f n)(rn f z)
  (moved f subject s cells)(moved f outcome F cells)).
Proof.
 induction cells as[|x tail ih];intros Q inputs J f s F l d m left neutral.
 - cbn[final moved];pose(r:=and_right _ _ _ left).
   exact(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ l d(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 r)
    (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 r)left).
 - destruct inputs as[mq[mk[cash[right rest]]]]. cbn[final moved].
   pose proof(m _ cash)as bill;unfold price in bill;rewrite ArithmeticDevelopedEnclosingReplay.price_ren,ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in bill.
   pose(p:=ArithmeticDevelopedEnclosingApplicationPayment.at_neutral J(rename_parameters f Q)(rename_parameters f(receiver x))Zero(rn f n)(rn f z)s(rn f(subject x))l d F(rn f(raw_value x))(rn f(steps x))(rn f(outcome x))
      ltac:(lift m mq conditions_rename)ltac:(lift m mk conditions_rename)bill left ltac:(lift m right ArithmeticCapturedBinderRows.row_ren)neutral).
   eapply(ArithmeticFusedCalleeReceipt.open_pair J _ _ _ _ _ _ _ p);intros B g raw0 h more _ _ pair.
   rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticCapturedBetaEndpoint.model_comp,!moved_ren,!ArithmeticBinaryConstructors.binary_rename;repeat rewrite rename_term_comp.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticBinaryConstructors.binary_rename in pair;repeat rewrite rename_term_comp in pair.
   eapply(ih(receiver x)rest B _ _ _ raw0 h(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)pair).
   apply ArithmeticTypedApplication.not_lambda.
Qed.

Lemma missed G Q n z c F d (mq:derives G(conditions Q))(left:derives G(row Q n Zero z(vt c)F d F))(miss:derives G(Not(hit Q c))):derives G(nl F).
Proof.
 eapply(ArithmeticRankedSubstitutionVariable.view G(syntax_bound Q)(syntax_table Q)Zero z c F _ (original_model _ _ mq)(and_left _ _ _ left)).
 - intros J f name more copy;cbn[Not rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
   exact(ArithmeticFusedSpineImages.transfer _ _ _ (symmetry _ _ _ copy)(ArithmeticTypedLiftFresh.variable_not_lambda _ name)).
 - intros J f more index same;apply false_elim;eapply imp_elim;[|exact index].
   pose proof(more _ miss)as no;cbn[Not rename_formula]in no;rewrite fact_rename in no;exact no.
Qed.

Lemma head_normal G O n cells (mo:derives G(conditions O)):forall t,derives G(nf O n(assemble subject t cells))->derives G(nf O n t).
Proof.
 induction cells as[|x tail ih];intros t norm;[exact norm|].
 exact(ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.AppNode n t(subject x)mo(ih _ norm)).
Qed.

(** Pay a nonempty spine whose bound variable is missed. Its arguments
    may all reduce, and the computed spine retains every read endpoint. *)
Theorem at_miss G O M Q n z c x tail Z (cells:=x::tail)(body:=assemble subject(vt c)cells)(v:=base n z c(subject x))
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))(nz:derives G(nf M n z))(normal:derives G(nf O(Succ n)body))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (miss:derives G(Not(hit Q c)))(inputs:ready G Q n z cells)
 (go:forall J f F d,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(vt(rn f c))F d F)->derives J(nl F)->
      derives J(charged(rename_parameters f(final Q cells))(rn f(normal_bound(final Q cells)))(rn f n)(rn f z)(rn f body)(moved f outcome F cells))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticDevelopedEnclosingOperandEndpoint.at_variable G O M Q n z c(subject x)Z mo mm mq (head_normal G O(Succ n)tail mo _ normal)nz sy au).
 intros J f F d more left.
 assert(no:derives J(Not(hit(rename_parameters f Q)(rn f c))))by(pose proof(more _ miss)as h;cbn[Not rename_formula]in h;rewrite fact_rename in h;exact h).
 pose(neutral:=missed J(rename_parameters f Q)(rn f n)(rn f z)(rn f c)F d ltac:(lift more mq conditions_rename)left no).
 apply(go J f F d more left neutral);unfold body;rewrite assemble_ren,ArithmeticArgumentPruning.unary_rename.
 exact(along G n z cells Q inputs J f(vt(rn f c))F F d more left neutral).
Qed.
(** A prior selected firing can supply this neutral operator read too.
    The following layers are exclusively the remaining application suffix. *)
Theorem from_charge G Q n z s F fee cells (inputs:ready G Q n z cells)
 (paid:derives G(charged Q fee n z s F))(neutral:derives G(nl F)):
 derives G(charged(final Q cells)(normal_bound(final Q cells))n z(assemble subject s cells)(assemble outcome F cells)).
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair G Q fee n z s F _ paid);intros J f l d more _ _ left.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren,!assemble_ren.
 eapply(along G n z cells Q inputs J f(rn f s)(rn f F)l d more left).
 pose proof(more _ neutral)as h;cbn[Not rename_formula]in h;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in h;exact h.
Qed.

Lemma final_model G n z cells:forall Q,derives G(conditions Q)->ready G Q n z cells->derives G(conditions(final Q cells)).
Proof. induction cells as[|x tail ih];intros Q mq inputs;[exact mq|destruct inputs as[_[mk[_[_ rest]]]];exact(ih _ mk rest)]. Qed.

Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt.
Local Lemma ret_ren K L n D x C r a b i j g w h y f:rename_formula f(ret K L n D x C r a b i j g w h y)=
 ret(rename_parameters f K)(rename_parameters f L)(rn f n)(rn f D)(rn f x)(rn f C)(rr f r)(rn f a)(rn f b)(rn f i)(rn f j)(rn f g)(rn f w)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.

(** At the actual kept frame the original two registered applications
    recover the normalization of the spine and the physical sibling read. *)
Theorem at_kept G X K L O Q N F0 U q st n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c arg tail
 child mark phys mark1 whole mark2 l Z (M:=obs X)(cells:=arg::tail)(H:=final Q cells)(body:=assemble subject(vt c)cells)(v:=base n z c(subject arg))
 (total:=ArithmeticDevelopedEnclosingReplay.budget n whole ann body z l(o 8)(normal_bound H)(normal_bound H))
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mf:derives G(conditions F0))(mu:derives G(conditions U))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(ho:derives G(inc H O))
 (cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price H O))(fund:derives G(ArithmeticDevelopedEnclosingContinuation.price U total))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))(inputs:ready G Q n z cells)(miss:derives G(Not(hit Q c)))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (frame:ArithmeticDevelopedSignedEnclosingReturn.placement G q(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead)st n child mark z(o 12)phys mark1 whole mark2)
 (left:derives G(fee F0 l n phys endpoint))(ih:derives G(prior O N(o 9)))
 (go:forall J f F d w h,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(vt(rn f c))F d F)->derives J(nl F)->
  derives J(fee(rename_parameters f U)(it 2202(rn f total))(rn f n)(rn f whole)(moved f outcome F cells))->
  derives J(ret(rename_parameters f O)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)(rn f ann)(rn f body)
    (rn f(o 3))(rn f(o 5))(rn f(o 9))w h(moved f outcome F cells))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(mh:=final_model G n z cells Q mq inputs).
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(nz:=and_right _ _ _ (and_left _ _ _ src)).
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body mm mo ko lo so inner outer prev head).
 pose(sub:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ binder)))).
 pose(right:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z T o(st 8)(st 10)mm outer valid
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 pose(fe:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(pe:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(stored:derives G(Eq(app phys(st 8))whole))by(eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact fe|apply eq_reflexivity]|exact pe]).
 eapply(at_miss G O M Q n z c arg tail Z mo mm mq nz(and_right _ _ _ sub)sy au miss inputs).
 intros J f F d more var0 nf0 bought.
 eapply(ArithmeticFusedCalleeReceipt.open_pair J(rename_parameters f H)(rn f(normal_bound H))(rn f n)(rn f z)(rn f body)(moved f outcome F cells)(rename_formula f Z)bought).
 intros B g u h later bu bh pair;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later);pose(fg:=fun i=>g(f i)).
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,moved_ren in pair;repeat rewrite rename_term_comp in pair;rewrite rename_term_comp in bu,bh.
 pose(Y:=moved fg outcome(rn g F)cells);pose(H1:=rename_parameters fg H).
 pose(found:=ArithmeticFusedCalleeReceipt.pack B H1(rn fg(normal_bound H))(rn fg n)(rn fg z)(rn fg body)Y u h bu bh pair).
 pose proof(both _ outer)as src1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src1.
 pose proof(both _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof(both _ stored)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply(go B fg(rn g F)(rn g d)u h both).
 - pose proof(later _ var0)as v0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticArgumentPruning.unary_rename in v0;repeat rewrite rename_term_comp in v0;exact v0.
 - pose proof(later _ nf0)as no;cbn[Not rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no;exact no.
 - unfold total;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren.
   eapply(ArithmeticDevelopedEnclosingContinuation.at_booked B(rename_parameters fg F0)(rename_parameters fg M)H1(rename_parameters fg U)
   (rn fg n)(rn fg phys)(rn fg(st 8))(rn fg whole)(rn fg endpoint)(rn fg ann)(rn fg body)(rn fg z)(rn fg l)(rn fg(o 8))(normal_bound H1)Y(normal_bound H1)).
   + lift both mf conditions_rename.
   + lift both mm conditions_rename.
   + lift both mh conditions_rename.
   + lift both mu conditions_rename.
   + pose proof(both _ fund)as pay;rewrite ArithmeticDevelopedEnclosingContinuation.price_ren in pay;unfold total in pay;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren in pay;exact pay.
   + lift both left ArithmeticFusedFixedStandardRead.receipt_ren.
   + exact sh.
   + lift both right ArithmeticTypedSourcePackets.read_rename.
   + exact eq.
   + exact found.
   + apply reflexive.
   + exact(ArithmeticSourceSubstitutionReadbackPrice.read_field B H1(rn fg n)u h Y 3(and_right _ _ _ pair)).
 - exact(ArithmeticDevelopedEnclosingOperator.at_application B(ArithmeticSelectedStampWitness.ren fg X)(rename_parameters fg K)(rename_parameters fg L)
  (rename_parameters fg O)H1(rename_parameters fg N)(rn fg n)(rn fg D)(rn fg fn)(rn fg x)(rn fg z)(rn fg C)(rn fg T)(rr fg r)(rr fg o)
  (rn fg a0)(rn fg b0)(rn fg i0)(rn fg j0)(rn fg g0)(rn fg w0)(rn fg h0)(rn fg endpoint)(rn fg ann)(rn fg body)u h Y
  ltac:(lift both mm conditions_rename)ltac:(lift both mo conditions_rename)ltac:(lift both mh conditions_rename)
  ltac:(lift both ko ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both lo ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift both so ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both ho ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift both cost ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift both inner ArithmeticOriginalApplicationOccurrences.origin_ren)src1
  ltac:(lift both prev ret_ren)sh pair ltac:(lift both ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.
End ArithmeticDevelopedEnclosingMissedSpine.
Print Assumptions ArithmeticDevelopedEnclosingMissedSpine.along.
Print Assumptions ArithmeticDevelopedEnclosingMissedSpine.missed.
Print Assumptions ArithmeticDevelopedEnclosingMissedSpine.at_miss.
Print Assumptions ArithmeticDevelopedEnclosingMissedSpine.from_charge.
Print Assumptions ArithmeticDevelopedEnclosingMissedSpine.at_kept.
