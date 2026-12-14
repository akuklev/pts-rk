(** Recover each physical Substitute fact in its receiving checker from
    the true normal sources and an independently recorded raw substitution.
    The subject read can reduce that raw value before reaching its endpoint. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCapturedBinderRows ArithmeticDevelopedEnclosingMissedSpine ArithmeticFusedZeroSelection ArithmeticFusedZeroHead
 ArithmeticFusedPaidReadReturn ArithmeticProjectedNormalInputs ArithmeticTermTowerBounds ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticHereditaryNormalSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticDevelopedEnclosingApplicationPayment
 ArithmeticDevelopedEnclosingContinuation ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedSignedEnclosingReturn ArithmeticFusedCalleeReceipt ArithmeticFusedFixedStandardRead ArithmeticFusedReturnGradeInduction ArithmeticFusedSymbolicLambdaReturn ArithmeticLiftedPassAgreementEffects ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyParallelProgram.
Module ArithmeticDevelopedEnclosingSpineReads.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation vt:=(unary TVar).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation read0:=ArithmeticTypedSourcePackets.read. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation target Q z t y:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;z;t;y]).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition width n z t:=sum[n;z;t].
Record recorded G z t raw0:=Recorded {
 origin_bound:term; origin_table:term;
 model0:derives G(model origin_bound origin_table(Succ origin_bound));
 source0:derives G(fact origin_table(Succ origin_bound)Substitute[Zero;z;t;raw0]) }.

(** The size of the original physical table does not enter the receiver's
    test. Recompute at the actual input, then identify the two results
    by functionality in independent original models. *)
Theorem at_raw G O M Q n z t raw0 (v:=width n z t)(mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))
 (nt:derives G(nf O(Succ n)t))(nz:derives G(nf M n z))(past:recorded G z t raw0)
 (room:derives G(Le(it 153 v)(syntax_bound Q))):derives G(target Q z t raw0).
Proof.
 destruct past as[W R mw observed].
 eapply(ArithmeticProjectedNormalInputs.with_inputs G O M n z t _ (ArithmeticTypedSourceTransfer.joint _ _ mo)(ArithmeticTypedSourceTransfer.joint _ _ mm)nt nz).
 intros J f more sz st.
 rewrite fact_rename.
 pose proof(more _ room)as enough;cbn[rename_formula]in enough;rewrite ArithmeticTermTowerBounds.iterate_rename in enough.
 pose(p:=ArithmeticFusedPaidReadReturn.raw_at J(rn f W)(rn f R)(rename_parameters f Q)(rn f v)(rn f n)(rn f z)(rn f t)(rn f raw0)
   ltac:(lift more mw model_rename) ltac:(lift more mq conditions_rename)sz st
   ltac:(apply(more(Le n v));unfold v,width;ArithmeticFusedZeroSelection.pick)
   ltac:(apply(more(Le z v));unfold v,width;ArithmeticFusedZeroSelection.pick)
   ltac:(apply(more(Le t v));unfold v,width;ArithmeticFusedZeroSelection.pick)
   enough ltac:(lift more observed fact_rename)).
 exact(and_right _ _ _ p).
Qed.

(** A clock may already be visible in the receiver, be included from its
    observer, or be recovered from the measured fields of its own script. *)
Inductive clocked G Q n a d y:Type:=
 | present:derives G(read0 Q n a d y)->clocked G Q n a d y
 | included:forall P,derives G(inc P Q)->derives G(read0 P n a d y)->clocked G Q n a d y
 | measured:forall P X,derives G(conditions P)->
   derives G(Le(it 164 X)(syntax_bound Q))->derives G(Le(it 164 X)(normal_bound Q))->
   derives G(Le n X)->derives G(Le a X)->derives G(Le d X)->derives G(Le y X)->
   derives G(read0 P n a d y)->clocked G Q n a d y.

Lemma project G Q n a d y (mq:derives G(conditions Q))(clock:clocked G Q n a d y):derives G(read0 Q n a d y).
Proof.
 destruct clock as[r|P pq r|P X mp bs bn nn aa dd yy r].
 - exact r.
 - exact(ArithmeticTypedSourceTransfer.auxiliary G P Q ArithmeticNormalizedProgram.ReadN[n;a;d;y]pq r).
 - exact(ArithmeticFusedPaidReadReturn.recover G P Q X n a d y mp mq bs bn nn aa dd yy r).
Qed.

Theorem at_clock G O M Q n z t raw0 d y (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))
 (nt:derives G(nf O(Succ n)t))(nz:derives G(nf M n z))(past:recorded G z t raw0)(clock:clocked G Q n raw0 d y)
 (room:derives G(Le(it 153(width n z t))(syntax_bound Q))):derives G(row Q n Zero z t raw0 d y).
Proof.
 apply and_intro;[exact(at_raw G O M Q n z t raw0 mo mm mq nt nz past room)|exact(project G Q n raw0 d y mq clock)].
Qed.
Local Abbreviation arg:=ArithmeticDevelopedEnclosingMissedSpine.argument. Local Abbreviation dst:=ArithmeticDevelopedEnclosingMissedSpine.receiver.
Local Abbreviation term0:=ArithmeticDevelopedEnclosingMissedSpine.subject. Local Abbreviation raw0:=ArithmeticDevelopedEnclosingMissedSpine.raw_value.
Local Abbreviation trace:=ArithmeticDevelopedEnclosingMissedSpine.steps. Local Abbreviation value:=ArithmeticDevelopedEnclosingMissedSpine.outcome.
Local Abbreviation assemble:=ArithmeticDevelopedEnclosingMissedSpine.assemble. Local Abbreviation ready:=ArithmeticDevelopedEnclosingMissedSpine.ready.
Local Abbreviation price:=ArithmeticDevelopedEnclosingApplicationPayment.price. Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap.

Fixpoint scheduled G Q n z(cells:list arg):Type:=match cells with []=>unit|x::tail=>
 (derives G(conditions(dst x))*(derives G(price(dst x)(cap Q Zero))*
 (derives G(Le(it 153(width n z(term0 x)))(syntax_bound Q))*(recorded G z(term0 x)(raw0 x)*
 (clocked G Q n(raw0 x)(trace x)(value x)*scheduled G(dst x)n z tail)))))%type end.

Theorem at_rows G O M n z cells (mo:derives G(conditions O))(mm:derives G(conditions M))(nz:derives G(nf M n z)):
 forall Q t,derives G(conditions Q)->derives G(nf O(Succ n)(assemble term0 t cells))->scheduled G Q n z cells->ready G Q n z cells.
Proof.
 induction cells as[|x tail ih];intros Q t mq normal jobs;[exact tt|].
 destruct jobs as[mk[fee[room[past[rc rest]]]]].
 pose(parent:=ArithmeticDevelopedEnclosingMissedSpine.head_normal G O(Succ n)tail mo(app t(term0 x))normal).
 pose(nt:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)t(term0 x)mo parent).
 exact((mq,(mk,(fee,(at_clock G O M Q n z(term0 x)(raw0 x)(trace x)(value x)mo mm mq nt nz past rc room,
   ih(dst x)(app t(term0 x))mk normal rest)))))%type.
Qed.
Local Abbreviation final:=ArithmeticDevelopedEnclosingMissedSpine.final. Local Abbreviation moved:=ArithmeticDevelopedEnclosingMissedSpine.moved.
Local Abbreviation charged:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base.
Local Abbreviation nl t:=(Not(ArithmeticTypedEnvironmentSyntax.lambda t)).
Local Abbreviation hit Q c:=(fact(syntax_table Q)(Succ(syntax_bound Q))Natural[c;Zero]).

Theorem after_charge G O M Q n z s F k cells
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))(nz:derives G(nf M n z))
 (normal:derives G(nf O(Succ n)(assemble term0 s cells)))(jobs:scheduled G Q n z cells)
 (sub:derives G(charged Q k n z s F))(neutral:derives G(nl F)):
 derives G(charged(final Q cells)(normal_bound(final Q cells))n z(assemble term0 s cells)(assemble value F cells)).
Proof. exact(ArithmeticDevelopedEnclosingMissedSpine.from_charge G Q n z s F k cells(at_rows G O M n z cells mo mm nz Q s mq normal jobs)sub neutral). Qed.

(** No row in a receiver is supplied at the stored enclosing application.
    Source normalization and the recorded raw computation plus its subject
    read supply all the right-child rows, even when their read changes them. *)
Theorem at_kept G X K L O Q N F0 U q st n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c arg tail
 child mark phys mark1 whole mark2 l Z (M:=obs X)(cells:=arg::tail)(H:=final Q cells)(body:=assemble term0(vt c)cells)(v:=base n z c(term0 arg))
 (total:=ArithmeticDevelopedEnclosingReplay.budget n whole ann body z l(o 8)(normal_bound H)(normal_bound H))
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mf:derives G(conditions F0))(mu:derives G(conditions U))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(ho:derives G(inc H O))
 (cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price H O))(fund:derives G(ArithmeticDevelopedEnclosingContinuation.price U total))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))(inputs:scheduled G Q n z cells)(miss:derives G(Not(hit Q c)))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (frame:ArithmeticDevelopedSignedEnclosingReturn.placement G q(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead)st n child mark z(o 12)phys mark1 whole mark2)
 (left:derives G(fee F0 l n phys endpoint))(ih:derives G(prior O N(o 9)))
 (go:forall J f F d w h,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(vt(rn f c))F d F)->derives J(nl F)->
  derives J(fee(rename_parameters f U)(it 2202(rn f total))(rn f n)(rn f whole)(moved f value F cells))->
  derives J(ret(rename_parameters f O)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)(rn f ann)(rn f body)
    (rn f(o 3))(rn f(o 5))(rn f(o 9))w h(moved f value F cells))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body mm mo ko lo so inner outer prev head).
 pose(sub:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ binder)))).
 pose(rows:=at_rows G O M n z cells mo mm(and_right _ _ _ (and_left _ _ _ src))Q(vt c)mq(and_right _ _ _ sub)inputs).
 exact(ArithmeticDevelopedEnclosingMissedSpine.at_kept G X K L O Q N F0 U q st n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c arg tail
 child mark phys mark1 whole mark2 l Z mm mo mq mf mu ko lo so ho cost fund inner outer prev head sy au rows miss valid frame left ih go).
Qed.
End ArithmeticDevelopedEnclosingSpineReads.
Print Assumptions ArithmeticDevelopedEnclosingSpineReads.at_raw.
Print Assumptions ArithmeticDevelopedEnclosingSpineReads.project.
Print Assumptions ArithmeticDevelopedEnclosingSpineReads.at_clock.
Print Assumptions ArithmeticDevelopedEnclosingSpineReads.at_rows.
Print Assumptions ArithmeticDevelopedEnclosingSpineReads.after_charge.
Print Assumptions ArithmeticDevelopedEnclosingSpineReads.at_kept.
