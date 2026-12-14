(** Read either counted head of the caller's actual classifier. The original
    and developed products each expose their two component scripts at the
    caller's literal sort codes, before a callee row is available. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticGreedyClassifierGrades ArithmeticTypedModelSyntax
 ArithmeticFusedZeroSelection ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticFusedHigherCalleeRead ArithmeticFusedMarkedCalleeGrades
 ArithmeticFusedSymbolicResidualProduct ArithmeticGuardedHeadStorePath ArithmeticFusedHigherFiringInterface ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedSymbolicReadProduct ArithmeticDevelopedClassifierCaller ArithmeticGreedyBetaInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankedLookupInterfaces ArithmeticTypedSourcePackets ArithmeticCapturedBinderRead ArithmeticHeadPathProgram ArithmeticStandardChainSyntax
 ArithmeticParallelPassObservation ArithmeticNormalizedFacts.
Module ArithmeticFusedCallerHeadGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation grade:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation ref:=ArithmeticFusedMarkedCalleeGrades.reference.
Local Abbreviation width:=ArithmeticGreedyClassifierGrades.footprint. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation path:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation site:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation da c:=(ArithmeticGreedyBetaInterfaces.domain_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation db c:=(ArithmeticGreedyBetaInterfaces.body_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation proj p c:=(p _ _ _ _ _ _ _ c).

Lemma collect G P Q C n D left right dl dr a b sa i sb j Z
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(mc:derives G(conditions C))
 (ra:derives G(read P n left dl a))(rb:derives G(read P(Succ n)right dr b))
 (dom:derives G(grade Q n D a sa i))(cod:derives G(grade C(Succ n)(xt D a)b sb j))
 (use:forall J f M,mv G J f->derives J(conditions M)->derives J(ref M(rn f n)(rn f D)(rn f left)(rn f right)(rn f dl)(rn f dr)
   (rn f a)(rn f b)(rn f sa)(rn f i)(rn f sb)(rn f j))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose (w:=ArithmeticFusedZeroSelection.sum [width P;width Q;width C]).
 eapply (ArithmeticSourceModelWitnesses.with_model G w);intros J f R N T A m _ _ _ _ mm.
 pose (M:=ArithmeticTypedModelSyntax.instance (rn f w)R N T A).
 assert (incl:forall Y,derives G(conditions Y)->derives G(Le(width Y)w)->derives J(inc(rename_parameters f Y)M)).
 { intros Y my fee;exact (ArithmeticGreedyClassifierGrades.inclusion _ _ _ _ _ _ _ ltac:(lift m my conditions_rename)mm(m _ fee)). }
 pose (ip:=incl P mp ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (iq:=incl Q mq ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (ic:=incl C mc ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose proof(m _ dom)as l;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in l.
 pose proof(m _ cod)as r;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in r.
 apply (use J f M m mm);apply and_intro;[eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ ip);lift m ra ArithmeticTypedSourcePackets.read_rename|].
 apply and_intro;[eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ ip);lift m rb ArithmeticTypedSourcePackets.read_rename|].
 apply and_intro;apply and_intro;
 [eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ iq);exact (and_left _ _ _ l)|
  eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ iq);exact (and_right _ _ _ l)|
  eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ ic);exact (and_left _ _ _ r)|
  eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ic);exact (and_right _ _ _ r)].
Qed.

Section Head.
Variables (G:list formula)(n old new dom cod price:term)(e:site G n old new dom cod price).
Definition left (later:bool):=if later then ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ e else ArithmeticFusedSymbolicResidualProduct.left _ _ _ _ _ _ _ e.
Definition right (later:bool):=if later then ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ e else ArithmeticFusedSymbolicResidualProduct.right _ _ _ _ _ _ _ e.
Definition count (later:bool):=if later then ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ e else ArithmeticFusedSymbolicResidualProduct.source_count _ _ _ _ _ _ _ e.

Lemma split (later:bool) P a b d Z (mp:derives G(conditions P))(rd:derives G(read P n (if later then new else old)d(pi a b)))
 (use:forall J f M k dl dr,mv G J f->derives J(conditions M)->derives J(Le(Add(rn f(count later))k)(rn f d))->
  derives J(Eq k(ArithmeticCapturedBinderRead.script false dl dr))->derives J(read M(rn f n)(rn f(left later))dl(rn f a))->
  derives J(read M(Succ(rn f n))(rn f(right later))dr(rn f b))->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct later.
 - eapply (ArithmeticFusedHigherCalleeRead.at_head G P n old new dom cod price d(pi a b)Z mp e rd).
   intros J f M k dl dr a1 b1 m mm _ fee script shape ra rb;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
   eapply (use J f M k dl dr m mm fee script);
   [eapply ArithmeticFactTransport.transport;[|exact ra]|eapply ArithmeticFactTransport.transport;[|exact rb]];
   repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;eapply ArithmeticBinaryConstructors.binary_first;exact shape|
     apply symmetry;eapply ArithmeticBinaryConstructors.binary_second;exact shape].
 - unfold count,left,right in use;destruct e as [W N C S R T H E chain L V i j k fee original ds cs l' r' c carried joint ea eb].
   eapply (ArithmeticFusedHigherCalleeRead.components G P W R N T C H n old i L V d(pi a b)Z mp
    (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ chain)(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ chain)
    (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ chain)original rd).
   intros J f M len dl dr a1 b1 m mm _ pay script shape ra rb;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
   eapply (use J f M len dl dr m mm pay script);
   [eapply ArithmeticFactTransport.transport;[|exact ra]|eapply ArithmeticFactTransport.transport;[|exact rb]];
   repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;eapply ArithmeticBinaryConstructors.binary_first;exact shape|
     apply symmetry;eapply ArithmeticBinaryConstructors.binary_second;exact shape].
Qed.
End Head.

Lemma fields_up G n old new dom cod price (e:site G n old new dom cod price) later J f (m:mv G J f)
 (e1:=ArithmeticFusedHigherFiringInterface.exposed_up _ _ _ _ _ _ _ _ _ m e):
 left _ _ _ _ _ _ _ e1 later=rn f(left _ _ _ _ _ _ _ e later) /\
 right _ _ _ _ _ _ _ e1 later=rn f(right _ _ _ _ _ _ _ e later) /\
 count _ _ _ _ _ _ _ e1 later=rn f(count _ _ _ _ _ _ _ e later).
Proof.
 unfold e1;destruct e as [W N C S R T H E chain L V i j k fee original ds cs l' r' c carried joint ea eb].
 destruct carried;destruct later;repeat split;reflexivity.
Qed.

Theorem reference G (later:bool) n D B v old new U t A C price terminal dom cod sh root a b cnt I i j Z
 (ad:adv G n B v old new)(route:path G n U t A C price old terminal dom cod sh)(e:site G n old new dom cod price)
 (ref0:caller G root n D dom cod(pi a b)cnt I a b i j)
 (use:forall J f M d c k dl dr,mv G J f->derives J(conditions M)->derives J(Le c d)->
  derives J(Le(Add(rn f(count _ _ _ _ _ _ _ e later))k)(if later then c else d))->
  derives J(ref M(rn f n)(rn f D)(rn f(left _ _ _ _ _ _ _ e later))(rn f(right _ _ _ _ _ _ _ e later))dl dr
    (rn f a)(rn f b)(rn f(da ref0))(rn f i)(rn f(db ref0))(rn f j))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticDevelopedClassifierCaller.at_product G n B v old new U t A C price terminal dom cod sh root D a b cnt I i j Z ad route ref0).
 intros J f P d c m mp fee before after.
 pose (e1:=ArithmeticFusedHigherFiringInterface.exposed_up _ _ _ _ _ _ _ _ _ m e).
 eapply (split J (rn f n)(rn f old)(rn f new)(rn f dom)(rn f cod)(rn f price)e1 later P(rn f a)(rn f b)(if later then c else d)_ mp).
 { destruct later;rewrite <-ArithmeticBinaryConstructors.binary_rename;assumption. }
 intros K g Q k dl dr more mq paid script ra rb;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 destruct (fields_up G n old new dom cod price e later J f m) as [el [er ec]].
 fold e1 in el,er,ec;rewrite el in ra;rewrite er in rb;rewrite ec in paid.
 pose (both:=join _ _ _ _ _ m more). pose (fg:=fun i=>g(f i)).
 destruct ref0 as [ob walk Y yp sa yk yh [my fy ny dy ey] H hp sb hk hh [mh fh nh dh eh]].
 pose proof(both _ dh)as bd;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in bd.
 eapply (collect K Q(rename_parameters fg Y)(rename_parameters fg H)(rn fg n)(rn fg D) _ _ dl dr(rn fg a)(rn fg b)(rn fg sa)(rn fg i)(rn fg sb)(rn fg j)_
   mq ltac:(lift both my conditions_rename)ltac:(lift both mh conditions_rename)).
 - repeat rewrite rename_term_comp in ra;exact ra.
 - repeat rewrite rename_term_comp in rb;exact rb.
 - lift both dy ArithmeticWorkerBodyLabelledLambda.sorted_rename.
 - exact bd.
 - intros T h M last mm info;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose (last2:=join _ _ _ _ _ more last). pose (all0:=join _ _ _ _ _ both last).
   pose proof(last _ paid)as pc;cbn [rename_formula rename_term] in pc.
   pose proof(last2 _ fee)as fees.
   unfold fg in info;repeat rewrite rename_term_comp in info.
   destruct later;cbn [rename_term] in pc;repeat rewrite rename_term_comp in pc;
   exact (use T _ M (rn(fun i=>h(g i))d)(rn(fun i=>h(g i))c)(rn h k)(rn h dl)(rn h dr)all0 mm fees pc info).
Qed.
End ArithmeticFusedCallerHeadGrades.
Print Assumptions ArithmeticFusedCallerHeadGrades.reference.
