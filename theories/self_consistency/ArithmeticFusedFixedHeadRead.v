(** A path observed with arbitrary tables consumes the literal script in the
    original read checker. The auxiliary observer is used only to compare weak
    targets. No bound on its tables or on the sizes of intermediate terms is
    required in the original checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticHereditaryNormalSetup
 ArithmeticCountedModelCarrier ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticSuccessorDeductions ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticHeadPathReadbackSyntax ArithmeticHeadPathReadback ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticFusedZeroSelection ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticGuardedHeadStorePath ArithmeticBinaryConstructors ArithmeticCapturedBinderRead ArithmeticFusedSymbolicResidualProduct ArithmeticFusedHigherFiringInterface ArithmeticFusedExternalHeadRead ArithmeticFusedCalleeReturnedScripts ArithmeticCapturedBinderRows ArithmeticDigitBounds ArithmeticFactTransport.
Module ArithmeticFusedFixedHeadRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation norm W R N T:=(ArithmeticNormalizedFacts.model N R (Succ W)T(Succ N)).
Local Abbreviation head N T P H:=(ArithmeticHeadPathProgram.model P T (Succ N)H). Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation result:=ArithmeticHeadPathReadbackSyntax.result. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation pi:=(binary TPi).
Local Ltac member xs:=unfold xs;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
Lemma into G Q Y W R N T P H n t j u d z (my:derives G (conditions Y))(inc0:derives G(inc Q Y))
 (mr:derives G (mod W R))(mn:derives G (norm W R N T))(mh:derives G (head N T P H))
 (bw:derives G (Le W (syntax_bound Y)))(bn:derives G (Le N (normal_bound Y)))
 (path:derives G (hp P H n t j u))(script:derives G (read Q n t d z)):
 derives G (result (normal_bound Q)(normal_table Q)n u j d z).
Proof.
 eapply ex_elim;[exact (ArithmeticHeadPathProgram.exists_model G P (normal_table Y)(Succ(normal_bound Y)))|].
 match goal with |-derives (?F::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F);pose (fresh0:=and_right _ _ _ (here J F)) end.
 pose proof (m _ my) as q;rewrite conditions_rename in q. pose proof (m _ mr) as r;rewrite model_rename in r.
 pose proof (m _ mn) as a;rewrite ArithmeticNormalizedFacts.model_rename in a. pose proof (m _ mh) as h;rewrite ArithmeticHeadPathProgram.model_rename in h.
 pose proof (m _ path) as run;rewrite ArithmeticHeadPathProgram.fact_rename in run.
 pose proof (m _ script) as read0;rewrite ArithmeticTypedSourcePackets.read_rename in read0.
 pose (Q0:=rename_parameters S Y).
 pose (old:=ArithmeticModelCarrier.original_included _ _ _ _ _ (m _ bw)r(original_model _ Q0 q)).
 pose (incl:=ArithmeticRelativeModelCarrier.included_models _ ArithmeticNormalizedProgram.program (rn S N)(normal_bound Q0)(rn S R)(Succ(rn S W))(syntax_table Q0)(Succ(syntax_bound Q0))
  (rn S T)(normal_table Q0)(m _ bn)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (m _ bw))old a (normal_model _ Q0 q)).
 pose (path0:=ArithmeticCountedModelCarrier.head _ (rn S P)(rn S H)(rn S N)(rn S T)(rn S P)(Var 0)(normal_bound Q0)(normal_table Q0)
   (rn S n)(rn S t)(rn S j)(rn S u)(reflexive _ _)(m _ bn)incl h fresh0 run).
 unfold shift_formula;rewrite ArithmeticHeadPathReadbackSyntax.result_rename.
 exact(ArithmeticFusedExternalHeadRead.forward _(rename_parameters S Q)Q0(rn S P)(Var 0)(rn S n)(rn S t)(rn S j)(rn S u)(rn S d)(rn S z)
 ltac:(lift m inc0 ArithmeticTypedSourceTransfer.includes_rename)fresh0 path0 read0).
Qed.
Theorem forward G Q W R N T P H n t j u d z (mq:derives G (conditions Q))
 (mr:derives G (mod W R))(mn:derives G (norm W R N T))(mh:derives G (head N T P H))
 (path:derives G (hp P H n t j u))(script:derives G (read Q n t d z))
:derives G(result(normal_bound Q)(normal_table Q)n u j d z).
Proof.
 pose (fields:=[W;N;syntax_bound Q;normal_bound Q]);pose (limit:=ArithmeticFusedZeroSelection.sum fields).
 eapply (ArithmeticSourceModelWitnesses.with_model G limit);intros J f r a b c m _ _ _ _ model0.
 pose (Y:=ArithmeticTypedModelSyntax.instance (rn f limit)r a b c).
 assert (pay:forall x,ArithmeticFusedZeroSelection.position x fields->derives J (Le(rn f x)(rn f limit))) by
  (intros x p;exact (m _ (ArithmeticFusedZeroSelection.component G fields x p))).
 assert (bound:forall x,ArithmeticFusedZeroSelection.position x fields->
    (derives J (Le(rn f x)(syntax_bound Y))*derives J (Le(rn f x)(normal_bound Y)))%type)
  by (intros x p;split;eapply transitive;[exact (pay x p)|apply ArithmeticTypedModelSyntax.syntax_cover|exact (pay x p)|apply ArithmeticTypedModelSyntax.normal_cover]).
 pose proof (m _ mq) as m0;rewrite conditions_rename in m0.
 assert (move:derives J (inc (rename_parameters f Q)Y)).
 { unfold inc;repeat first [apply ArithmeticTypedSourceTransfer.joint;first [exact m0|exact model0]|apply and_intro|
     exact (fst (bound (syntax_bound Q) ltac:(member fields)))|exact (snd (bound (normal_bound Q) ltac:(member fields)))]. }
 pose proof (m _ script) as scr;rewrite ArithmeticTypedSourcePackets.read_rename in scr.
 rewrite ArithmeticHeadPathReadbackSyntax.result_rename.
 exact(into J(rename_parameters f Q)Y(rn f W)(rn f R)(rn f N)(rn f T)(rn f P)(rn f H)(rn f n)(rn f t)(rn f j)(rn f u)(rn f d)(rn f z)model0 move
 ltac:(lift m mr model_rename)ltac:(lift m mn ArithmeticNormalizedFacts.model_rename)ltac:(lift m mh ArithmeticHeadPathProgram.model_rename)
 (fst(bound W ltac:(member fields)))(snd(bound N ltac:(member fields)))ltac:(lift m path ArithmeticHeadPathProgram.fact_rename)scr).
Qed.

Local Abbreviation packet:=ArithmeticFusedCalleeReturnedScripts.packet.
Local Abbreviation cost:=ArithmeticFusedSymbolicResidualProduct.actual_count.
Local Abbreviation left:=ArithmeticFusedSymbolicResidualProduct.left_after.
Local Abbreviation right:=ArithmeticFusedSymbolicResidualProduct.right_after.
Theorem at_path G Q W R N T P H n t ct L U d a b
 (mq:derives G(conditions Q))(mr:derives G(mod W R))(mn:derives G(norm W R N T))(mh:derives G(head N T P H))
 (hp:derives G(ArithmeticHeadPathProgram.fact P H n t ct(pi L U)))(rd:derives G(read Q n t d(pi a b))):
 derives G(packet Q n L U a b ct d).
Proof.
 eapply ex_elim;[exact(forward G Q W R N T P H n t ct(pi L U)d(pi a b)mq mr mn mh hp rd)|].
 match goal with |-derives (?F0::?D) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F0);pose(J:=F0::D);pose(fields:=and_right _ _ _ (here D F0))end.
 pose(Q1:=rename_parameters S Q).
 assert(r0:derives J(read Q1(rn S n)(pi(rn S L)(rn S U))(Var 0)(pi(rn S a)(rn S b)))).
 {unfold pi,binary;exact(and_right _ _ _ fields). }
 unfold shift_formula;rewrite ArithmeticFusedCalleeReturnedScripts.packet_ren.
 eapply(ArithmeticCapturedBinderRead.product J Q1(rn S n)(rn S L)(rn S U)(Var 0)(pi(rn S a)(rn S b))_ ltac:(lift m mq conditions_rename)r0).
 intros K g dl dr a1 b1 m1 shape eq0 r1 r2;rewrite ArithmeticFusedCalleeReturnedScripts.packet_ren.
 rewrite binary_rename in shape.
 pose proof(m1 _ (and_left _ _ _ fields)) as pay;cbn[rename_formula rename_term]in pay.
 pose(fee0:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left K(rn g(rn S ct))(rn g(Var 0)))pay).
 pose(sm:=ArithmeticCapturedBinderRows.scripts K false(rn g(Var 0))dl dr eq0).
 eapply(ArithmeticFusedCalleeReturnedScripts.pack _ _ _ _ _ _ _ _ _ dl dr);unfold ArithmeticFusedCalleeReturnedScripts.fields;apply and_intro.
 - eapply left_equality;[apply addition;[apply eq_reflexivity|exact eq0]|exact pay].
 - apply and_intro;[exact(transitive _ _ _ _ (and_left _ _ _ sm) fee0)|apply and_intro;[exact(transitive _ _ _ _ (and_right _ _ _ sm)fee0)|apply and_intro]].
   + eapply ArithmeticFactTransport.transport;[|exact r1];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact(binary_first _ _ _ _ _ _ shape)].
   + eapply ArithmeticFactTransport.transport;[|exact r2];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact(binary_second _ _ _ _ _ _ shape)].
Qed.
Theorem at_head G Q n old new A B depth d a b (mq:derives G(conditions Q))
 (site:ArithmeticFusedSymbolicResidualProduct.exposed G n old new A B depth)(rd:derives G(read Q n new d(pi a b))):
 derives G(packet Q n(left _ _ _ _ _ _ _ site)(right _ _ _ _ _ _ _ site)a b(cost _ _ _ _ _ _ _ site)d).
Proof.
 destruct site as [W0 N0 C S0 R0 T0 H0 E0 models l r i j len fee orig ds cs L U ct route budget el er].
 destruct route as [W R V F N T P H mr ms mn mh limit develop hp].
 exact(at_path G Q W R N T P H n new ct L U d a b mq mr mn mh hp rd).
Qed.
End ArithmeticFusedFixedHeadRead.
Print Assumptions ArithmeticFusedFixedHeadRead.forward.
Print Assumptions ArithmeticFusedFixedHeadRead.at_head.
Print Assumptions ArithmeticFusedFixedHeadRead.at_path.
