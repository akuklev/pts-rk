(** Compare the normalized result and both formation grades at the actual
    swept argument, for any cutoff in the caller's original substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticGreedyClassifierGrades ArithmeticWorkerBodyLabelledLambda ArithmeticFusedHigherCalleeHistory ArithmeticTypedSourceProductTyping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticCapturedLowerEntry ArithmeticSubstitutionCrossModel ArithmeticGreedyBetaInterfaces
 ArithmeticFusedSymbolicResidualProduct ArithmeticCapturedBinderRead ArithmeticDevelopedReadbackAgreement ArithmeticDevelopedClassifierCaller ArithmeticDevelopedClassifierGrades ArithmeticDevelopedCallerSweep ArithmeticDevelopedCallerScopes
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedMarkedCallerReturn ArithmeticLiftedPassConstructors
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedCallerGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation pi:=(binary TPi).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation before:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation walk:=ArithmeticStandardProgram.fact. Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation ref0:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation step:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Definition agreement P(s:nat->term)a b i j:=And(Eq(s 6)(pi a b))(fact(syntax_table P)(Succ(syntax_bound P))Maximum[Succ i;j;s 10]).
Lemma agreement_ren P s a b i j f:rename_formula f(agreement P s a b i j)=agreement(rename_parameters f P)(rr f s)(rn f a)(rn f b)(rn f i)(rn f j).
Proof. unfold agreement;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,fact_rename;reflexivity. Qed.
Theorem at_walk G Q s t x h y e total new dom body M A H S R N K T j q a b count L av bv
 (mq:derives G(conditions Q))(call:derives G(row Q s t x h y e))(advance:step G(s 0)(s 4)(s 2)total new)
 (models:derives G(chain M A H S R N K T))(path:derives G(walk S T(s 0)total j(pi dom body)))
 (caller:ref0 G q(s 0)(s 1)dom body(pi a b)count L a b av bv):derives G(agreement Q s a b av bv).
Proof.
 pose(rc:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ call))))))))).
 pose(eq:=ArithmeticSubstitutionCrossModel.unique G(syntax_bound Q)(syntax_table Q)_ _ Zero(s 2)(s 4)y new(original_model _ _ mq)
 (ArithmeticFusedSymbolicClassifierAdvance.original _ _ _ _ _ _ advance)(and_left _ _ _ rc)(ArithmeticFusedSymbolicClassifierAdvance.value _ _ _ _ _ _ advance)).
 assert(rd:derives G(read Q(s 0)new e(s 6)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ rc)];repeat first[split|apply eq_reflexivity|exact eq|exact tt]).
 eapply(ArithmeticDevelopedClassifierGrades.formed_row G Q s t x h y e dom body q a b count L av bv mq call caller).
 eapply(ArithmeticDevelopedClassifierCaller.from_walk G(s 0)(s 4)(s 2)total new dom body M A H S R N K T j q(s 1)a b count L av bv _ advance models path caller).
 intros J f Y d c m my _ _ final.
 exact(ArithmeticDevelopedReadbackAgreement.agree J(rename_parameters f Q)Y true(rn f(s 0))(rn f new)(rn f e)c(rn f(s 6))(rn f(pi a b))ltac:(lift m mq conditions_rename)my ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename)final).
Qed.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation observed:=ArithmeticFusedHigherCalleeHistory.observed_components.
Definition matches a b av bv a1 b1 av1 bv1:=And(Eq a a1)(And(Eq b b1)(And(Eq av av1)(Eq bv bv1))).
Lemma match_components G Y q n D dom body a b count L av bv a1 b1 z l r dl dr ca av1 cb bv1
 (my:derives G(conditions Y))(caller:ref0 G q n D dom body(pi a b)count L a b av bv)(shape:derives G(Eq(pi a b)(pi a1 b1)))
 (got:derives G(observed Y n D z l r a1 b1 dl dr ca av1 cb bv1)):derives G(matches a b av bv a1 b1 av1 bv1).
Proof.
 destruct caller as [_ _ P u sa k1 L1 [mp _ na fa ha] Q v sb k2 L2 [mq _ nb fb hb]].
 pose(left:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ shape);pose(right:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ shape).
 pose(parts:=and_right _ _ _ (and_right _ _ _ got)).
 assert(ds:derives G(sorted Y n D a1 ca av1))by(apply and_intro;field parts).
 assert(bs:derives G(sorted Y(Succ n)(xt D a1)b1 cb bv1))by(apply and_intro;field parts).
 pose(env:=ArithmeticBinaryConstructors.binary_equal G GExtend D a1 D a(eq_reflexivity G D)(symmetry _ _ _ left)).
 assert(rebased:derives G(sorted Y(Succ n)(xt D a)b1 cb bv1)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ bs)];repeat first[split|apply eq_reflexivity|exact env|exact tt]|exact(and_right _ _ _ bs)]. }
 apply and_intro;[exact left|apply and_intro;[exact right|apply and_intro]].
 - exact(ArithmeticGreedyClassifierGrades.agree G P Y n D a a1 sa ca av av1 mp my left fa ds).
 - exact(ArithmeticGreedyClassifierGrades.agree G Q Y(Succ n)(xt D a)b b1 sb cb bv bv1 mq my right fb rebased).
Qed.
Theorem at_beta G Q s t x h y e p arg mark out total dom body price M A H S R N K T j q a b count L av bv
 (mq:derives G(conditions Q))(call:derives G(row Q s t x h y e))
 (pt:derives G(tables p))(mp:derives G(model(p 3)(p 2)(Succ(p 3))))(sweep:derives G(seen p(s 0)arg mark(s 2)out))
 (scopes:ArithmeticDevelopedCallerScopes.supply G(s 0)arg(s 4))(sub:before G Substitute[Zero;arg;s 4;total])
 (models:derives G(chain M A H S R N K T))(cost:derives G(Le j price))(path:derives G(walk S T(s 0)total j(pi dom body)))
 (caller:ref0 G q(s 0)(s 1)dom body(pi a b)count L a b av bv):derives G(agreement Q s a b av bv).
Proof.
 eapply(ArithmeticDevelopedCallerSweep.at_copied_argument G p(s 0)arg mark(s 2)out(s 4)total dom body price M A H S R N K T j _ pt mp sweep scopes sub models cost path).
 intros J f next m advance residual;rewrite agreement_ren.
 eapply(at_walk J(rename_parameters f Q)(rr f s)(rn f t)(rn f x)(rn f h)(rn f y)(rn f e)(rn f total)next(rn f dom)(rn f body)(rn f M)(rn f A)(rn f H)(rn f S)(rn f R)(rn f N)(rn f K)(rn f T)(rn f j)(rr f q)(rn f a)(rn f b)(rn f count)(rn f L)(rn f av)(rn f bv));
 [lift m mq conditions_rename|lift m call ArithmeticCapturedLowerEntry.row_ren|exact advance|lift m models ArithmeticStandardChainSyntax.chain_rename|
 pose proof(m _ path)as w;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in w;exact w|exact(ArithmeticFusedMarkedCallerReturn.interface_up _ _ _ _ _ _ _ _ _ _ _ _ caller J f m)].
Qed.
Theorem at_observed G Q s t x h y e total new dom body price M A H S R N K T j q a b count L av bv result
 (mq:derives G(conditions Q))(call:derives G(row Q s t x h y e))(advance:step G(s 0)(s 4)(s 2)total new)
 (site:ArithmeticFusedSymbolicResidualProduct.exposed G(s 0)total new dom body price)
 (models:derives G(chain M A H S R N K T))(path:derives G(walk S T(s 0)total j(pi dom body)))
 (caller:ref0 G q(s 0)(s 1)dom body(pi a b)count L a b av bv)
 (go:forall J f Y k da db a1 b1 ca av1 cb bv1,mv G J f->derives J(conditions Y)->
 derives J(Le(Add(rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site))k)(rn f e))->
 derives J(Eq k(ArithmeticCapturedBinderRead.script false da db))->derives J(matches(rn f a)(rn f b)(rn f av)(rn f bv)a1 b1 av1 bv1)->
 derives J(observed Y(rn f(s 0))(rn f(s 1))(rn f(s 10))
 (rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))(rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))
 a1 b1 da db ca av1 cb bv1)->derives J(rename_formula f result)):derives G result.
Proof.
 pose(d:=at_walk G Q s t x h y e total new dom body M A H S R N K T j q a b count L av bv mq call advance models path caller).
 eapply(ArithmeticFusedHigherCalleeHistory.at_row G Q s t x h y e total new dom body price result mq call advance site).
 intros J f Y k da db a1 b1 ca av1 cb bv1 m my fee cost ty got.
 pose proof(m _ d)as price0;rewrite agreement_ren in price0.
 pose(ref:=ArithmeticFusedMarkedCallerReturn.interface_up _ _ _ _ _ _ _ _ _ _ _ _ caller J f m).
 apply(go J f Y k da db a1 b1 ca av1 cb bv1 m my fee cost);[|exact got].
 eapply match_components;[exact my|exact ref|eapply transitivity;[apply symmetry;exact(and_left _ _ _ price0)|exact ty]|exact got].
Qed.
End ArithmeticDevelopedCallerGrades.
Print Assumptions ArithmeticDevelopedCallerGrades.at_beta.
Print Assumptions ArithmeticDevelopedCallerGrades.at_observed.
