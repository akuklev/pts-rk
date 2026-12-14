(** An exposed signed callee supplies the grades of its own product and its
    body typing. Recover normality of that product in the funded checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticRankedLookupInterfaces ArithmeticSelectedStampWitness
 ArithmeticDevelopedRegisteredOperator ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView ArithmeticDevelopedClassifierNormal
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticSourceModelWitnesses ArithmeticFusedRetainedCalleeFormation ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticDevelopedRawCalleeFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Definition fields K n D A t C ca i cb j:=And(nf K n(pi A C))(And(grades K n D A C ca i cb j)(ty K(Succ n)(xt D A)t C)).
Lemma fields_ren K n D A t C ca i cb j f:rename_formula f(fields K n D A t C ca i cb j)=
 fields(rm f K)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f ca)(rn f i)(rn f cb)(rn f j).
Proof. unfold fields;cbn[rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma of_formed G K n D A t C ca i cb j (h:derives G(ArithmeticFusedRetainedCalleeFormation.certified K n D A t C ca i cb j)):
 derives G(fields K n D A t C ca i cb j).
Proof. pose(r:=and_right _ _ _ h);apply and_intro;[exact(and_left _ _ _ h)|apply and_intro;[exact(and_left _ _ _ r)|exact(and_left _ _ _ (and_right _ _ _ r))]]. Qed.
Theorem at_signed G X Z K n D A t U label bound target
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(xk:derives G(inc(obs X)K))
 (fit:derives G(size(obs X)bound))(cash:derives G(funds bound K))(signed:derives G(op X Z n D(lam A t)U label))
 (go:forall J f C ca i cb j,mv G J f->derives J(Eq(rn f U)(pi(rn f A)C))->
  derives J(fields(rm f K)(rn f n)(rn f D)(rn f A)(rn f t)C ca i cb j)->derives J(rename_formula f target)):derives G target.
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A t)U label _ (and_left _ _ _ signed)(and_right _ _ _ signed)).
 intros J f k w more depth ctx subj classifier label0 hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 destruct k as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 pose(Q:=obs(rx f X));pose(P:=rm f K);pose(basic:=and_left _ _ _ hdr);pose(cal:=and_right _ _ _ hdr).
 pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj);pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj).
 pose(ex:=ArithmeticBinaryConstructors.binary_equal _ GExtend _ _ _ _ ctx ann);pose(dep:=successor _ _ _ depth).
 pose(old:=transitivity _ _ _ _ classifier(and_left _ _ _ cal)).
 pose(eq0:=transitivity _ _ _ _ old(ArithmeticBinaryConstructors.binary_equal J TPi _ _ _ _ (symmetry _ _ _ ann)(eq_reflexivity _ _))).
 apply(go J f(w 4)(w 3)(w 5)(w 9)(w 10)more eq0).
 assert(mq:derives J(conditions Q))by(lift more mx conditions_rename).
 assert(mp:derives J(conditions P))by(lift more mk conditions_rename).
 assert(incl:derives J(inc Q P))by(lift more xk ArithmeticTypedSourceTransfer.includes_rename).
 pose(pt:=ArithmeticDevelopedClassifierNormal.fixed J Q P(rn f bound)(w 17)(w 18)(lam(w 0)(w 1))(w 2)mq mp
  ltac:(lift more fit ArithmeticFusedPathDeclarationSquarePrice.bounds_ren)ltac:(lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren)(and_left _ _ _ basic)).
 pose(class0:=transitivity _ _ _ _ (and_left _ _ _ cal)(ArithmeticBinaryConstructors.binary_equal J TPi _ _ _ _ (symmetry _ _ _ ann)(eq_reflexivity _ _))).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact pt];eqs|apply and_intro].
 - apply(ArithmeticRankedLookupInterfaces.copy J Q P _ _ _ _ _ _ _ _ incl).
   pose(domain:=and_left _ _ _ (and_right _ _ _ basic));pose(codom:=and_left _ _ _ (and_right _ _ _ cal)).
   apply and_intro;apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ domain)];eqs|exact(and_right _ _ _ domain)|
    eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ codom)];eqs|exact(and_right _ _ _ codom)].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact incl|].
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ basic))];eqs.
Qed.
End ArithmeticDevelopedRawCalleeFormation.
Print Assumptions ArithmeticDevelopedRawCalleeFormation.at_signed.
