(** Pass the previous settled endpoint into the operator of its actual
    enclosing application. The adjacent registered sources determine its
    product and its grade in the receiving checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticNormalizedApplicationOrigin
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticRankedLookupInterfaces ArithmeticRankStampRequest
 ArithmeticDevelopedEnclosingCodomain ArithmeticDevelopedEnclosingPayment ArithmeticFusedRetainedCalleeFormation
 ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticCapturedBinderRows ArithmeticDevelopedPhysicalOperandPredecessor
 ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourceTransfer ArithmeticFusedZeroHead ArithmeticFusedSymbolicProductReturn
 ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedReturnGradeInduction ArithmeticSourceModelWitnesses ArithmeticFusedCalleeReceipt
 ArithmeticDomainSyntax ArithmeticArgumentPruning ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedEnclosingOperator.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation rn:=rename_term.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation returned:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation fee:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Theorem at_clock G X n D fn x z C T r o (M:=obs X)(mm:derives G(conditions M))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o)):
 derives G(And(Eq C(pi(o 0)(o 1)))(Eq(o 9)(r 5))).
Proof.
 pose(p:=and_left _ _ _ (ArithmeticDevelopedEnclosingCodomain.nested_row G X n D fn x z C T r o mm inner outer)).
 pose(src:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 pose(g:=and_left _ _ _ outer);pose(mk:=and_right _ _ _ (and_right _ _ _ outer)).
 assert(gr:derives G(ranks M n D(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by(field g).
 apply and_intro;[exact p|].
 eapply(ArithmeticRankStampRequest.at_sorted G M n D C(o 9)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(r 4)(r 5)).
 - exact mm.
 - field src.
 - apply and_intro;field src.
 - apply or_right,or_right,and_intro;[exact p|apply and_intro;[field gr|apply and_intro;[field gr|field mk]]].
Qed.

(** The earlier lower row supplies normality of the returned subject and
    the earlier induction supplies its typing. Their checkers can differ. *)
Theorem at_binder G X A R P n D fn x z C T r o ann0 body0 i0 j0 g0 raw0 h0 endpoint ann body
 (M:=obs X)(mm:derives G(conditions M))(mp:derives G(conditions P))
 (ap:derives G(inc A P))(rp:derives G(inc R P))(sp:derives G(inc M P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(returned A R n D x C r ann0 body0 i0 j0 g0 raw0 h0 endpoint))
 (head:derives G(Eq endpoint(lam ann body))):
 derives G(And(Eq(o 9)(r 5))(And(Eq ann(o 0))(formed P n D ann body(o 1)(o 2)(o 3)(o 4)(o 5)))).
Proof.
 pose(eq:=at_clock G X n D fn x z C T r o mm inner outer).
 pose(prod:=and_left _ _ _ eq).
 pose(src:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 unfold returned in prev.
 pose(paid:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ prev))).
 pose(old:=and_left _ _ _ paid).
 assert(ne:derives G(norm A n endpoint))by(field old).
 pose(np:=ArithmeticTypedSourceTransfer.auxiliary G A P ArithmeticNormalizedProgram.Normal[n;endpoint]ap ne).
 pose(tp:=ArithmeticTypedSourceTransfer.auxiliary G R P ArithmeticNormalizedProgram.Typing[n;D;endpoint;C]rp(and_right _ _ _ paid)).
 assert(fn0:derives G(typed P n D(lam ann body)(pi(o 0)(o 1)))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact tp]|eapply ArithmeticFactTransport.transport;[|exact np]];eqs. }
 assert(gr:derives G(ranks M n D(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by(field(and_left _ _ _ outer)).
 pose(decl:=ArithmeticFusedRetainedCalleeFormation.invert G P n D ann body(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)mp fn0
  (ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ sp gr)).
 pose(dom:=and_left _ _ _ decl).
 assert(same:derives G(Eq C(pi ann(o 1))))by(eapply transitivity;[exact prod|apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact dom|apply eq_reflexivity]]).
 assert(nc:derives G(norm M n C))by(field src).
 apply and_intro;[exact(and_right _ _ _ eq)|apply and_intro;[exact dom|apply and_intro;[|exact(and_right _ _ _ decl)]]].
 eapply ArithmeticFactTransport.transport;[|exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Normal[n;C]sp nc)];eqs.
Qed.

Local Abbreviation rule M n D fn z T o:=(ArithmeticNormalizedApplicationOrigin.parts M n D fn z T
 (o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 6)(o 7)(o 8)).
Local Lemma copy_rule G M P n D fn z T o (sp:derives G(inc M P))(src:derives G(rule M n D fn z T o)):
 derives G(rule P n D fn z T o).
Proof.
 unfold rule,ArithmeticNormalizedApplicationOrigin.parts.
 do 10(apply and_intro;[shelve|]);shelve. Unshelve.
 - exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Typing[n;D;fn;pi(o 0)(o 1)]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Typing[n;D;z;o 0]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Typing[n;D;o 0;unary TSort(o 2)]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Typing[Succ n;binary GExtend D(o 0);o 1;unary TSort(o 4)]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Typing[n;D;T;unary TSort(o 4)]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Normal[n;T]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.ReadN[n;z;o 8;z]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.numeric G M P Substitute[Zero;z;o 1;o 6]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.ReadN[n;o 6;o 7;T]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.numeric G M P Natural[o 2;o 3]sp ltac:(field src)).
 - exact(ArithmeticTypedSourceTransfer.numeric G M P Natural[o 4;o 5]sp ltac:(field src)).
Qed.

(** The subject substitution can be booked in a different checker. Its
    endpoint goes into the parent's literal codomain at the parent's price. *)
Theorem at_application G X A R P K N n D fn x z C T r o ann0 body0 i0 j0 g0 raw0 h0 endpoint ann body raw h y
 (M:=obs X)(mm:derives G(conditions M))(mp:derives G(conditions P))(mk:derives G(conditions K))
 (ap:derives G(inc A P))(rp:derives G(inc R P))(sp:derives G(inc M P))(kp:derives G(inc K P))
 (room:derives G(ArithmeticFusedSymbolicLambdaReturn.price K P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(returned A R n D x C r ann0 body0 i0 j0 g0 raw0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (subj:derives G(row K n Zero z body raw h y))(ih:derives G(prior P N(o 9))):
 derives G(returned P N n D z T o ann body(o 3)(o 5)(o 9)raw h y).
Proof.
 pose(binder:=at_binder G X A R P n D fn x z C T r o ann0 body0 i0 j0 g0 raw0 h0 endpoint ann body mm mp ap rp sp inner outer prev head).
 pose(dom:=and_left _ _ _ (and_right _ _ _ binder)).
 pose(fm:=and_right _ _ _ (and_right _ _ _ binder)). pose(decl:=and_right _ _ _ fm).
 pose(src:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ outer).
 pose(parent:=copy_rule G M P n D(app fn x)z T o sp src).
 pose(mark0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ outer))).
 assert(strict:derives G(Le(Succ(o 3))(o 9)))by(field mark0).
 pose(nz:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.AppNode n(app fn x)z mm(and_left _ _ _ (and_left _ _ _ outer))).
 pose(z0:=ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Normal[n;z]sp nz).
 assert(eqprod:derives G(Eq(pi ann(o 1))(pi(o 0)(o 1))))by(apply ArithmeticBinaryConstructors.binary_equal;[exact dom|apply eq_reflexivity]).
 assert(prod:derives G(norm P n(pi(o 0)(o 1))))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ fm)];eqs).
 pose(kids:=ArithmeticFusedZeroHead.children G P ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mp prod).
 pose(ctx:=ArithmeticBinaryConstructors.binary_equal G GExtend D ann D(o 0)(eq_reflexivity _ _)dom).
 pose(s:=slots n D z(o 0)(o 1)y T(o 2)(o 3)(o 4)(o 5)).
 assert(result:derives G(lower P s body raw h(o 6)(o 7))).
 { unfold lower;do 9(apply and_intro;[shelve|]);shelve. Unshelve.
   - apply and_intro;[field parent|exact z0].
   - apply and_intro;[field parent|exact(and_left _ _ _ kids)].
   - apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ decl))].
     eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ decl))];eqs.
   - apply and_intro;[field parent|exact(and_right _ _ _ kids)].
   - apply and_intro;field parent.
   - exact(ArithmeticFusedSymbolicProductReturn.normal G K P n Zero z body raw h y mk mp kp room subj).
   - field parent.
   - field parent.
   - exact(ArithmeticDevelopedPhysicalOperandPredecessor.copy _ _ _ _ _ _ _ _ _ kp subj).
   - apply and_intro;field parent. }
 apply and_intro;[exact dom|apply and_intro;[apply and_intro;apply eq_reflexivity|apply and_intro;[exact strict|apply and_intro;[exact result|]]]].
 exact(ArithmeticFusedReturnGradeInduction.lower G P N(o 9)s body raw h(o 6)(o 7)ih strict result).
Qed.

Local Lemma returned_ren A R n D x C r ann b i j g raw h y f:
 rename_formula f(returned A R n D x C r ann b i j g raw h y)=
 returned(rename_parameters f A)(rename_parameters f R)(rn f n)(rn f D)(rn f x)(rn f C)(rr f r)
 (rn f ann)(rn f b)(rn f i)(rn f j)(rn f g)(rn f raw)(rn f h)(rn f y).
Proof. unfold returned;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.

Theorem at_charge G X A R P K N n D fn x z C T r o ann0 body0 i0 j0 g0 raw0 h0 endpoint ann body budget y Z
 (M:=obs X)(mm:derives G(conditions M))(mp:derives G(conditions P))(mk:derives G(conditions K))
 (ap:derives G(inc A P))(rp:derives G(inc R P))(sp:derives G(inc M P))(kp:derives G(inc K P))
 (room:derives G(ArithmeticFusedSymbolicLambdaReturn.price K P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(returned A R n D x C r ann0 body0 i0 j0 g0 raw0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (subj:derives G(fee K budget n z body y))(ih:derives G(prior P N(o 9)))
 (go:forall J f raw h,mv G J f->derives J(Le raw(rn f budget))->derives J(Le h(rn f budget))->
 derives J(returned(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
  (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))raw h(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair G K budget n z body y Z subj).
 intros J f raw h more br bh paid;apply(go J f raw h more br bh).
 pose proof(more _ outer)as o1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in o1.
 pose proof(more _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 exact(at_application J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f A)(rename_parameters f R)(rename_parameters f P)
 (rename_parameters f K)(rename_parameters f N)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f z)(rn f C)(rn f T)(rr f r)(rr f o)
 (rn f ann0)(rn f body0)(rn f i0)(rn f j0)(rn f g0)(rn f raw0)(rn f h0)(rn f endpoint)(rn f ann)(rn f body)raw h(rn f y)
 ltac:(lift more mm conditions_rename)ltac:(lift more mp conditions_rename)ltac:(lift more mk conditions_rename)
 ltac:(lift more ap ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more rp ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift more sp ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more kp ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift more room ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)o1
 ltac:(lift more prev returned_ren)sh paid ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.
End ArithmeticDevelopedEnclosingOperator.
Print Assumptions ArithmeticDevelopedEnclosingOperator.at_clock.
Print Assumptions ArithmeticDevelopedEnclosingOperator.at_binder.
Print Assumptions ArithmeticDevelopedEnclosingOperator.at_application.
Print Assumptions ArithmeticDevelopedEnclosingOperator.at_charge.
