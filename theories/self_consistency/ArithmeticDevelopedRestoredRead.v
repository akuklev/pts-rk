(** Read the two actual components of the restored classifier, with the
    lifted replacement and successor cutoff in the dependent codomain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup
 ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticQuoteOutputSyntax ArithmeticFusedOuterCompareRows ArithmeticFusedRetainedSelectedDomain
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedMarkedCallerReturn ArithmeticDevelopedRestoredClassifier ArithmeticDevelopedCertifiedShift
 ArithmeticSubstitutionNodeView ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax.
Module ArithmeticDevelopedRestoredRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation pi:=(binary TPi). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers. Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation raw M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs).
Local Abbreviation quote M n t:=(ArithmeticQuoteOutputSyntax.certificate true(normal_bound M)(normal_table M)n t).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Lemma syntax_ren M op xs f:rename_formula f(raw M op xs)=raw(rename_parameters f M)op(map(rn f)xs).
Proof. apply fact_rename. Qed.
Definition paid M n k x U V A B:=And(raw M Substitute[k;x;pi U V;pi A B])(And(quote M n A)(quote M(Succ n)B)).
Lemma paid_ren M n k x U V A B f:rename_formula f(paid M n k x U V A B)=paid(rename_parameters f M)(rn f n)(rn f k)(rn f x)(rn f U)(rn f V)(rn f A)(rn f B).
Proof. unfold paid;cbn[rename_formula];rewrite fact_rename,!ArithmeticQuoteOutputSyntax.certificate_rename;cbn[map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma purchase G P M n k D E x op U V A B (mp:derives G(conditions P))(mm:derives G(conditions M))(wide:derives G(covers M P))
 (cash:derives G(radius(normal_bound P)M))(replace:derives G(ty P n D x(pi A B)))(original:derives G(ty P(Succ n)E op(pi U V)))
 (cut:derives G(Le k n))(wk:derives G(link k(pi A B)(pi U V))):derives G(paid M n k x U V A B).
Proof.
 pose(res:=ArithmeticDevelopedRestoredClassifier.restore G P M n k D E x op U V A B mp mm wide cash replace original cut wk).
 pose(size:=ArithmeticRankStampNodes.visible G P n D x(pi A B)3 replace).
 apply and_intro;[exact(and_left _ _ _ res)|apply and_intro].
 - eapply ArithmeticFusedRetainedSelectedDomain.quote_domain;[exact mm|exact cash|exact(ArithmeticRankStampNodes.visible G P n D x(pi A B)0 replace)|
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact size]|exact(and_left _ _ _ (and_right _ _ _ res))].
 - eapply ArithmeticFusedRetainedSelectedDomain.quote_domain;[exact mm|exact cash|exact(ArithmeticRankStampNodes.visible G P(Succ n)E op(pi U V)0 original)|
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact size]|exact(and_right _ _ _ (and_right _ _ _ res))].
Qed.
Definition result G M n k x U V A B Z:=forall J f ur da db,mv G J f->derives J(raw(rename_parameters f M)Shift[Zero;rn f x;ur])->
 derives J(row(rename_parameters f M)(rn f n)(rn f k)(rn f x)(rn f U)(rn f A)da(rn f A))->
 derives J(row(rename_parameters f M)(Succ(rn f n))(Succ(rn f k))ur(rn f V)(rn f B)db(rn f B))->derives J(rename_formula f Z).
Lemma open_rows G M n k x U V A B Z(mm:derives G(conditions M))(cert:derives G(paid M n k x U V A B))(go:result G M n k x U V A B Z):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(syntax_bound M));[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.PiNode
 (syntax_bound M)(syntax_table M)k x U V(pi A B)(original_model _ _ mm)(and_left _ _ _ cert))].
 unfold ArithmeticQuantifierBlocks.raise;pose(f:=fun i=>3+i).
 match goal with |-derives (?H::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(syntax_bound M)H);pose(J:=H::K);pose(ds:=here K H)end.
 pose proof(and_left _ _ _ ds)as same;unfold ArithmeticClauseFormula.up in same;rewrite ArithmeticBinaryConstructors.binary_rename in same.
 pose(ea:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ same));pose(eb:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ same)).
 pose(M0:=rename_parameters f M).
 assert(left:derives J(raw M0 Substitute[rn f k;rn f x;rn f U;rn f A]))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ds)))];eqs).
 assert(right:derives J(raw M0 Substitute[Succ(rn f k);Var 0;rn f V;rn f B]))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ds)))];eqs).
 assert(shifted:derives J(raw M0 Shift[Zero;rn f x;Var 0]))by exact(and_left _ _ _ (and_right _ _ _ ds)).
 pose proof(m _ cert)as quoted;rewrite paid_ren in quoted.
 eapply(ArithmeticFusedOuterCompareRows.open_quote J M0(rn f n)(rn f A)_ (and_left _ _ _ (and_right _ _ _ quoted))).
 intros K g ext da readA.
 pose proof(ext _ (and_right _ _ _ (and_right _ _ _ quoted)))as qb;rewrite ArithmeticQuoteOutputSyntax.certificate_rename in qb.
 eapply(ArithmeticFusedOuterCompareRows.open_quote K(rename_parameters g M0)(Succ(rn g(rn f n)))(rn g(rn f B))_ qb).
 intros L h ext2 db readB.
 pose(fg:=fun i=>g(f i));pose(fgh:=fun i=>h(fg i)).
 pose(mv0:=join _ _ _ _ _ (join _ _ _ _ _ m ext) ext2).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go L fgh(rn h(rn g(Var 0)))(rn h da)db mv0).
 - pose proof(ext2 _ (ext _ shifted))as z;rewrite !syntax_ren in z;cbn[map rename_term]in z;unfold M0 in z;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in z;exact z.
 - apply and_intro.
   + pose proof(ext2 _ (ext _ left))as z;rewrite !syntax_ren in z;cbn[map]in z;unfold M0 in z;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in z;exact z.
   + pose proof(ext2 _ readA)as z;rewrite ArithmeticTypedSourcePackets.read_rename in z;unfold M0 in z;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in z;exact z.
 - apply and_intro.
   + pose proof(ext2 _ (ext _ right))as z;rewrite !syntax_ren in z;cbn[map rename_term]in z;unfold M0 in z;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in z;exact z.
   + unfold M0 in readB;cbn[rename_term]in readB;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in readB;exact readB.
Qed.
(** The physical lambda supplies the product shape only when its actual
    firing is opened. The two original typing judgments already fund the
    checker, the substitution and both reads. *)
Definition recovery G n x k V U H:=forall J f A B Z,mv G J f->derives J(Eq(rn f V)(pi A B))->
 (forall K g M,mv J K g->derives K(conditions M)->
   result K M(rn g(rn f n))(rn g(rn f k))(rn g(rn f x))(rn g(rn f U))(rn g(rn f H))(rn g A)(rn g B)(rename_formula g Z))->derives J Z.
Theorem available G P n k D E x op V U H (cfg:derives G(conditions P))(replace:derives G(ty P n D x V))
 (caller:derives G(ty P(Succ n)E op(pi U H)))(cut:derives G(Le k n))(weaken:derives G(link k V(pi U H))):recovery G n x k V U H.
Proof.
 intros J f A B Z more shape.
 intros go;eapply(ArithmeticDevelopedRestoredClassifier.supply J(rename_parameters f P)Z).
 intros K g M ext mc wide price.
 pose(fg:=fun i=>g(f i));pose(both:=join _ _ _ _ _ more ext).
 assert(lt:derives K(ty(rename_parameters fg P)(rn fg n)(rn fg D)(rn fg x)(pi(rn g A)(rn g B)))).
 { pose proof(both _ replace)as old;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in old.
   pose proof(ext _ shape)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in eq0.
   eapply ArithmeticFactTransport.transport;[|exact old];eqs. }
 pose proof(both _ caller)as old;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in old.
 pose proof(both _ weaken)as shift;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in shift.
 pose proof(ext _ shape)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in eq0.
 assert(wk:derives K(link(rn fg k)(pi(rn g A)(rn g B))(pi(rn fg U)(rn fg H)))).
 { eapply(ArithmeticDevelopedCertifiedShift.open_witness K _ _ _ _ shift);intros L h R next data;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
   pose proof(next _ eq0)as e;cbn[rename_formula]in e.
   eapply ArithmeticDevelopedCertifiedShift.record;[exact(and_left _ _ _ data)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ data)];eqs]. }
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in wide,price.
 eapply(open_rows K M(rn fg n)(rn fg k)(rn fg x)(rn fg U)(rn fg H)(rn g A)(rn g B)_ mc).
 - eapply purchase;[lift both cfg conditions_rename|exact mc|exact wide|exact price|exact lt|exact old|exact(both _ cut)|exact wk].
 - pose(next:=go K g M ext mc);rewrite !rename_term_comp in next;exact next.
Qed.
End ArithmeticDevelopedRestoredRead.
Print Assumptions ArithmeticDevelopedRestoredRead.open_rows.
Print Assumptions ArithmeticDevelopedRestoredRead.available.
