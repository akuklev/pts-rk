(** Use the original product square at the actual selected beta when the
    offset prefix ends at its original depth. This includes every prefix
    consisting of zero-amount offsets, with arbitrary cutoffs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedUnchangedDepth ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedSelectedContractum
 ArithmeticDevelopedCallerSweep ArithmeticFusedSelectedResultSource ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedCopiedCall.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields. Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Lemma argument G p q n initial mark m x b F l y a i s (same:derives G(Eq m n))(src:bounds G p n initial mark)(dst:bounds G p m x b)
 (route:derives G(prefix p(key n initial mark)(key m x b)))(fire:derives G(run(fields q x b i)F l m y a s)):
 derives G(seen q n initial mark(s 0)(s 1)).
Proof.
 pose(hit:=imp_elim _ _ _ (and_right _ _ _ (ArithmeticDevelopedUnchangedDepth.along G p n initial mark m x b src dst route))same).
 pose(term0:=and_left _ _ _ hit);pose(mark0:=and_right _ _ _ hit).
 pose(physical:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fire))).
 unfold seen,ArithmeticLiftedPassProgram.fact;eapply ArithmeticFactTransport.transport;[|exact physical].
 repeat first[split|apply eq_reflexivity|exact same|exact term0|exact mark0|exact tt].
Qed.
Definition result G n k u B L H arg v h target:=forall J f ur br raised dom cod total next,mv G J f->
 wit J Shift[Zero;rn f u;ur]->wit J Substitute[Succ(rn f k);ur;rn f B;br]->
 wit J Shift[Zero;rn f u;raised]->wit J Substitute[rn f k;rn f u;rn f L;dom]->wit J Substitute[Succ(rn f k);raised;rn f H;cod]->
 wit J Substitute[Zero;rn f arg;br;total]->advance J(rn f n)br(rn f v)total next->exposed J(rn f n)total next dom cod(rn f h)->derives J(rename_formula f target).
Theorem at_sweep G n k u B L H arg h q mark v out target
 (pt:derives G(tables q))(mt:derives G(model(q 3)(q 2)(Succ(q 3))))(op:derives G(seen q n arg mark v out))
 (go:result G n k u B L H arg v h target):ArithmeticFusedSelectedResultSource.scoped_offer G n k u B L H arg h target.
Proof.
 intros K g ur br m shift body J f raised dom cod total W A P S R N Z T j more sh ds cs sub ch price walk scopes.
 pose(fg:=fun i=>f(g i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in ds;repeat rewrite rename_term_comp in cs;repeat rewrite rename_term_comp in sh;repeat rewrite rename_term_comp in price;repeat rewrite rename_term_comp in walk;repeat rewrite rename_term_comp in scopes;repeat rewrite rename_term_comp in sub.
 pose proof(both _ pt)as tabs;unfold tables in tabs;rewrite ArithmeticLiftedPassProgram.model_ren in tabs.
 eapply(ArithmeticDevelopedCallerSweep.at_copied_argument J(rr fg q)(rn fg n)(rn fg arg)(rn fg mark)(rn fg v)(rn fg out)(rn f br)total dom cod(rn fg h)W A P S R N Z T j _ tabs
 ltac:(lift both mt model_rename)ltac:(lift both op ArithmeticLiftedPassFunctionality.seen_ren)scopes sub ch price walk).
 intros I e next ext ad ex;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in ad;repeat rewrite rename_term_comp in ex.
 pose(all:=ArithmeticSourceStageSelection.compose _ _ _ _ _ both ext);pose(after:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more ext).
 pose proof(wm _ _ _ _ _ after shift)as sh0;pose proof(wm _ _ _ _ _ after body)as b0;cbn[map rename_term]in sh0,b0;repeat rewrite rename_term_comp in sh0;repeat rewrite rename_term_comp in b0.
 pose proof(wm _ _ _ _ _ ext sh)as sh1;pose proof(wm _ _ _ _ _ ext ds)as d1;pose proof(wm _ _ _ _ _ ext cs)as c1;pose proof(wm _ _ _ _ _ ext sub)as s1;
 cbn[map rename_term]in sh1,d1,c1,s1;repeat rewrite rename_term_comp in sh1;repeat rewrite rename_term_comp in d1;repeat rewrite rename_term_comp in c1;repeat rewrite rename_term_comp in s1.
 exact(go I _ _ _ _ _ _ _ next all sh0 b0 sh1 d1 c1 s1 ad ex).
Qed.
Theorem at_beta G p q n k u B L H initial mark m x b F l y a i s h target
 (same:derives G(Eq m n))(src:bounds G p n initial mark)(dst:bounds G p m x b)
 (route:derives G(prefix p(key n initial mark)(key m x b)))(fire:derives G(run(fields q x b i)F l m y a s))
 (pt:derives G(tables q))(mt:derives G(model(q 3)(q 2)(Succ(q 3))))(go:result G n k u B L H initial(s 0)h target):
 ArithmeticFusedSelectedResultSource.scoped_offer G n k u B L H initial h target.
Proof. exact(at_sweep G n k u B L H initial h q mark(s 0)(s 1)target pt mt(argument G p q n initial mark m x b F l y a i s same src dst route fire)go). Qed.
End ArithmeticDevelopedCopiedCall.
Print Assumptions ArithmeticDevelopedCopiedCall.at_beta.
