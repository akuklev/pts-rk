(** A source substitution and a normal digit of its operand history
    supply the entire raw-substitution/readback row in one compact checker.
    The price fits the 1,150-row limit of the original typing induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier
 ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSyntax ArithmeticFusedOperandDigitBudget ArithmeticFusedOperandDigitRead
 ArithmeticFusedPaidFiringRead ArithmeticFusedPaidCopyBounds ArithmeticNeutralTraceReadback ArithmeticFusedMarkedOperandHistory ArithmeticParallelPassObservation
 ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBinderRows ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticConstructedStandardReadbackSyntax ArithmeticNeutralSquarePrice ArithmeticDomainSyntax ArithmeticSingleModelSelection.
Module ArithmeticFusedOperandDigitCompact.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation upper:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Opaque iterate.

Theorem in_checker G Q N p v n k u a x last len L j y Z (mq:derives G(conditions Q))(mn:derives G(conditions N))(fp:derives G(frame p))
 (small:derives G(Le(syntax_bound Q)v))(nn:derives G(Le n v))(op:derives G(raw Q Substitute[k;u;a;x]))(sx:sc G n x)
 (loc:derives G(pos p n x last len L j y))(normal:derives G(nf N n y))(fits:derives G(Le x(p 0)))(budget:derives G(fee p len v))
 (K:parameters)(mk:derives G(conditions K))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (use:forall J f h,mv G J f->derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f a)(rn f x)h(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(walk:=ArithmeticFusedOperandDigitRead.prefix_to_digit _ _ _ _ _ _ _ _ _ _ mn fp loc normal).
 pose(xx:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;a;x]3 op))small).
 pose(yy:=and_right _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ budget)loc)).
 pose(top:=increasing 256 G v). pose(charge:=ArithmeticNeutralTraceReadback.budget p n y len v).
 pose(pack:=ArithmeticNeutralTraceReadback.read _ _ _ _ _ _ _ _ fp mn normal sx(transitive _ _ _ _ nn top)(transitive _ _ _ _ xx top)fits walk).
 pose(price:=ArithmeticFusedOperandDigitBudget.package G p n y len v nn yy budget).

 pose(raw1:=ArithmeticModelCarrier.original_fact G(syntax_bound Q)(syntax_bound K)(syntax_table Q)(syntax_table K)Substitute _
   (transitive _ _ _ _ small(transitive _ _ _ _ (increasing 1077 G v)bs))(original_model _ _ mq)(original_model _ _ mk)op).
 eapply(ArithmeticFusedPaidFiringRead.open_paid G K charge n x y(iterate 1077 v)_ mk pack price bs bn).
 intros J f d m _ rd;eapply(use J f d m);apply and_intro;[lift m raw1 fact_rename|exact rd].
Qed.

Theorem at_digit G Q N p v n k u a x last len L j y Z (mq:derives G(conditions Q))(mn:derives G(conditions N))(fp:derives G(frame p))
 (small:derives G(Le(syntax_bound Q)v))(nn:derives G(Le n v))(op:derives G(raw Q Substitute[k;u;a;x]))(sx:sc G n x)
 (loc:derives G(pos p n x last len L j y))(normal:derives G(nf N n y))(fits:derives G(Le x(p 0)))(budget:derives G(fee p len v))
 (use:forall J f K h,mv G J f->derives J(conditions K)->derives J(upper K(iterate 1150(rn f v)))->
  derives J(row K(rn f n)(rn f k)(rn f u)(rn f a)(rn f x)h(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticFusedOperandDigitBudget.choose G v Z);intros J f K m mk cap bs bn.
 pose(fg:=fun (g:nat->nat) z=>g(f z)).
 eapply(in_checker J(rename_parameters f Q)(rename_parameters f N)(rr f p)(rn f v)(rn f n)(rn f k)(rn f u)(rn f a)(rn f x)
  (rn f last)(rn f len)(rn f L)(rn f j)(rn f y)_ ltac:(lift m mq conditions_rename)ltac:(lift m mn conditions_rename)
  ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)(m _ small)(m _ nn)ltac:(lift m op fact_rename)
  (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)ltac:(lift m loc ArithmeticFusedMarkedOperandHistory.position_ren)
  ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)(m _ fits)ltac:(pose proof(m _ budget)as paid0;unfold fee in paid0;cbn[rename_formula]in paid0;rewrite !iterate_rename in paid0;exact paid0)K mk bs bn).
 intros H g h more row0;rewrite ArithmeticDomainSyntax.rename_formula_comp. rewrite !rename_term_comp in row0.
 eapply(use H(fg g)(rename_parameters g K)h(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)ltac:(lift more mk conditions_rename));[|exact row0].
 pose proof(more _ cap)as cap1;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename,rename_term_comp in cap1.
 apply and_intro;eapply transitive;[exact(and_left _ _ _ cap1)|apply height_monotone;lia|exact(and_right _ _ _ cap1)|apply height_monotone;lia].
Qed.
End ArithmeticFusedOperandDigitCompact.
Print Assumptions ArithmeticFusedOperandDigitCompact.in_checker.
Print Assumptions ArithmeticFusedOperandDigitCompact.at_digit.
