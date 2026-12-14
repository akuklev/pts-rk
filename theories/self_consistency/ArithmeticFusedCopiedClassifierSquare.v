(** Evaluate the original dependent application classifier after an outer
    substitution and at a specified digit of the copied argument. The
    lifted codomain and the argument can both still contain redexes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationSquare ArithmeticScopeCarrier
 ArithmeticShiftEnvelopes ArithmeticShiftOutputScope ArithmeticSubstitutionScope ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFusedCallerDigitRead ArithmeticFusedMarkedOperandHistory ArithmeticParallelPassObservation
 ArithmeticSubstitutionInterchangeConstruction ArithmeticNeutralInterchangeSquare ArithmeticSubstitutionInterchangeModelBounds ArithmeticTypedSourcePackets
 ArithmeticGuardedSubstitutionSweep ArithmeticNeutralClassifierReadback ArithmeticDomainSyntax ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationClassifier
 ArithmeticFusedPathDeclarationNeutralSquare ArithmeticCapturedBinderRows ArithmeticNormalHistorySyntax ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedCopiedClassifierSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation diag:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation upsc:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation orig W R:=(model W R(Succ W)).
Local Abbreviation op W R tag xs:=(fact R(Succ W)tag xs). Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation scope_cap:=ArithmeticScopeCarrier.scope_limit. Local Abbreviation shift_cap:=ArithmeticShiftEnvelopes.limit.

Lemma scopes G W R n k u a B s ar br ur total Z (data:derives G(diag W R n k u a B s ar br ur total))
 (go:forall J f,mv G J f->sc J(rn f n)(rn f ar)->sc J(Succ(rn f n))(rn f br)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G(Add(scope_cap W)(shift_cap W)));intros J f T m mt.
 cbn[rename_term]in mt;rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticShiftEnvelopes.limit_rename in mt.
 pose(w:=rn f W). pose(V:=Add(scope_cap w)(shift_cap w)).
 pose proof(m _ data)as old;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in old.
 pose(s0:=ArithmeticAdditionCancellation.extend_right J(scope_cap w)(shift_cap w)).
 pose(l0:=ArithmeticDigitBounds.extend_left J(scope_cap w)(shift_cap w)).
 pose(mr:=and_left _ _ _ old).
 assert(su:derives J(op w(rn f R)Scope[rn f n;rn f u]))by field old.
 assert(sh:derives J(op w(rn f R)Shift[Zero;rn f u;rn f ur]))by field old.
 pose(move:=fun tag xs (h:derives J(op w(rn f R)tag xs))=>ArithmeticScopeCarrier.lift_fact J w V(rn f R)T tag xs s0 mr mt h).
 pose(raised:=ArithmeticShiftOutputScope.output_scope J w(rn f R)V T(rn f n)Zero(rn f u)(rn f ur)mr mt l0(zero _ _)su(move _ _ sh)).
 eapply(go J f m);exists V,T;split;[exact mt| |exact mt|].
 - eapply(ArithmeticSubstitutionScope.scope_substitute J w V(rn f R)T(rn f n)(rn f k)(rn f u)(rn f a)(rn f ar)s0 mr mt);
   [field old|field old|exact(move _ _ su)|field old].
 - eapply(ArithmeticSubstitutionScope.scope_substitute J w V(rn f R)T(Succ(rn f n))(Succ(rn f k))(rn f ur)(rn f B)(rn f br)s0 mr mt);
   [apply ArithmeticSuccessorDeductions.successor_monotone;field old|field old|exact raised|field old].
Qed.

Lemma total_scope G W R n k u a B s ar br ur total Z (data:derives G(diag W R n k u a B s ar br ur total))
 (go:forall J f,mv G J f->sc J(rn f n)(rn f total)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G(scope_cap W));intros J f V m mv0.
 rewrite ArithmeticScopeCarrier.scope_limit_rename in mv0.
 pose(w:=rn f W). pose(W1:=scope_cap w).
 pose proof(m _ data)as r;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in r.
 pose(mr:=and_left _ _ _ r).
 pose(copy:=fun tag xs (d:derives J(op w(rn f R)tag xs))=>ArithmeticScopeCarrier.lift_fact J w W1(rn f R)V tag xs(reflexive _ _)mr mv0 d).
 assert(sa:derives J(op W1 V Scope[Succ(rn f n);rn f a]))by(apply copy;field r).
 assert(su:derives J(op W1 V Scope[rn f n;rn f u]))by(apply copy;field r).
 assert(ss:derives J(op W1 V Scope[Succ(rn f n);rn f s])).
 {eapply(ArithmeticSubstitutionScope.scope_substitute J w W1(rn f R)V(Succ(rn f n))Zero(rn f a)(rn f B)(rn f s)(reflexive _ _)mr mv0);
   [apply zero|field r|exact sa|field r]. }
 assert(st:derives J(op W1 V Substitute[rn f k;rn f u;rn f s;rn f total]))by(apply copy;field r).
 eapply(ArithmeticProjectedRawInput.fresh J(scope_cap W1));intros K g T more mt.
 rewrite ArithmeticScopeCarrier.scope_limit_rename in mt;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(v:=rn g W1). pose(mv1:=ltac:(lift more mv0 model_rename):derives K(orig v(rn g V))).
 pose(both:=join _ _ _ _ _ m more).
 apply(go K _ both);exists(scope_cap v),T;split;[exact mt|].
 assert(vu:derives K(op v(rn g V)Scope[rn g(rn f n);rn g(rn f u)]))by(lift more su fact_rename).
 assert(d:derives G(Le k n))by field data.
 pose(h:=ArithmeticSubstitutionScope.scope_substitute K v(scope_cap v)(rn g V)T(rn g(rn f n))(rn g(rn f k))(rn g(rn f u))(rn g(rn f s))(rn g(rn f total))
 (reflexive _ _)mv1 mt(more _ (m _ d)) ltac:(lift more ss fact_rename)
 (ArithmeticScopeCarrier.lift_fact _ _ _ _ _ _ _ (reflexive _ _)mv1 mt vu) ltac:(lift more st fact_rename)).
 repeat rewrite rename_term_comp in h;exact h.
Qed.

Definition reads G n y br z d goal:=ArithmeticFusedMarkedOperandHistory.bounded_reads G n y br z d goal.
Lemma at_raw G W R n k u a B s ar br ur total P d z p end0 len L i y Z
 (data:derives G(diag W R n k u a B s ar br ur total))(mp:derives G(conditions P))(run:derives G(read P n total d z))
 (pm:derives G(frame p))(at0:derives G(pos p n ar end0 len L i y))(operand:sc G n ar)(cod:sc G(Succ n)br)
 (use:reads G n y br z d Z):derives G Z.
Proof.
 pose(inter:=ArithmeticSubstitutionInterchangeConstruction.construct G W R n Zero k a u ur B s total br ar
   ltac:(field data)(zero G k)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)
   ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)).
 eapply ex_elim;[exact inter|].
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(q:=ArithmeticNeutralInterchangeSquare.moved_pair _ W(Var 0)(rn S ar)(rn S br)(rn S total)(and_right _ _ _ (here K A)))end.
 eapply(ArithmeticFusedCallerDigitRead.across _(rename_parameters S P)(ArithmeticSubstitutionInterchangeModelBounds.output(rn S W))(Var 0)(ren S p)
   (rn S n)(rn S br)(rn S ar)(rn S end0)(rn S len)(rn S L)(rn S i)(rn S y)(rn S total)(rn S d)(rn S z)).
 - lift m mp conditions_rename.
 - lift m pm ArithmeticParallelPassObservation.frame_rename.
 - exact(upsc _ _ _ _ _ m operand).
 - exact(upsc _ _ _ _ _ m cod).
 - exact(and_left _ _ _ q).
 - exact(and_right _ _ _ q).
 - lift m run ArithmeticTypedSourcePackets.read_rename.
 - lift m at0 ArithmeticFusedMarkedOperandHistory.position_ren.
 - intros J g M x h more mm cost rd;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   repeat rewrite rename_term_comp in cost;repeat rewrite rename_term_comp in rd.
   exact(use J _ M x h(join _ _ _ _ _ m more)mm cost rd).
Qed.
Theorem at_diagram G W R n k u a B s ar br ur total P d z p end0 len L i y Z
 (data:derives G(diag W R n k u a B s ar br ur total))(mp:derives G(conditions P))(run:derives G(read P n total d z))
 (pm:derives G(frame p))(at0:derives G(pos p n ar end0 len L i y))(use:reads G n y br z d Z):derives G Z.
Proof.
 eapply(scopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ data);intros J g m sa sb.
 eapply(at_raw J(rn g W)(rn g R)(rn g n)(rn g k)(rn g u)(rn g a)(rn g B)(rn g s)(rn g ar)(rn g br)(rn g ur)(rn g total)
   (rename_parameters g P)(rn g d)(rn g z)(ren g p)(rn g end0)(rn g len)(rn g L)(rn g i)(rn g y)).
 - lift m data ArithmeticFusedPathDeclarationSquare.diagram_ren.
 - lift m mp conditions_rename.
 - lift m run ArithmeticTypedSourcePackets.read_rename.
 - lift m pm ArithmeticParallelPassObservation.frame_rename.
 - lift m at0 ArithmeticFusedMarkedOperandHistory.position_ren.
 - exact sa.
 - exact sb.
 - intros K f M x h more mm cost rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in cost;repeat rewrite rename_term_comp in rd.
   exact(use K _ M x h(join _ _ _ _ _ m more)mm cost rd).
Qed.
End ArithmeticFusedCopiedClassifierSquare.
Print Assumptions ArithmeticFusedCopiedClassifierSquare.at_diagram.
