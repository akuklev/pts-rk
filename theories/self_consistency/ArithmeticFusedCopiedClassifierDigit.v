(** The dependent result at the physical argument digit in the designated
    checker. The two scripts used to pay for the initial read belong to
    the original application and its copied classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedSourcePackets ArithmeticProjectedRawInput
 ArithmeticFusedCopiedClassifierRead ArithmeticFusedCopiedClassifierSquare ArithmeticFusedPathDeclarationSquare ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticSubstitutionInterchangeConstruction ArithmeticNeutralInterchangeSquare ArithmeticSubstitutionInterchangeModelBounds ArithmeticFusedPaidReadReturn
 ArithmeticParallelPassObservation ArithmeticFusedMarkedOperandHistory ArithmeticFusedCallerDigitRead ArithmeticFusedPaidCopyBounds ArithmeticFusedPhysicalDigitScope
 ArithmeticFusedCalleeReceipt ArithmeticFusedFixedStandardRead ArithmeticFusedPricedInterchange ArithmeticGuardedSubstitutionSweep ArithmeticNeutralClassifierReadback
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticFusedCopiedClassifierDigit.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation diagram:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation upsc:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation budget:=ArithmeticFusedCopiedClassifierRead.bounds. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation recpt:=ArithmeticFusedFixedStandardRead.receipt.
Local Abbreviation raw M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Ltac fee m h:=let t:=fresh in pose proof(m _ h)as t;cbn[rename_formula]in t;rewrite iterate_rename in t;exact t.
Local Opaque iterate.

Lemma literal G M W R n k u a B s ar br ur total V (mm:derives G(conditions M))(data:derives G(diagram W R n k u a B s ar br ur total))
 (sa:sc G n ar)(sb:sc G(Succ n)br)(nn:derives G(Le n V))(aa:derives G(Le ar V))(bb:derives G(Le br V))
 (bs:derives G(Le(iterate 153 V)(syntax_bound M))):derives G(And(Le total(iterate 153 V))(raw M Zero ar br total)).
Proof.
 pose(i:=ArithmeticSubstitutionInterchangeConstruction.construct G W R n Zero k a u ur B s total br ar
   ltac:(field data)(zero G k)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)
   ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)).
 eapply ex_elim;[exact i|];unfold shift_formula;cbn[rename_formula];rewrite iterate_rename,fact_rename.
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(p:=ArithmeticNeutralInterchangeSquare.moved_pair _ W(Var 0)(rn S ar)(rn S br)(rn S total)(and_right _ _ _ (here K A)))end.
 eapply(ArithmeticFusedPaidReadReturn.raw_at _ _ _ (rename_parameters S M)(rn S V)(rn S n)(rn S ar)(rn S br)(rn S total));
 [exact(and_left _ _ _ p)|lift m mm conditions_rename|exact(upsc _ _ _ _ _ m sa)|exact(upsc _ _ _ _ _ m sb)|exact(m _ nn)|exact(m _ aa)|exact(m _ bb)|fee m bs|exact(and_right _ _ _ p)].
Qed.

Lemma follow G M p v n ar br total z last len L i y
 (mm:derives G(conditions M))(paid:derives G(fund v M))(fp:derives G(fr p))(sa:sc G n ar)(sb:sc G(Succ n)br)
 (nn:derives G(Le n(iterate 652 v)))(bb:derives G(Le br(iterate 652 v)))(zz:derives G(Le z(iterate 2202 v)))(cap:derives G(Le(p 0)(iterate 650 v)))
 (at0:derives G(pos p n ar last len L i y))(row:derives G(raw M Zero ar br total))(r:derives G(recpt M(iterate 2202 v)n total z)):
 derives G(priced M(iterate 2202 v)n y br z).
Proof.
 pose(yy:=and_right _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ cap at0)).
 pose(sy:=ArithmeticFusedPhysicalDigitScope.at_price _ _ _ _ _ _ _ _ _ _ _ mm fp sa at0 nn yy(and_left _ _ _ paid)).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1);[|exact r];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G(iterate 2202 v)A);pose(rr:=here K A);pose(J:=A::K)end.
 pose(f:=fun j=>1+j). pose(Q:=rename_parameters f M).
 assert(d:derives J(Le(Var 0)(iterate 2202(rn f v))))by(rewrite <-iterate_rename;apply under,ArithmeticClauseAssignments.variable_bound;lia).
 pose(mq:=ltac:(lift m mm conditions_rename):derives J(conditions Q)).
 eapply(ArithmeticFusedCallerDigitRead.across J Q(syntax_bound Q)(syntax_table Q)(ren f p)(rn f n)(rn f br)(rn f ar)(rn f last)(rn f len)(rn f L)(rn f i)(rn f y)(rn f total)(Var 0)(rn f z)_
 mq ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)(upsc _ _ _ _ _ m sa)(upsc _ _ _ _ _ m sb)(original_model _ _ mq)
 ltac:(lift m row fact_rename)rr ltac:(lift m at0 ArithmeticFusedMarkedOperandHistory.position_ren)).
 intros K g P a h more mp price pair;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 pose(fg:=fun j=>g(f j)). pose(both:=join _ _ _ _ _ m more).
 repeat rewrite rename_term_comp in pair.
 pose proof(more _ d)as lim;cbn[rename_formula]in lim;rewrite iterate_rename,rename_term_comp in lim.
 pose(small:=iterate 652(rn fg v)). pose(w:=iterate 2202(rn fg v)).
 assert(bounds:derives K(Le(iterate 153 small)w))by(unfold small,w;rewrite <-iterate_add;apply height_monotone;lia).
 pose proof(both _ paid)as funds;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in funds.
 assert(large:derives K(Le(iterate 164 w)(iterate 3413(rn fg v))))by(unfold w;rewrite <-iterate_add;apply height_monotone;lia).
 pose(hh:=transitive _ _ _ _ price lim).
 pose(fixed:=ArithmeticFusedPaidReadReturn.at_script K P(rename_parameters fg M)small w(rn fg n)(rn fg y)(rn fg br)(rn fg z)a h mp
 ltac:(lift both mm conditions_rename)(upsc _ _ _ _ _ both sy)(upsc _ _ _ _ _ both sb)ltac:(fee both nn)ltac:(fee both yy)ltac:(fee both bb)
 bounds ltac:(fee both zz)hh(transitive _ _ _ _ large(and_left _ _ _ funds))(transitive _ _ _ _ large(and_right _ _ _ funds))pair).
 exact(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ a h(transitive _ _ _ _ (and_left _ _ _ fixed)bounds)hh(and_right _ _ _ fixed)).
Qed.

Theorem at_source G Q P M W R n k u a B s ar br ur total h T rawT d z v p last len L i y
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mm:derives G(conditions M))(paid:derives G(fund v M))
 (data:derives G(diagram W R n k u a B s ar br ur total))(source:derives G(read Q(Succ n)s h T))
 (copy:derives G(raw P k u T rawT))(target:derives G(read P n rawT d z))(room:derives G(budget v n rawT d z h))
 (fp:derives G(fr p))(cap:derives G(Le(p 0)(iterate 650 v)))(at0:derives G(pos p n ar last len L i y))
 (nn:derives G(Le n(iterate 652 v)))(bb:derives G(Le br(iterate 652 v))):derives G(priced M(iterate 2202 v)n y br z).
Proof.
 eapply(ArithmeticFusedCopiedClassifierSquare.scopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ data);intros J f m sa sb.
 pose(Q1:=rename_parameters f Q). pose(P1:=rename_parameters f P). pose(M1:=rename_parameters f M). pose(v1:=rn f v).
 pose proof(m _ data)as site;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in site.
 pose proof(m _ paid)as funds;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in funds.
 pose proof(m _ at0)as loc;rewrite ArithmeticFusedMarkedOperandHistory.position_ren in loc.
 pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(sz:=ltac:(fee m cap):derives J(Le((ren f p)0)(iterate 650 v1))).
 pose(aa:=and_left _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ sz loc)).
 pose(V:=iterate 652 v1).
 assert(small:derives J(Le(iterate 153 V)(iterate 1650 v1)))by(unfold V;rewrite <-iterate_add;apply height_monotone;lia).
 pose(top:=height_monotone 1650 3413 ltac:(lia)J v1).
 pose(pair:=literal J M1(rn f W)(rn f R)(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f s)(rn f ar)(rn f br)(rn f ur)(rn f total)V mm1 site sa sb
 ltac:(fee m nn)aa ltac:(fee m bb)(transitive _ _ _ _ small(transitive _ _ _ _ top(and_left _ _ _ funds)))).
 pose proof(m _ room)as bounds;rewrite ArithmeticFusedCopiedClassifierRead.bounds_ren in bounds.
 pose(cost:=height_monotone 2202 3413 ltac:(lia)J v1).
 pose(evidence:=ArithmeticFusedPricedInterchange.fixed J M1 v1(rn f n)(rn f total)(rn f z)mm1
 (transitive _ _ _ _ ltac:(field bounds)(height_monotone 1451 1650 ltac:(lia)J v1))(transitive _ _ _ _ (and_left _ _ _ pair)small)
 (transitive _ _ _ _ cost(and_left _ _ _ funds))(transitive _ _ _ _ cost(and_right _ _ _ funds))).
 pose(rd:=ArithmeticFusedCopiedClassifierRead.at_source J Q1 P1(rn f W)(rn f R)(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f s)(rn f ar)(rn f br)(rn f ur)(rn f total)(rn f h)(rn f T)(rn f rawT)(rn f d)(rn f z)v1 _
 ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)site ltac:(lift m source ArithmeticTypedSourcePackets.read_rename)ltac:(lift m copy fact_rename)
 ltac:(lift m target ArithmeticTypedSourcePackets.read_rename)bounds evidence).
 rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 exact(follow J M1(ren f p)v1(rn f n)(rn f ar)(rn f br)(rn f total)(rn f z)(rn f last)(rn f len)(rn f L)(rn f i)(rn f y)mm1 funds
 ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)sa sb ltac:(fee m nn)ltac:(fee m bb)
 (transitive J (rn f z) _ _ ltac:(field bounds)(height_monotone 1451 2202 ltac:(lia)J v1))sz loc(and_right _ _ _ pair)rd).
Qed.
End ArithmeticFusedCopiedClassifierDigit.
Print Assumptions ArithmeticFusedCopiedClassifierDigit.at_source.
