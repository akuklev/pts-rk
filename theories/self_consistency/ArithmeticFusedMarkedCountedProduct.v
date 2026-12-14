(** At the original marked application, carry the paid read across the
    two dependent substitutions and project both read scripts in the
    named return checker, including the shift at the codomain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedSourcePackets
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticFusedCompactSpineOrigin ArithmeticFusedCopiedClassifierCut ArithmeticCapturedBinderRows
 ArithmeticCapturedBinderRead ArithmeticNormalizedApplicationOrigin ArithmeticProjectedRawInput ArithmeticTypedSourceTransfer ArithmeticBinaryConstructors
 ArithmeticFusedCompactVariableOrigin ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
From PTSrk.SelfConsistency Require Import ArithmeticFusedCountedProductCut ArithmeticFusedPricedInterchange ArithmeticFusedCountedObserver ArithmeticFusedPathDeclarationSquare.
Module ArithmeticFusedMarkedCountedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation script:=ArithmeticCapturedBinderRead.script. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation raw M k a t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;a;t;x]).
Local Abbreviation shift M a l:=(fact(syntax_table M)(Succ(syntax_bound M))Shift[Zero;a;l]).
Local Opaque iterate.
Local Ltac funds m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.

Definition projected G M v n k a L U z X:=forall J f l ar br h dh dk A B,mv G J f->
 derives J(Le(pi ar br)(iterate 153(rn f v)))->derives J(Le h(iterate 2352(rn f v)))->
 derives J(Eq(rn f z)(pi A B))->derives J(Eq h(script false dh dk))->
 derives J(And(Le(Succ dh)h)(Le(Succ dk)h))->derives J(shift(rename_parameters f M)(rn f a)l)->
 derives J(row(rename_parameters f M)(rn f n)(rn f k)(rn f a)(rn f L)ar dh A)->
 derives J(row(rename_parameters f M)(Succ(rn f n))(Succ(rn f k))l(rn f U)br dk B)->derives J(rename_formula f X).

Lemma components G M v n k a L U x h z X (mm:derives G(conditions M))(cost:derives G(Le x(iterate 153 v)))(pay:derives G(Le h(iterate 2352 v)))
 (whole:derives G(row M n k a(pi L U)x h z))(go:projected G M v n k a L U z X):derives G X.
Proof.
 eapply(ArithmeticCapturedBinderRows.project G M false n k a(pi L U)L U x h z X mm(eq_reflexivity _ _)whole).
 intros J f l ar br dh dk A B move shape ez eh sl rl rr.
 eapply(go J f l ar br(rn f h)dh dk A B move);[|funds move pay|exact ez|exact eh|exact(ArithmeticCapturedBinderRows.scripts J false _ _ _ eh)|exact sl|exact rl|exact rr].
 eapply left_equality;[exact shape|funds move cost].
Qed.
Lemma carry G M v n k a L U z X J f (m:mv G J f)(go:projected G M v n k a L U z X):
 projected J(rename_parameters f M)(rn f v)(rn f n)(rn f k)(rn f a)(rn f L)(rn f U)(rn f z)(rename_formula f X).
Proof.
 intros K g l ar br h dh dk A B more cost pay ez eh low sl rl rr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !rename_term_comp in cost,pay,ez. rewrite ArithmeticCapturedBetaEndpoint.model_comp in sl,rl,rr.
 unfold shift in sl;repeat rewrite rename_term_comp in sl;repeat rewrite rename_term_comp in rl;repeat rewrite rename_term_comp in rr.
 exact(go K _ l ar br h dh dk A B (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)cost pay ez eh low sl rl rr).
Qed.
Lemma from_count G Q M label v n k a D f y L U o old B c z W R X
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(ml:derives G(conditions(obs label)))
 (inc:derives G(ArithmeticTypedSourceTransfer.includes Q(obs label)))(parent:derives G(typed Q(Succ n)D(app f y)(pi L U)))
 (signed:derives G(orig label(Succ n)D f y(pi L U)o))(cut:derives G(Le k n))(sa:sc G n a)
 (mt:derives G(model W R(Succ W)))(sub0:derives G(fact R(Succ W)Substitute[k;a;o 6;old]))(start:derives G(ArithmeticFusedCountedObserver.packet B n old c z))(cn:derives G(Le(normal_bound Q)v))(aa:derives G(Le a v))
 (hh:derives G(Le c(iterate 1650 v)))(zz:derives G(Le z(iterate 1650 v)))
 (bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(bn:derives G(Le(iterate 2352 v)(normal_bound M)))
 (go:projected G M v n k a L U z X):derives G X.
Proof.
 pose(orig0:=and_left _ _ _ (and_right _ _ _ signed)).
 eapply(ArithmeticFusedCompactSpineOrigin.from_parent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X mq ml inc parent orig0).
 intros J g d s move fs;rewrite ArithmeticBinaryConstructors.binary_rename in fs.
 assert(dependent:derives J(read(rename_parameters g Q)(Succ(rn g n))(rn g(o 6))d(pi(rn g L)(rn g U))))by field fs.
 pose(M1:=rename_parameters g M).
 eapply(ArithmeticFusedCountedProductCut.copied J(rename_parameters g Q)M1(rn g v)(rn g n)(rn g k)(rn g a)(rn g(o 6))d(pi(rn g L)(rn g U))
 (rn g W)(rn g R)(rn g old)(rn g c)(rn g z)(rn g B)_ ltac:(lift move mq conditions_rename)ltac:(lift move mm conditions_rename)(move _ cut)
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sa)dependent ltac:(lift move mt model_rename)ltac:(lift move sub0 fact_rename)
 ltac:(lift move start ArithmeticFusedCountedObserver.packet_ren)(move _ cn)(move _ aa)ltac:(funds move hh)ltac:(funds move zz)ltac:(funds move bs)ltac:(funds move bn)).
 intros K l x j more price paid sub rd;rewrite ArithmeticBinaryConstructors.binary_rename in sub.
 eapply(components K(rename_parameters l M1)(rn l(rn g v))(rn l(rn g n))(rn l(rn g k))(rn l(rn g a))(rn l(rn g L))(rn l(rn g U))x j(rn l(rn g z))_
 ltac:(pose proof(move _ mm)as km;rewrite conditions_rename in km;lift more km conditions_rename)price paid(and_intro _ _ _ sub rd)).
 exact(carry _ _ _ _ _ _ _ _ _ _ _ _ more (carry _ _ _ _ _ _ _ _ _ _ _ _ move go)).
Qed.

Theorem at_square G Q P M label v n k a D f y L U o W R ar br ur total na nb ha hb after d z X
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mm:derives G(conditions M))(ml:derives G(conditions(obs label)))
 (inc:derives G(ArithmeticTypedSourceTransfer.includes Q(obs label)))(parent:derives G(typed Q(Succ n)D(app f y)(pi L U)))
 (signed:derives G(orig label(Succ n)D f y(pi L U)o))
 (square:derives G(ArithmeticFusedPathDeclarationSquare.diagram W R n k a y(o 1)(o 6)ar br ur total))
 (left:derives G(read P n ar ha na))(right:derives G(read P(Succ n)br hb nb))
 (raw:derives G(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;na;nb;after]))(paid:derives G(read M n after d z))
 (room:derives G(ArithmeticFusedPricedInterchange.budget P v n after d z))(cn:derives G(Le(normal_bound Q)v))(aa:derives G(Le a v))
 (bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(bn:derives G(Le(iterate 2352 v)(normal_bound M)))
 (go:projected G M v n k a L U z X):derives G X.
Proof.
 eapply(ArithmeticFusedPricedInterchange.at_square G P M W R v n k a y(o 1)(o 6)ar br ur total na nb ha hb after d z X mp mm square left right raw paid room).
 intros J g B c move price cert.
 pose(Q1:=rename_parameters g Q). pose(M1:=rename_parameters g M). pose(lab:=ArithmeticSelectedStampWitness.ren g label).
 pose proof(move _ square)as sq;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in sq.
 assert(su:sc J(rn g n)(rn g a))by(exists(rn g W),(rn g R);split;field sq).
 pose proof(move _ parent)as pt;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename in pt.
 pose proof(move _ signed)as si;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in si.
 pose proof(move _ room)as budget;rewrite ArithmeticFusedPricedInterchange.budget_ren in budget.
 eapply(from_count J Q1 M1 lab(rn g v)(rn g n)(rn g k)(rn g a)(rn g D)(rn g f)(rn g y)(rn g L)(rn g U)
 (fun i=>rn g(o i))(rn g total)B c(rn g z)(rn g W)(rn g R)_).
 - lift move mq conditions_rename. - lift move mm conditions_rename. - lift move ml conditions_rename.
 - lift move inc ArithmeticTypedSourceTransfer.includes_rename. - exact pt. - exact si. - field sq. - exact su.
 - field sq. - field sq. - exact cert. - exact(move _ cn). - exact(move _ aa). - exact price.
 - eapply transitive;[|apply(height_monotone 1451 1650);lia];field budget.
 - funds move bs. - funds move bn. - exact(carry _ _ _ _ _ _ _ _ _ _ _ _ move go).
Qed.
End ArithmeticFusedMarkedCountedProduct.
Print Assumptions ArithmeticFusedMarkedCountedProduct.at_square.
