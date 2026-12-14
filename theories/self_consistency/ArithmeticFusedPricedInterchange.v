(** Price a dependent interchange at the two actual component reads.
    Recover a counted path to the original occurrence and realize it in
    the named checker using its numerical source and count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTermTowerBounds ArithmeticFusedInterchangedRead
 ArithmeticFusedReadPrefix ArithmeticFusedCompressedRead ArithmeticFusedCountedObserver ArithmeticFusedInterchangePrice ArithmeticFusedScalarRead
 ArithmeticFusedFixedStandardRead ArithmeticFusedPathDeclarationSquare ArithmeticSourceSubstitutionPrefixModels ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax.
Module ArithmeticFusedPricedInterchange.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation packet:=ArithmeticFusedCountedObserver.packet. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation data:=ArithmeticSourceSubstitutionPrefixModels.data. Local Abbreviation site:=ArithmeticSourceSubstitutionPrefixModels.site.
Local Abbreviation slots:=ArithmeticFusedInterchangedRead.slots. Local Abbreviation cost:=ArithmeticFusedInterchangePrice.cost.
Local Abbreviation diag:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation receipt:=ArithmeticFusedFixedStandardRead.receipt.
Local Opaque iterate.

Definition budget P v n after d z:=And(Le(syntax_bound P)(iterate 1150 v))(And(Le(normal_bound P)(iterate 1150 v))
 (And(Le n(iterate 1451 v))(And(Le after(iterate 1451 v))(And(Le d(iterate 1451 v))(Le z(iterate 1451 v)))))).
Lemma budget_ren P v n after d z f:rename_formula f(budget P v n after d z)=budget(rename_parameters f P)(rn f v)(rn f n)(rn f after)(rn f d)(rn f z).
Proof. unfold budget;cbn[rename_formula];rewrite !iterate_rename;reflexivity. Qed.
Definition observed G v n s z X:=forall J f B c,mv G J f->derives J(Le c(iterate 1650(rn f v)))->
 derives J(packet B(rn f n)(rn f s)c(rn f z))->derives J(rename_formula f X).
Lemma at_factors G P M a v d z X (src:derives G(data P a))(mm:derives G(conditions M))(paid:derives G(read M(a 4)(a 10)d z))
 (room:derives G(budget P v(a 4)(a 10)d z))(go:observed G v(a 4)(a 9)z X):derives G X.
Proof.
 assert(right:derives G(read P(Succ(a 4))(a 7)(a 11)(a 8)))by(field src).
 assert(left:derives G(read P(a 4)(a 5)(a 12)(a 6)))by(field src).
 pose(bound:=and_left _ _ _ (and_right _ _ _ room)).
 pose(hb:=transitive G _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G P _ _ _ _ 2 right)bound).
 pose(ha:=transitive G _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G P _ _ _ _ 2 left)bound).
 pose(prefix:=ArithmeticFusedInterchangePrice.prefix G v P(a 11)(a 12)(and_left _ _ _ room)bound hb ha).
 eapply(ArithmeticFusedInterchangedRead.counted_factors G P M a d z X src mm paid).
 intros J f j i move pre suf pkg.
 pose(outer:=ArithmeticFusedReadPrefix.slots Zero Zero Zero Zero Zero(rn f(a 4))(rn f(a 10))i(rn f z)).
 pose(B:=ArithmeticFusedCompressedRead.chart outer(rn f(site P a))(rn f(a 9))j).
 pose(c:=cost(rn f(a 4))(rn f(a 10))i(rn f z)j).
 apply(go J f B c move);[|exact pkg].
 pose proof(move _ room)as room1;rewrite budget_ren in room1.
 clearbody prefix;change(derives G(Le(ArithmeticSourceSubstitutionPrefixModels.limit P a)(iterate 1500 v)))in prefix.
 pose proof(move _ prefix)as lim;cbn[rename_formula]in lim;rewrite iterate_rename in lim.
 eapply ArithmeticFusedInterchangePrice.counted;[field room1|field room1|eapply transitive;[exact suf|field room1]|field room1|eapply transitive;[exact pre|exact lim]].
Qed.
Theorem at_square G P M W R v n k u a T x ar br ur total na nb ha hb after d z X
 (mp:derives G(conditions P))(mm:derives G(conditions M))(square:derives G(diag W R n k u a T x ar br ur total))
 (left:derives G(read P n ar ha na))(right:derives G(read P(Succ n)br hb nb))
 (physical:derives G(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;na;nb;after]))(paid:derives G(read M n after d z))
 (room:derives G(budget P v n after d z))(go:observed G v n total z X):derives G X.
Proof.
 eapply(ArithmeticFusedInterchangedRead.prepare G P M W R n k u a T x ar br ur total na nb ha hb after X mp mm square left right physical).
 intros C f W1 R1 move src.
 pose(P1:=rename_parameters f P). pose(M1:=rename_parameters f M).
 pose(s:=slots W1 R1 M1(rn f n)(rn f ar)(rn f na)(rn f br)(rn f nb)(rn f total)(rn f after)(rn f hb)(rn f ha)).
 eapply(at_factors C P1 M1 s(rn f v)(rn f d)(rn f z)_ src ltac:(lift move mm conditions_rename)ltac:(lift move paid ArithmeticTypedSourcePackets.read_rename)ltac:(lift move room budget_ren)).
 intros J g B c later bill obs;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 change(derives J(packet B(rn g(rn f n))(rn g(rn f total))c(rn g(rn f z))))in obs.
 repeat rewrite rename_term_comp in obs;rewrite rename_term_comp in bill.
 exact(go J _ B c(ArithmeticSourceStageSelection.compose _ _ _ _ _ move later)bill obs).
Qed.
Lemma fixed G K v n total z (mk:derives G(conditions K))(nn:derives G(Le n(iterate 1650 v)))(tt:derives G(Le total(iterate 1650 v)))
 (bs:derives G(Le(iterate 2202 v)(syntax_bound K)))(bn:derives G(Le(iterate 2202 v)(normal_bound K))):
 observed G v n total z(receipt K(iterate 2202 v)n total z).
Proof.
 intros J f B c move h p;rewrite ArithmeticFusedFixedStandardRead.receipt_ren,iterate_rename.
 change 2202 with (552+1650);rewrite iterate_add.
 eapply(ArithmeticFusedScalarRead.from_packet J(rename_parameters f K)(iterate 1650(rn f v))B(rn f n)(rn f total)c(rn f z));
 [lift move mk conditions_rename|exact p| | |exact h| |].
 - pose proof(move _ nn)as a;cbn[rename_formula]in a;rewrite iterate_rename in a;exact a.
 - pose proof(move _ tt)as a;cbn[rename_formula]in a;rewrite iterate_rename in a;exact a.
 - rewrite <-iterate_add;pose proof(move _ bs)as a;cbn[rename_formula]in a;rewrite iterate_rename in a;exact a.
 - rewrite <-iterate_add;pose proof(move _ bn)as a;cbn[rename_formula]in a;rewrite iterate_rename in a;exact a.
Qed.
End ArithmeticFusedPricedInterchange.
Print Assumptions ArithmeticFusedPricedInterchange.at_square.
Print Assumptions ArithmeticFusedPricedInterchange.fixed.
