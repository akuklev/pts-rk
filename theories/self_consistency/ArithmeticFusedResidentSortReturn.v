(** At a physical beta firing both receipts use the same raw operand.
    The dependent classifier returns to the literal sort of the source application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations
 ArithmeticFusedResidentArgumentRead ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedHiddenRawHistory ArithmeticFusedHiddenSweepWindow ArithmeticFusedHiddenFactorRead ArithmeticFusedRetainedPaidReturn
 ArithmeticFusedOriginalSortSquare ArithmeticFusedPathDeclarationNeutralSquare ArithmeticNeutralClassifierReadback ArithmeticFusedZeroHead
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedOperandStamp ArithmeticTypingRowDescent
 ArithmeticRankStampNodes ArithmeticTypedSourcePackets ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds
 ArithmeticCapturedInnerReadCases ArithmeticCapturedBinderRows ArithmeticDigitBounds ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses
 ArithmeticTypingOffsetParameters ArithmeticTypedProductGrades.
From PTSrk.SelfConsistency Require Import ArithmeticFusedResidentBetaCallee ArithmeticFusedResidentBetaFiring ArithmeticFusedResidentClassifierRead
 ArithmeticFusedBinderSelectedGrades ArithmeticRankedLookupInterfaces ArithmeticSuperdevelopmentSubstitutionBeta
 ArithmeticFusedSortGradeInduction ArithmeticTypedVariable ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFactTransport.
Module ArithmeticFusedResidentSortReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation site:=ArithmeticFusedOperandScene.scene.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation raw P k u t x:=(fact(syntax_table P)(Succ(syntax_bound P))Substitute[k;u;t;x]).
Local Abbreviation srt:=(unary TSort). Local Abbreviation app:=(binary TApp).
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation supplied:=ArithmeticFusedResidentArgumentRead.supplied.
Local Opaque iterate.

Lemma offset G e mid stop grade v q K F T R budget r n k C D u t A (Q:=at_model mid)(M:=dst F T R)
 (win0:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t A)):
 derives G(And(Le u v)(nf M n u)).
Proof.
 pose(dep:=and_left _ _ _ (and_right _ _ _ loc)).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g V m pt;cbn[rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose(w:=ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m win0).
 apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))].
 pose(sz:=ArithmeticFusedHiddenRawHistory.offset J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)
 (rn g budget)(rr g r)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V(rn g t)(rn g A)w
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)(m _ dep)pt
 ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift m old ArithmeticTypedEnvironmentSyntax.typing_rename)).
 eapply transitive;[exact sz|eapply transitive;[apply(height_monotone 79 384);lia|exact(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ w)]].
Qed.

Theorem classifier G e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha ar ur B (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (arg:derives G(supplied K v q(digit mid)n k u a ar))
 (cap:derives G(Le B v))(normalB:derives G(nf M(Succ n)B))
 (shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]))
 (cod:derives G(raw K(Succ k)ur V B)):
 derives G(receipt M n ar B(srt c)).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
   pose(bd:=ArithmeticFusedPathDeclarationProductRanks.qsize rs). pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
   pose(old:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src)))).
   pose(env:=offset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ window rs loc seed old).
   pose(nn:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)(and_right _ _ _ bd)).
   pose(n0:=ArithmeticCallBounds.forget_successor _ _ _ nn).
   pose(up0:=increasing 652 G v). pose(ub:=and_left _ _ _ env).
   pose(su:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ pay)(transitive _ _ _ _ n0 up0)(transitive _ _ _ _ ub up0)(and_right _ _ _ env)).
   pose(sb:=ArithmeticFusedRetainedPaidReturn.scope G M v(Succ n)B mm(and_left _ _ _ pay)(transitive _ _ _ _ nn up0)(transitive _ _ _ _ cap up0)normalB).
   pose(input:=and_right _ _ _ arg).
   pose(ab:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n ar)(transitive _ _ _ _ (and_right _ _ _ input)(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ window))).
   eapply(ArithmeticFusedOriginalSortSquare.at_original G Q M M v j n C k u f a c U V ca av cb bv tr hc ha ar B ur
   (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs))mm(and_left _ _ _ bd)(and_right _ _ _ bd)(and_left _ _ _ pay)
   (transitive _ _ _ _ (height_monotone 1264 3413 ltac:(lia)G v)(and_right _ _ _ pay))
   (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ loc)))su
   (ArithmeticFusedHiddenFactorRead.scope _ _ _ _ _ _ _ _ _ window input)sb n0 ub ab cap src).
   + exact(ArithmeticFusedPathDeclarationNeutralSquare.line _ _ _ _ mk shift).
   + exact(ArithmeticFusedPathDeclarationNeutralSquare.line _ _ _ _ mk cod).
   + exact(ArithmeticFusedPathDeclarationNeutralSquare.line _ _ _ _ mk(and_left _ _ _ arg)).
Qed.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation get Q C k X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;X]).
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition result M v n D ar ann body ca av cb bv c:=
 ArithmeticBoundedQuantifierBlocks.exists_block 1 v
 (And(cert(up_parameters 1 M)(up 1 n)(up 1 D)(up 1 ann)(up 1 body)(Var 0)(up 1 ca)(up 1 av)(up 1 cb)(up 1 bv))
 (receipt(up_parameters 1 M)(up 1 n)(up 1 ar)(Var 0)(srt(up 1 c)))).
Lemma receipt_ren M n ar B z g:rename_formula g(receipt M n ar B z)=receipt(rename_parameters g M)(rn g n)(rn g ar)(rn g B)(rn g z).
Proof. apply ArithmeticNeutralClassifierReadback.receipt_ren. Qed.
Lemma result_ren M v n D ar ann body ca av cb bv c g:rename_formula g(result M v n D ar ann body ca av cb bv c)=
 result(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g body)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g c).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold cert;cbn[rename_formula];rewrite
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren,
 receipt_ren,ArithmeticArgumentPruning.unary_rename,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G M v n D ar ann body ca av cb bv c B (cap:derives G(Le B v))
 (cal:derives G(cert M n D ann body B ca av cb bv))(read:derives G(receipt M n ar B(srt c))):
 derives G(result M v n D ar ann body ca av cb bv c).
Proof.
 unfold result;eapply(ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>B));[intros;exact cap|].
 cbn[subst_formula];rewrite ArithmeticFusedSortGradeInduction.cert_sub,ArithmeticFusedSortGradeInduction.receipt_sub,
 ArithmeticTypedVariable.unary_subst,!parameters_assign,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
Lemma use G M v n D ar ann body ca av cb bv c X (r:derives G(result M v n D ar ann body ca av cb bv c))
 (go:forall J g B,ArithmeticSourceModelWitnesses.extends G J g->derives J(cert(rename_parameters g M)(rn g n)(rn g D)(rn g ann)(rn g body)B(rn g ca)(rn g av)(rn g cb)(rn g bv))->
 derives J(receipt(rename_parameters g M)(rn g n)(rn g ar)B(srt(rn g c)))->derives J(rename_formula g X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|eapply and_left;apply here|eapply and_right;apply here].
Qed.
Local Ltac src_up m src:=let z:=fresh in pose proof(m _ src)as z;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren,ArithmeticArgumentPruning.unary_rename in z;exact z.
Local Ltac lookup_up m lk:=let z:=fresh in pose proof(m _ lk)as z;rewrite fact_rename in z;cbn[map]in z;rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z.
Local Ltac lam_up m hit:=let z:=fresh in pose proof(m _ hit)as z;cbn[rename_formula]in z;rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z.
Local Ltac budget_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.

Definition matched K M v n D k u U ar ann body ca av cb bv c:=And(Eq u(lam ann body))(And(raw K k u U ann)(result M v n D ar ann body ca av cb bv c)).
Lemma matched_ren K M v n D k u U ar ann body ca av cb bv c g:rename_formula g(matched K M v n D k u U ar ann body ca av cb bv c)=
 matched(rename_parameters g K)(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g k)(rn g u)(rn g U)(rn g ar)(rn g ann)(rn g body)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g c).
Proof. unfold matched;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,fact_rename,result_ren;reflexivity. Qed.
Lemma at_point G e mid stop grade v q K F T R budget r j n k C D u Z f a c U V ca av cb bv tr hc ha ar ann body (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u Z))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann body)))(arg:derives G(supplied K v q(digit mid)n k u a ar))(cap:derives G(Le v(syntax_bound K))):
 derives G(matched K M v n D k u U ar ann body ca av cb bv c).
Proof.
 pose(fn:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(pair:=ArithmeticFusedResidentClassifierRead.raw_value G e mid stop grade v q K F T R budget r n k C D u Z f(pi U V)window rs loc pt seed fn lk cap).
 pose(gr:=ArithmeticFusedBinderSelectedGrades.application_grades G Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha src).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
 eapply(ArithmeticSuperdevelopmentSubstitutionBeta.open_node G ArithmeticBinaryConstructors.PiNode(syntax_bound K)(syntax_table K)k u U V Z _
 (original_model _ _ mk)(and_left _ _ _ pair)).
 intros J g m L B ur parts;rewrite matched_ren.
 pose(Q1:=at_model(moved g mid)). pose(M1:=dst(Oren g F)(rn g T)(rn g R)).
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 pose(s1:=ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren):derives J(site Q1(Oren g F)(rn g v)(rr g r)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u))).
 pose proof(m _ fn)as fn1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in fn1.
 pose(zb:=left_equality _ _ _ _ (and_left _ _ _ parts)(m _ (and_right _ _ _ pair))).
 pose(bd:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.second_bound J TPi L B))zb).
 pose(identified:=ArithmeticFusedResidentBetaCallee.identify J Q1(rename_parameters g K)M1(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g Z)(rn g f)(rn g U)(rn g V)L B(rn g ann)(rn g body)(rn g ca)(rn g av)(rn g cb)(rn g bv)
 rs1 s1 ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)fn1 ltac:(lookup_up m lk)(and_left _ _ _ parts)ltac:(lam_up m hit)ltac:(lift m gr ArithmeticRankedLookupInterfaces.grades_ren)).
 pose(cal:=and_right _ _ _ identified).
 apply and_intro;[lam_up m hit|apply and_intro].
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parts)))];
   repeat first[split|exact tt|apply eq_reflexivity|exact(and_left _ _ _ identified)]. }
 eapply(pack _ _ _ _ _ _ _ _ _ _ _ _ _ B bd cal).
 exact(classifier J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)(rn g j)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g a)(rn g c)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g ar)ur B
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window)rs1 s1 ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)
 ltac:(src_up m src)ltac:(lift m arg ArithmeticFusedResidentArgumentRead.supplied_ren)bd
 (ArithmeticFusedZeroHead.second J M1 ArithmeticBinaryConstructors.PiNode(rn g n)(rn g ann)B(ArithmeticFusedPathDeclarationProductRanks.normal rs1)(and_left _ _ _ cal))
 (and_left _ _ _ (and_right _ _ _ parts))(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts)))).
Qed.

Lemma lookup G e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha ar ann body (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann body)))(arg:derives G(supplied K v q(digit mid)n k u a ar))(cap:derives G(Le v(syntax_bound K))):
 derives G(matched K M v n D k u U ar ann body ca av cb bv c).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g Z m pt;rewrite matched_ren.
 exact(at_point J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)(rn g j)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)Z(rn g f)(rn g a)(rn g c)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g ar)(rn g ann)(rn g body)
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)
 ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)pt ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(src_up m src)
 ltac:(lookup_up m lk)ltac:(lam_up m hit)ltac:(lift m arg ArithmeticFusedResidentArgumentRead.supplied_ren)(m _ cap)).
Qed.

Theorem at_firing G e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (fnraw:derives G(raw M k u f fr))(argraw:derives G(raw M k u a ar))(edge:derives G(beta M n fr ar h y w))(bs:derives G(Le(iterate 1077 v)(syntax_bound K))):
 derives G(And(receipt M n ar(w 3)y)(matched K M v n D k u U ar(w 2)(w 3)ca av cb bv c)).
Proof.
 apply and_intro;[eapply(ArithmeticNeutralClassifierReadback.close _ _ _ _ _ n ar(w 3)y(w 4)(w 1));field edge|].
 pose(old:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src)))).
 pose(arg:=ArithmeticFusedResidentArgumentRead.at_subject G e mid stop grade v q K F T R budget r n k C D u a U ar(syntax_bound M)(syntax_table M)window rs loc
 seed old(original_model _ _ (ArithmeticFusedPathDeclarationProductRanks.normal rs))argraw bs).
 pose(cap:=transitive _ _ _ _ (increasing 1077 G v)bs).
 eapply(ArithmeticFusedResidentBetaFiring.origin G Q K M F T R budget v r n k C D u j f a(srt c)U V ca av cb bv tr hc ha fr ar h y w _ rs loc fit normal src fnraw edge).
 intros J g m lk hit;rewrite matched_ren.
 exact(lookup J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)(rn g j)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g a)(rn g c)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g ar)(rn g(w 2))(rn g(w 3))
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)
 ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(src_up m src)
 lk hit ltac:(lift m arg ArithmeticFusedResidentArgumentRead.supplied_ren)(m _ cap)).
Qed.
End ArithmeticFusedResidentSortReturn.
Print Assumptions ArithmeticFusedResidentSortReturn.at_firing.
