(** At a direct firing of a substituted normal application, identify the
    selected declaration and quote the replacement in the original window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedPathDeclarationSelectedSort ArithmeticFusedResidentBetaFiring ArithmeticFusedResidentClassifierRead
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandScene
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedHiddenSweepWindow
 ArithmeticFusedHiddenRawHistory ArithmeticFusedLambdaOperandRows ArithmeticTypedProductGrades ArithmeticCapturedInnerReadCases
 ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticTypingRowDescent ArithmeticSourceLocations ArithmeticCallBounds
 ArithmeticTypedSourcePackets ArithmeticQuoteOutputSyntax ArithmeticNormalizedProgram ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticSourceModelWitnesses ArithmeticCapturedBinderRows.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticBoundedClauseSyntax
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticSourceSubstitutionReadbackPrice.
Module ArithmeticFusedStampedDirectReads.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation raw Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Abbreviation get Q C k B:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;B]).
Local Abbreviation quote K n t:=(ArithmeticQuoteOutputSyntax.certificate true(normal_bound K)(normal_table K)n t).
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Ltac cost m h:=let p:=fresh in pose proof(m _ h)as p;cbn[rename_formula]in p;rewrite iterate_rename in p;exact p.
Local Opaque iterate.

Lemma transfer G K M n fr ar h y w (incl:derives G(ArithmeticTypedSourceTransfer.includes K M))
 (edge:derives G(beta K n fr ar h y w)):derives G(beta M n fr ar h y w).
Proof.
 unfold beta,ArithmeticCapturedInnerReadCases.result.
 do 4 (apply and_intro;[field edge|]).
 apply and_intro.
 - exact(ArithmeticTypedSourceTransfer.numeric G K M Substitute [Zero;ar;w 3;w 4] incl(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))))).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G K M ArithmeticNormalizedProgram.ReadN [n;w 4;w 1;y] incl(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))))).
Qed.

Lemma declaration G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr ar h y w (M:=dst F T R)
 (rs:res G Q K M F T R budget v r)(loc:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (sub:derives G(raw K k u f fr))(edge:derives G(beta K n fr ar h y w)):
 derives G(And(bounds av bv(r 8))(And(get Q C k(pi U V))(Eq u fr))).
Proof.
 pose(incl:=ArithmeticFusedPathDeclarationSelectedSort.include_compact G K M v
 (ArithmeticFusedPathDeclarationProductRanks.compact rs)(ArithmeticFusedPathDeclarationProductRanks.normal rs)
 (ArithmeticFusedPathDeclarationProductRanks.ksize rs)(ArithmeticFusedPathDeclarationProductRanks.paid rs)).
 pose(sub0:=ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ incl sub).
 pose(edge0:=transfer _ _ _ _ _ _ _ _ _ incl edge).
 apply and_intro.
 - exact(and_left _ _ _ (ArithmeticFusedResidentBetaFiring.fired G Q K M F T R budget v r n k C D u j f a X U V ca av cb bv s hs b fr ar h y w rs loc fit normal src sub0 edge0)).
 - eapply(ArithmeticFusedResidentBetaFiring.origin G Q K M F T R budget v r n k C D u j f a X U V ca av cb bv s hs b fr ar h y w _ rs loc fit normal src sub0 edge0).
   intros J g m lookup hit;cbn[rename_formula];rewrite fact_rename;cbn[List.map];rewrite ?ArithmeticBinaryConstructors.binary_rename.
   apply and_intro;[exact lookup|].
   pose proof(m _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edge))))as shape.
   cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
   exact(transitivity _ _ _ _ hit(symmetry _ _ _ shape)).
Qed.

Lemma quote_at G e mid stop grade v q K F T R budget r n k C D u V t B (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(scene Q F v r n k C D u))
 (pt:derives G(point Q F r n k C D u V))(seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K))):
 derives G(quote K n u).
Proof.
 pose(ub:=ArithmeticFusedHiddenRawHistory.offset G e mid stop grade v q K F T R budget r n k C D u V t B window rs
 (and_left _ _ _ (and_right _ _ _ loc))pt seed old).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)
 (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)))).
 eapply(ArithmeticFusedLambdaOperandRows.quote G M K v n u (ArithmeticFusedPathDeclarationProductRanks.normal rs)
 (ArithmeticFusedPathDeclarationProductRanks.compact rs)bs bn nn).
 - eapply transitive;[exact ub|eapply transitive;[apply(height_monotone 79 384);lia|exact(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ window)]].
 - field pt.
Qed.

Theorem selected_quote G e mid stop grade v q K F T R budget r n k C D u t B (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(scene Q F v r n k C D u))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K))):
 derives G(quote K n u).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g V m pt;rewrite ArithmeticQuoteOutputSyntax.certificate_rename.
 eapply(quote_at J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)
 (rn g budget)(rr g r)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V(rn g t)(rn g B)
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs));
 [lift m loc ArithmeticFusedOperandScene.scene_ren|exact pt|lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename|
 lift m old ArithmeticTypedEnvironmentSyntax.typing_rename|cost m bs|cost m bn].
Qed.

(** The two witnesses are the (already normal) image of the selected
    product and its identity-read script. Both occur in the ReadN row. *)
Definition fixed K n k u B:=ArithmeticBoundedQuantifierBlocks.exists_block 2(normal_bound K)
 (ArithmeticCapturedBinderRows.row(up_parameters 2 K)(ArithmeticClauseFormula.up 2 n)(ArithmeticClauseFormula.up 2 k)
 (ArithmeticClauseFormula.up 2 u)(ArithmeticClauseFormula.up 2 B)(Var 1)(Var 0)(Var 1)).
Lemma fixed_ren K n k u B g:rename_formula g(fixed K n k u B)=fixed(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g B).
Proof. unfold fixed;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticCapturedBinderRows.row_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Local Lemma substitute_row K n k u B p d V g:
 subst_formula g(ArithmeticCapturedBinderRows.row K n k u B p d V)=ArithmeticCapturedBinderRows.row(subst_parameters g K)
 (subst_term g n)(subst_term g k)(subst_term g u)(subst_term g B)(subst_term g p)(subst_term g d)(subst_term g V).
Proof. unfold ArithmeticCapturedBinderRows.row;cbn[subst_formula];rewrite fact_subst,ArithmeticTypedSourcePackets.read_subst;reflexivity. Qed.
Lemma pack G K n k u B p d (op:derives G(ArithmeticCapturedBinderRows.row K n k u B p d p)):derives G(fixed K n k u B).
Proof.
 pose(rd:=and_right _ _ _ op).
 unfold fixed;eapply(ArithmeticWitnessAssignments.witnesses G 2 _ _ (fun i=>match i with 0=>d|_=>p end)).
 - intros [|i] hi;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 rd)|exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 rd)].
 - rewrite substitute_row,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact op.
Qed.
Lemma use G K n k u B Z (has:derives G(fixed K n k u B))
 (go:forall J g p d,ArithmeticSourceModelWitnesses.extends G J g->
 derives J(ArithmeticCapturedBinderRows.row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g B)p d p)->derives J(rename_formula g Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact has];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.

Theorem selected_product G e mid stop grade v q K F T R budget r n k C D u t B (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(scene Q F v r n k C D u))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))(lookup:derives G(get Q C k B))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K))):derives G(fixed K n k u B).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g V m pt;rewrite fixed_ren.
 eapply(ArithmeticFusedResidentClassifierRead.at_point J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)
 (rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V(rn g t)(rn g B)_
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)
 ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)pt ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)
 ltac:(lift m old ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift m lookup fact_rename)ltac:(cost m bs)ltac:(cost m bn)).
 intros H h d more rd;rewrite fixed_ren;eapply pack;exact rd.
Qed.
End ArithmeticFusedStampedDirectReads.
Print Assumptions ArithmeticFusedStampedDirectReads.declaration.
Print Assumptions ArithmeticFusedStampedDirectReads.selected_quote.
Print Assumptions ArithmeticFusedStampedDirectReads.selected_product.
