(** Use the source sweep window to obtain the operand read.  Both original
    rules pay the same return in their own destination. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceTypedEndpoint ArithmeticFusedSelectedFiringEndpoint ArithmeticFusedReturnGradeInduction ArithmeticFusedResidentArgumentRead ArithmeticFusedMarkedFundedGrades ArithmeticBinderSkeletonCertified
 ArithmeticFusedHiddenSweepWindow ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationAllocation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedHigherRankTwoSourceRoom
 ArithmeticGuardedCapturedOne ArithmeticGuardedCapturedTwo ArithmeticTermTowerBounds ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceApplicationObservations
 ArithmeticCapturedBinderRows ArithmeticCapturedInnerReadCases ArithmeticFusedResidentDirectBeta ArithmeticTypingRowDescent ArithmeticTypingOffsetParameters
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticSourceSubstitutionReadbackPrice ArithmeticBinaryConstructors.
Module ArithmeticFusedSelectedFiringSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation app:=(binary TApp). Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation raw K k u f fr:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;f;fr]).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation reserve:=ArithmeticGuardedCapturedOne.reserve.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation two:=(Succ(Succ Zero)).
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation observed:=ArithmeticFusedMarkedFundedGrades.observed.
Local Ltac cost m h:=let p:=fresh in pose proof(m _ h)as p;cbn[rename_formula]in p;rewrite iterate_rename in p;exact p.
Local Opaque iterate.

Definition normalizes K n x:=ArithmeticBoundedQuantifierBlocks.exists_block 2(normal_bound K)(read(up_parameters 2 K)(up 2 n)(up 2 x)(Var 1)(Var 0)).
Lemma normalizes_ren K n x f:rename_formula f(normalizes K n x)=normalizes(rename_parameters f K)(rn f n)(rn f x).
Proof. unfold normalizes;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticTypedSourcePackets.read_rename,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G K n x h y (r:derives G(read K n x h y)):derives G(normalizes K n x).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses G 2 _ _ (fun i=>match i with 0=>y|_=>h end)).
 - intros [|i] hi;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 r)|exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 r)].
 - rewrite ArithmeticTypedSourcePackets.read_subst,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact r.
Qed.
Lemma use G K n x Z (r:derives G(normalizes K n x))
 (go:forall J g h y,mv G J g->derives J(read(rename_parameters g K)(rn g n)(rn g x)h y)->derives J(rename_formula g Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.

Definition evidence G Q grade n a ar:Type:=
 (derives G(pure(normal_bound Q)a)+
 {P:nat->term & {N:parameters & {y:term & {i:term & (derives G(Le i(Succ grade))*derives G(observed P N n ar y i))%type}}}})%type.

Lemma operand G e mid stop grade v q K F T R r n k C D u a U ar (Q:=at_model mid)(M:=dst F T R)
 (sw:win G e mid stop grade v q)(rs:res G Q K M F T R(wide v)v r)(loc:derives G(scene Q F v r n k C D u))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C a U))(norm:derives G(nf M(Succ n)a))
 (sub:derives G(raw K k u a ar))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (where0:evidence G Q grade n a ar):derives G(normalizes K n ar).
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
 destruct where0 as [tree|[P [N [y [i [len seen]]]]]].
 - eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
   intros J g V m pt;rewrite normalizes_ren.
   pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)as next;rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in next.
   eapply(ArithmeticFusedResidentArgumentRead.pure J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)
    (rn g T)(rn g R)(wide(rn g v))(rr g r)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V(rn g a)(rn g U)(rn g ar)(rn g(syntax_bound K))(rn g(syntax_table K))_
    (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m sw)next ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)pt
    ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift m old ArithmeticTypedEnvironmentSyntax.typing_rename)
    ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m tree ArithmeticBinderSkeletonCertified.pure_rename)
    (original_model _ _ ltac:(lift m mk conditions_rename))ltac:(lift m sub fact_rename)ltac:(cost m bs)ltac:(cost m bn)).
   intros H f h more rd;rewrite normalizes_ren;eapply pack;exact(and_right _ _ _ rd).
 - pose(data0:=ArithmeticFusedResidentArgumentRead.at_subject G e mid stop grade v q K F T R(wide v)r n k C D u a U ar(syntax_bound K)(syntax_table K)
   sw rs loc seed old(original_model _ _ mk)sub bs).
   eapply(ArithmeticFusedResidentArgumentRead.observe G e mid stop grade v q K P N n k u a ar y i _ sw mk data0 seen len bs bn).
   intros J g h m rd;rewrite normalizes_ren;eapply pack;exact(and_right _ _ _ rd).
Qed.

Definition at_window_by G e mid stop grade v q K F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y w
 (Q:=at_model mid)(N:=at_model stop)(M:=dst F T R)(sw:win G e mid stop grade v q)(rs:res G Q K M F T R(wide v)v r)
 (prev:derives G(stamp Q K M F v r j))(loc:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(norm:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (sf:derives G(raw K k u f fr))(sa:derives G(raw K k u a ar))(cls:derives G(row K n k u X z d A))(edge:derives G(beta K n fr ar h y w))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (mn:derives G(conditions N))(pr:derives G(reserve N v))(credit:ArithmeticFusedSelectedFiringEndpoint.descent G M N(r 8))(read0:evidence G Q grade n a ar):derives G(typed N n D y A cb).
Proof.
 pose(arg:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src))).
 pose(has:=operand G e mid stop grade v q K F T R r n k C D u a U ar sw rs loc seed(and_left _ _ _ arg)(and_right _ _ _ arg)sa bs bn read0).
 eapply(use _ _ _ _ _ has);intros J g ah an m rd;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)as next;rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in next.
 pose proof(m _ norm)as nt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nt.
 eapply(ArithmeticFusedSelectedFiringEndpoint.at_firing_by J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(rename_parameters g N)
 (Oren g F)(rn g T)(rn g R)(rr g r)(rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g a)(rn g X)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g s)(rn g hs)(rn g b)
 (rn g fr)(rn g ar)ah an(rn g z)(rn g d)(rn g A)(rn g h)(rn g y)(rr g w)(ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m sw)next);
 [lift m prev ArithmeticFusedOperandStamp.row_ren|lift m loc ArithmeticFusedOperandScene.scene_ren|exact(m _ fit)|lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename|
 exact nt|lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren|lift m sf fact_rename|apply and_intro;[lift m sa fact_rename|exact rd]|
 lift m cls ArithmeticCapturedBinderRows.row_ren|lift m edge ArithmeticFusedResidentDirectBeta.beta_ren|cost m bs|cost m bn|
 lift m mn conditions_rename|lift m pr ArithmeticGuardedCapturedOne.reserve_ren|destruct credit as [rank|smaller];[left;exact(m _ rank)|right;lift m smaller ArithmeticFusedReturnGradeInduction.prior_ren]].
Qed.

Definition at_window G e mid stop grade v q K F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y w
 (Q:=at_model mid)(N:=at_model stop)(M:=dst F T R)(sw:win G e mid stop grade v q)(rs:res G Q K M F T R(wide v)v r)
 (prev:derives G(stamp Q K M F v r j))(loc:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(norm:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (sf:derives G(raw K k u f fr))(sa:derives G(raw K k u a ar))(cls:derives G(row K n k u X z d A))(edge:derives G(beta K n fr ar h y w))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (mn:derives G(conditions N))(pr:derives G(reserve N v))(rank:derives G(Le(r 8)two))(read0:evidence G Q grade n a ar):derives G(typed N n D y A cb).
Proof.
 exact(at_window_by G e mid stop grade v q K F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y w
 sw rs prev loc fit seed norm src sf sa cls edge bs bn mn pr(inl rank)read0).
Qed.
Definition case_for (grant:list formula->parameters->parameters->term->Type) G mid stop grade v:Type:=forall K F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y w,
 let Q:=at_model mid in let M:=dst F T R in
 res G Q K M F T R(wide v)v r->derives G(stamp Q K M F v r j)->derives G(scene Q F v r n k C D u)->derives G(Le j(low Q))->
 derives G(ty Q(r 0)(r 1)(r 2)(r 3))->derives G(nf M(Succ n)(app f a))->derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b)->
 derives G(raw K k u f fr)->derives G(raw K k u a ar)->derives G(row K n k u X z d A)->derives G(beta K n fr ar h y w)->
 derives G(Le(iterate 1077 v)(syntax_bound K))->derives G(Le(iterate 1077 v)(normal_bound K))->grant G M(at_model stop)(r 8)->
 evidence G Q grade n a ar->derives G(typed(at_model stop)n D y A cb).
Definition direct_case:=case_for(fun G _ _ i=>derives G(Le i two)).
Definition recursive_case:=case_for(fun G M N i=>derives G(ArithmeticFusedReturnGradeInduction.prior M N i)).
Lemma original G e mid stop grade v q (sw:win G e mid stop grade v q)(mn:derives G(conditions(at_model stop)))(pr:derives G(reserve(at_model stop)v)):
 direct_case G mid stop grade v.
Proof.
 intros K F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y w Q M rs prev loc fit seed norm src sf sa cls edge bs bn rank data0.
 exact(at_window G e mid stop grade v q K F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y w
 sw rs prev loc fit seed norm src sf sa cls edge bs bn mn pr rank data0).
Qed.
Lemma recursive G e mid stop grade v q (sw:win G e mid stop grade v q)(mn:derives G(conditions(at_model stop)))(pr:derives G(reserve(at_model stop)v)):
 recursive_case G mid stop grade v.
Proof.
 intros K F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y w Q M rs prev loc fit seed norm src sf sa cls edge bs bn rank data0.
 exact(at_window_by G e mid stop grade v q K F T R r j n k C D u f a X U V ca av cb bv s hs b fr ar z d A h y w
 sw rs prev loc fit seed norm src sf sa cls edge bs bn mn pr(inr rank)data0).
Qed.
Theorem beta_source G e a z c r d i k mid p wa wc wt wx v q j h u out
 (o:ArithmeticSourceBetaLeafCases.observations G e a z c r d i k mid p wa wc wt wx v q j h u out):direct_case G mid z(p 12)v.
Proof.
 eapply original;[exact(ArithmeticFusedHiddenSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)|
 exact(and_left _ _ _ (ArithmeticFusedHigherRankTwoSourceRoom.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o))|
 exact(ArithmeticGuardedCapturedTwo.beta_reserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)].
Qed.
Theorem application_source G b e mid stop r d h C p w s mode v q j k u z
 (o:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):direct_case G mid stop(w 15)v.
Proof.
 eapply original;[exact(ArithmeticFusedHiddenSweepWindow.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)|
 exact(and_left _ _ _ (ArithmeticFusedHigherRankTwoSourceRoom.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o))|
 exact(ArithmeticGuardedCapturedTwo.application_reserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)].
Qed.
Theorem beta_recursive G e a z c r d i k mid p wa wc wt wx v q j h u out
 (o:ArithmeticSourceBetaLeafCases.observations G e a z c r d i k mid p wa wc wt wx v q j h u out):recursive_case G mid z(p 12)v.
Proof.
 eapply recursive;[exact(ArithmeticFusedHiddenSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)|
 exact(and_left _ _ _ (ArithmeticFusedHigherRankTwoSourceRoom.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o))|
 exact(ArithmeticGuardedCapturedTwo.beta_reserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)].
Qed.
Theorem application_recursive G b e mid stop r d h C p w s mode v q j k u z
 (o:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):recursive_case G mid stop(w 15)v.
Proof.
 eapply recursive;[exact(ArithmeticFusedHiddenSweepWindow.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)|
 exact(and_left _ _ _ (ArithmeticFusedHigherRankTwoSourceRoom.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o))|
 exact(ArithmeticGuardedCapturedTwo.application_reserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o)].
Qed.
End ArithmeticFusedSelectedFiringSource.
Print Assumptions ArithmeticFusedSelectedFiringSource.beta_source.
Print Assumptions ArithmeticFusedSelectedFiringSource.application_source.
Print Assumptions ArithmeticFusedSelectedFiringSource.beta_recursive.
Print Assumptions ArithmeticFusedSelectedFiringSource.application_recursive.
