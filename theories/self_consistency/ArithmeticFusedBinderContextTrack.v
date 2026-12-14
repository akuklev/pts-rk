(** A later declaration checker can recover the root grade from a retained
    syntax path, even beneath binders introduced after the original sweep. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedBinderContextPath ArithmeticFusedBinderContextOrigin ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicOffsetTemplate
 ArithmeticFusedSymbolicOffsetDeclaration ArithmeticFusedSymbolicVariableDepth ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses
 ArithmeticSelectedDeclarations ArithmeticSelectedDeclarationTransport ArithmeticTypingOffsetParameters ArithmeticTypedSourceLeafPackets
 ArithmeticTypingContext ArithmeticRankStampNodes ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticClauseRenaming
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticParallelPassObservation ArithmeticWorkerBodyLabelledLambda ArithmeticFormulaActions.
Module ArithmeticFusedBinderContextTrack.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation Osub:=ArithmeticTypingOffsetParameters.subst_parameters.
Local Abbreviation Oup:=ArithmeticTypingOffsetParameters.up_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation track:=ArithmeticSelectedDeclarations.tracks. Local Abbreviation frame:=ArithmeticSelectedDeclarationTransport.frame.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation route:=ArithmeticFusedBinderContextOrigin.route. Local Abbreviation slots:=ArithmeticFusedBinderContextPath.slots.
Local Abbreviation val:=(ArithmeticFusedSymbolicVectorClock.value 3). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition clause Q H i n k C t X:=Imp(ty Q(Succ n)C t X)(track H(Succ n)C k i).
Definition marked Q H i n k C:=alls 2(normal_bound Q)(clause(up_parameters 2 Q)(Oup 2 H)(up 2 i)(up 2 n)(up 2 k)(up 2 C)(Var 1)(Var 0)).
Lemma clause_sub Q H i n k C t X f:subst_formula f(clause Q H i n k C t X)=clause(subst_parameters f Q)(Osub f H)(st f i)(st f n)(st f k)(st f C)(st f t)(st f X).
Proof. unfold clause;cbn[subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticSelectedDeclarations.tracks_sub;reflexivity. Qed.
Lemma marked_sub Q H i n k C f:subst_formula f(marked Q H i n k C)=marked(subst_parameters f Q)(Osub f H)(st f i)(st f n)(st f k)(st f C).
Proof. unfold marked;rewrite ArithmeticUniversalBlocks.block_subst,clause_sub,up_parameters_subst,ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma clause_ren Q H i n k C t X f:rename_formula f(clause Q H i n k C t X)=clause(rename_parameters f Q)(Oren f H)(rn f i)(rn f n)(rn f k)(rn f C)(rn f t)(rn f X).
Proof. unfold clause;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticSelectedDeclarations.tracks_ren;reflexivity. Qed.
Lemma marked_ren Q H i n k C f:rename_formula f(marked Q H i n k C)=marked(rename_parameters f Q)(Oren f H)(rn f i)(rn f n)(rn f k)(rn f C).
Proof. unfold marked;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,clause_ren,up_parameters_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma marked_bounded Q H i n k C:bounded(marked Q H i n k C).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticSelectedDeclarations.tracks_bounded]. Qed.
Definition body Q H i:=marked(up_parameters 3 Q)(Oup 3 H)(up 3 i)(Var 0)(Var 1)(Var 2).
Lemma eval Q H i f n k C:val(body Q H i)(rr f Var)(slots n k C)=marked(rename_parameters f Q)(Oren f H)(rn f i)n k C.
Proof. unfold val,body;rewrite marked_sub,ArithmeticFusedSymbolicOffsetTemplate.original,ArithmeticFusedSymbolicOffsetTemplate.offset,ArithmeticFusedSymbolicOffsetTemplate.tail;reflexivity. Qed.
Lemma eval0 Q H i n k C:val(body Q H i)Var(slots n k C)=marked Q H i n k C.
Proof. pose proof(eval Q H i(fun j=>j)n k C)as h.
 assert(eqQ:rename_parameters(fun i=>i)Q=Q)by(unfold rename_parameters;rewrite <-(map_parameters_identity Q) at 2;apply map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 assert(eqH:Oren(fun i=>i)H=H)by(unfold Oren;rewrite <-(ArithmeticTypingOffsetParameters.map_parameters_identity H) at 2;apply ArithmeticTypingOffsetParameters.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite eqQ,eqH,ArithmeticClauseRenaming.term_identity in h;exact h. Qed.
Definition use G Q H i n k C t X (h:derives G(marked Q H i n k C))(typed:derives G(ty Q(Succ n)C t X)):derives G(track H(Succ n)C k i).
Proof.
 pose(f:=fun j=>nth j[X;t]Zero).
 assert(b:forall j,j<2->derives G(Le(f j)(normal_bound Q)))by(intros [|[|j]] z;try lia;first[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 typed)|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)]).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G _ _ f b h)as a;rewrite clause_sub,parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up in a.
 exact(imp_elim _ _ _ a typed).
Qed.
Definition pack G Q H i n k C (go:forall J f t X,mv G J f->derives J(ty(rename_parameters f Q)(Succ(rn f n))(rn f C)t X)->derives J(track(Oren f H)(Succ(rn f n))(rn f C)(rn f k)(rn f i))):
 derives G(marked Q H i n k C).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply(go _ (fun j=>2+j)(Var 1)(Var 0));[intros Z h;apply under,ArithmeticBoundedQuantifierBlocks.push;exact h|apply here].
Qed.

Lemma step G Q M H i n k C a t X (mq:derives G(conditions Q))(iq:derives G(incl Q M))(fr:derives G(frame H M))
 (old:derives G(marked Q H i n k C)) (typed:derives G(ty Q(Succ(Succ n))(xt C a)t X)):
 derives G(track H(Succ(Succ n))(xt C a)(Succ k)i).
Proof.
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)typed).
 eapply(ArithmeticFusedSymbolicOffsetDeclaration.open0 G Q(Succ n)C a _ mq wf).
 intros J f c cv m prev dom num;rewrite ArithmeticSelectedDeclarations.tracks_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ typed)as child;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in child.
 pose proof(m _ iq)as inc0;rewrite ArithmeticTypedSourceTransfer.includes_rename in inc0.
 eapply(ArithmeticSelectedDeclarationTransport.extend J(Oren f H)(rename_parameters f M)(Succ(rn f n))(rn f C)(rn f k)(rn f i)(rn f a)c cv(rn f t)(rn f X)).
 - lift m fr ArithmeticSelectedDeclarationTransport.frame_ren.
 - eapply use;[|exact(and_left _ _ _ dom)].
   pose proof(m _ old)as before;rewrite marked_ren in before;exact before.
 - exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ inc0(and_right _ _ _ dom)).
 - apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc0(and_left _ _ _ dom))|exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc0 num)].
 - exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc0 child).
Qed.

Theorem at_occurrence G Q M H i n0 E n k C t X (mq:derives G(conditions Q))(inc0:derives G(incl Q M))(fr:derives G(frame H M))
 (root:derives G(track H(Succ n0)E Zero i))(way:derives G(route Q n0 E n k C))(cut:derives G(Le k n))(typed:derives G(ty Q(Succ n)C t X)):
 derives G(track H(Succ n)C k i).
Proof.
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)typed).
 pose(path:=imp_elim _ _ _ (imp_elim _ _ _ way cut)wf).
 eapply use;[|exact typed]. rewrite <-(eval0 Q H i n k C).
 eapply(ArithmeticFusedBinderContextPath.travel G(normal_bound Q)n0 E n k C(body Q H i)Var);[apply marked_bounded|exact path| |].
 - rewrite eval0;apply pack;intros J f y T m _;lift m root ArithmeticSelectedDeclarations.tracks_ren.
 - intros J f n1 k1 C1 a m _ _ _ before;rewrite eval in before|-*.
   apply pack;intros L g y T more occ;rewrite ArithmeticBinaryConstructors.binary_rename in occ|-*. cbn[rename_term]in occ|-*.
   eapply(step L (rename_parameters g(rename_parameters f Q))(rename_parameters g(rename_parameters f M))(Oren g(Oren f H))(rn g(rn f i))(rn g n1)(rn g k1)(rn g C1)(rn g a)y T).
   + pose proof(m _ mq)as mm;rewrite conditions_rename in mm;lift more mm conditions_rename.
   + pose proof(m _ inc0)as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii;lift more ii ArithmeticTypedSourceTransfer.includes_rename.
   + pose proof(m _ fr)as ff;rewrite ArithmeticSelectedDeclarationTransport.frame_ren in ff;lift more ff ArithmeticSelectedDeclarationTransport.frame_ren.
   + lift more before marked_ren.
   + exact occ.
Qed.
End ArithmeticFusedBinderContextTrack.
Print Assumptions ArithmeticFusedBinderContextTrack.at_occurrence.
