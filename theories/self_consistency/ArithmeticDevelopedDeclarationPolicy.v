(** Store the exact classifier shift for the selected original variable at zero additional depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkRules ArithmeticTypedOffsetPrefix ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax ArithmeticSelectedLambdaComparison ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFusedPathDeclarationSelectedCall ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedSelectedPathLambda
 ArithmeticFactTransport ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticRankStampWitness ArithmeticSourceModelWitnesses
 ArithmeticHereditaryNormalSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDiscreteOrder ArithmeticFusedOccurrenceCopySweepCode.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw ArithmeticFusedPathDeclarationLookupOffset ArithmeticDevelopedDeclarationLink ArithmeticDevelopedCertifiedShift ArithmeticDevelopedDomainGap ArithmeticTypedSourceTransfer ArithmeticTypingOffsetSetup ArithmeticSelectedDeclarationTransport ArithmeticNormalizedProgram ArithmeticSourceStageSelection.
Module ArithmeticDevelopedDeclarationPolicy.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation width:=ArithmeticFusedSelectedTypedMark.width. Local Abbreviation receipt:=ArithmeticFusedPathDeclarationProductReceipt.receipt.
Local Abbreviation srt:=(unary TSort). Local Abbreviation input:=ArithmeticFusedPathDeclarationVariableLaw.input.
Local Abbreviation shift:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation declared:=ArithmeticDevelopedDeclarationLink.declared.
Definition point X (w s:fs) V:=Imp(input X w s)(Imp(Eq(s 2)Zero)(shift(w 4)V(pi(s 4)(s 5)))).
Definition law X (w:fs) V:=ArithmeticBoundedQuantifierBlocks.alls 10(width X)(point(lift 10 X)(rr(fun i=>10+i)w)Var(ArithmeticClauseFormula.up 10 V)).
Lemma point_ren X w s V f:rename_formula f(point X w s V)=point(ren f X)(rr f w)(rr f s)(rn f V).
Proof. unfold point,input;cbn[rename_formula];rewrite ArithmeticTypedOffsetPrefix.state_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,
 ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticWorkerBodyLabelledLambda.number_rename,ArithmeticRankedLookupInterfaces.grades_ren,
 ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma point_sub X w s V f:subst_formula f(point X w s V)=point(sub f X)(ss f w)(ss f s)(st f V).
Proof. unfold point,input,grades,ArithmeticWorkerBodyLabelledLambda.sorted,num;cbn[subst_formula];rewrite ArithmeticTypedOffsetPrefix.state_subst,!ArithmeticTypedEnvironmentSyntax.typing_subst,
 !ArithmeticCheckerFacts.fact_subst,ArithmeticDevelopedCertifiedShift.witness_sub;reflexivity. Qed.
Lemma point_ext X (w v s t:fs) V(W:forall j,j<>14->w j=v j)(S:forall j,j<10->s j=t j):point X w s V=point X v t V.
Proof. unfold point,input;repeat rewrite W by discriminate;repeat rewrite S by lia;reflexivity. Qed.
Lemma law_ext X w v V(W:forall j,j<>14->w j=v j):law X w V=law X v V.
Proof. unfold law;f_equal;apply point_ext;[intros j hj;unfold rr;rewrite W by exact hj;reflexivity|reflexivity]. Qed.
Lemma law_ren X w V f:rename_formula f(law X w V)=law(ren f X)(rr f w)(rn f V).
Proof. unfold law;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,ren_lift,ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply point_ext;
 [intros j _;apply ArithmeticBoundedClauseSyntax.up_rename|intros j h;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h]. Qed.
Lemma law_sub X w V f:subst_formula f(law X w V)=law(sub f X)(ss f w)(st f V).
Proof. unfold law;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,sub_lift,ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;
 [intros j _;apply ArithmeticGroundHornSyntax.lifted_up|intros j h;apply ArithmeticGroundHornSyntax.lifts_before;exact h]. Qed.
Lemma law_bounded X w V:bounded(law X w V).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,input,grades,ArithmeticWorkerBodyLabelledLambda.sorted;repeat first[
 apply ArithmeticDevelopedCertifiedShift.bounded_witness|apply ArithmeticBoundedQuantifierBlocks.exists_bounded|apply ArithmeticFusedOccurrenceCopyInterface.reading_bounded|apply ArithmeticTypedOffsetPrefix.state_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Local Ltac parts H := ea_project H.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law0 := ea_transport m h law0.
Definition at_input G X w s V (M:derives G(ready X))(start:derives G(Eq(w 0)(Succ(w 3))))
 (link:derives G(declared(obs X)(w 3)(w 4)(w 1)V))(local:derives G(input X w s))(z:derives G(Eq(s 2)Zero)):
 derives G(shift(w 4)V(pi(s 4)(s 5))).
Proof.
 pose(pre0:=and_left _ _ _ (and_right _ _ _ local)). pose(inc:=addition_left _ _ _ (s 2) start).
 assert(prefix:derives G(pre(prefixes X)(Succ(w 3))(w 1)(s 2)(s 1))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pre0)];eqs|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ pre0))|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))]]].
  eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))];eqs. }
 pose(fn:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ local))).
 pose(frame:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
 pose(incl:=and_left _ _ _ (and_right _ _ _ frame)).
 pose(depth:=transitivity _ _ _ _ (and_left _ _ _ local)inc).
 assert(subj:derives G(ty(obs X)(Add(Succ(w 3))(s 2))(s 1)(var(s 3))(pi(s 4)(s 5))))by(eapply ArithmeticFactTransport.transport;[|exact fn];eqs).
 pose(sc:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 fn);pose(nmax:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 fn).
 pose(bnd:=transitive _ _ _ _ (right_equality _ _ _ _ (symmetry _ _ _ (and_left _ _ _ local))(ArithmeticDigitBounds.extend_left G(w 0)(s 2)))(transitive _ _ _ _ nmax(and_right _ _ _ (and_right _ _ _ frame)))).
 eapply(ArithmeticDevelopedDeclarationLink.open_link G(obs X)(w 3)(w 4)(w 1)V _ link);intros J f Y g more data.
 rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(P:=prefixes(ren f X));pose(Q:=obs(ren f X)).
 pose proof(more _ frame)as frm;rewrite ArithmeticSelectedDeclarationTransport.frame_ren in frm.
 pose(ip:=and_left _ _ _ (and_right _ _ _ frm)).
 pose(lk:=ArithmeticTypedSourceTransfer.numeric J Q _ Lookup _ ip(and_left _ _ _ data)).
 pose(typed:=ArithmeticTypedSourceTransfer.auxiliary J Q _ ArithmeticNormalizedProgram.Typing _ ip(and_left _ _ _ (and_right _ _ _ data))).
 pose proof(more _ subj)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in ty0.
 pose proof(more _ (and_left _ _ _ M))as mm;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in mm.
 pose(op:=ArithmeticFusedPathDeclarationLookupOffset.lookup_at J P Q(Succ(rn f(w 3)))(rn f(w 1))(rn f(s 2))(rn f(s 1))(rn f(w 4))(rn f(s 3))Y(srt g)(pi(rn f(s 4))(rn f(s 5)))
 (and_left _ _ _ frm)(ArithmeticTypedSourceTransfer.joint _ _ mm)(more _ bnd)(ArithmeticSelectedDeclarationTransport.enough _ _ _ _ frm(more _ sc))
 ltac:(take more prefix ArithmeticTypedOffsetPrefix.state_rename)lk typed ty0 ltac:(take more (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ local)))) ArithmeticWorkerBodyLabelledLambda.number_rename)).
 pose(id0:=ArithmeticDevelopedDomainGap.identity J P(rn f(s 2))Y _ (and_left _ _ _ frm)(more _ z)op).
 eapply(ArithmeticDevelopedCertifiedShift.open_witness J(rn f(w 4))(rn f V)Y _ (and_right _ _ _ (and_right _ _ _ data))).
 intros K h R later receipt;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(later _ id0)as same;cbn[rename_formula]in same;rewrite ArithmeticBinaryConstructors.binary_rename in same;pose(back:=symmetry _ _ _ same).
 eapply ArithmeticDevelopedCertifiedShift.record;[exact(and_left _ _ _ receipt)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ receipt)];eqs].
Qed.
Theorem purchase G X (w:fs) V(m:derives G(ready X))(start:derives G(Eq(w 0)(Succ(w 3))))(link:derives G(declared(obs X)(w 3)(w 4)(w 1)V)):derives G(law X w V).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;apply imp_intro.
 match goal with |-derives (?H::?K) _=>pose(a:=ArithmeticSourceModelWitnesses.under_block 10 G(width X)H);pose(J:=H::K)end.
 apply imp_intro. eapply at_input;[apply under;take a m ArithmeticSelectedStampLeaves.ready_ren|apply under;exact(a _ start)|
 apply under;take a link ArithmeticDevelopedDeclarationLink.declared_ren|apply under,here|apply here].
Qed.
Theorem apply_at G X w s V (paid:derives G(law X w V))(local:derives G(input X w s))(head:derives G(Eq(s 2)Zero)):
 derives G(shift(w 4)V(pi(s 4)(s 5))).
Proof.
 pose(T:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ local))).
 pose(N:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ local)))).
 pose(g:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ local)))). pose(ga:=and_left _ _ _ g). pose(gb:=and_right _ _ _ g).
 pose(used:=ArithmeticFusedSelectedTypedMarkRules.typed G X _ _ _ _ 0 T).
 assert(bnd:forall j,j<10->derives G(Le(s j)(width X))).
 { intros j hj;do 10(destruct j as [|j];[first[exact used|exact(ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 1 T)|
     exact(ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 2(and_left _ _ _ ga))|exact(ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 2(and_left _ _ _ gb))|
     solve[apply ArithmeticRankStampNodes.capacity;first[exact(ArithmeticRankStampChildren.num_width _ _ _ _ 0 N)|exact(ArithmeticRankStampChildren.num_width _ _ _ _ 0(and_right _ _ _ ga))|
     exact(ArithmeticRankStampChildren.num_width _ _ _ _ 1(and_right _ _ _ ga))|exact(ArithmeticRankStampChildren.num_width _ _ _ _ 0(and_right _ _ _ gb))|
     exact(ArithmeticRankStampChildren.num_width _ _ _ _ 1(and_right _ _ _ gb))]]|
     eapply transitive;[eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact(and_left _ _ _ local)|apply ArithmeticDigitBounds.extend_left]|exact used]]|]);lia. }
 pose proof(ArithmeticUniversalBlocks.assigned 10 G(width X)_ s bnd paid)as line;rewrite point_sub,assign_lift,ArithmeticLocalAssignments.assign_up in line.
 assert(E:point X(ss(ArithmeticLocalAssignments.assign 10 s)(rr(fun i=>10+i)w))(ss(ArithmeticLocalAssignments.assign 10 s)Var)V=point X w s V).
 {apply point_ext;[intros j _;apply ArithmeticLocalAssignments.assign_up|intros j hj;apply ArithmeticLocalAssignments.assign_before;exact hj]. }
 rewrite E in line;exact(imp_elim _ _ _ (imp_elim _ _ _ line local)head).
Qed.
End ArithmeticDevelopedDeclarationPolicy.
Print Assumptions ArithmeticDevelopedDeclarationPolicy.purchase.
