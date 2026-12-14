(** The unselected right address of a retained application belongs to the
    previous literal callee's body. Recover the signed child in its binder
    context and identify its image in the actual contractum. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 ArithmeticDevelopedSelectedCrossingInduction ArithmeticDevelopedBetaCrossing
 ArithmeticDevelopedKeepRight ArithmeticDevelopedSignedMarkedPass ArithmeticDevelopedRegisteredOperator
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedApplication ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedRegisteredLeaf ArithmeticLiftedPassStorage
 ArithmeticLiftedPassAgreementEffects ArithmeticOccurrenceApplicationImages ArithmeticOccurrenceCopyDescent
 ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticClauseFormula
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticDomainSyntax ArithmeticBinaryConstructors
 ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticFactTransport ArithmeticSelectedStampWitness
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOrderDeductions
 ArithmeticCheckerProgram StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroHead ArithmeticDevelopedSourcePolicy ArithmeticFusedSelectedIndexedPosition
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedPathInvariant ArithmeticDevelopedObservedNode ArithmeticQuantifierBlocks
 ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticRankStampNodes
 ArithmeticFusedSelectedSpineSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCheckerFacts ArithmeticStampCopyProgram
 ArithmeticContextInsertionSyntax ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPath
 ArithmeticSelectedStampLeaves ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceRouteAlternatives
 ArithmeticRankStampWitness ArithmeticDevelopedRegisteredTyping ArithmeticFusedSelectedTypedMarkRules
 ArithmeticDevelopedOperandAncestry ArithmeticFusedSelectedPathRows ArithmeticFusedSelectedPath
 ArithmeticFusedSelectedQueryCopy ArithmeticDevelopedRootCallee ArithmeticSuccessorDeductions
 ArithmeticDevelopedSourceChecks ArithmeticSelectedStampViews ArithmeticSelectedStampStorage
 ArithmeticDevelopedFiringDecrease ArithmeticOffsetSubstitutionSetup
 ArithmeticCallBounds ArithmeticDevelopedOffsetContractum ArithmeticFusedSelectedPathStart EAProofTactics.
Module ArithmeticDevelopedLiteralExceptionSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed. Local Abbreviation operator:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation model:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation ready p:=(ArithmeticLiftedPassAgreementEffects.valid(grid p)).
Local Abbreviation box p:=(ArithmeticDevelopedBetaCrossing.copy_box(grid p)).
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation selected:=ArithmeticDevelopedSelectedCrossingInduction.selected.
Local Abbreviation record:=ArithmeticDevelopedKeepRight.crossing. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation assign:=ArithmeticLocalAssignments.assign.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].

(** Source slots 0,1 are the two children; 2,3,4 are the parent grade and two
    stamps. Slots 5,6,7 are the right child's type, grade and height. Slots
    8--11 are the two raw images and stamps; 12 is the source body type. *)
Definition fields X Z q n E arg am body bm out om (s:fs):=
 And(Eq body(app(s 0)(s 1)))(And(Eq bm(tag(s 2)(s 3)(s 4)))
 (And(Eq out(app(s 8)(s 9)))(And(Eq om(tag(s 2)(s 10)(s 11)))
 (And(ty(obs X)n E(app(s 0)(s 1))(s 12))
 (And(signed X Z n E(s 1)(s 5)(s 6)(s 4)(s 7))
 (And(ty(obs X)n E(s 1)(s 5))(And(nf(obs X)n(s 1))
 (move q Zero arg am(s 1)(s 4)(s 9)(s 11))))))))).
Definition ceiling X bm out om:=Add(ArithmeticFusedSelectedSpineSyntax.width X)(Add bm(Add out om)).
Definition recovered X Z q n E arg am body bm out om:=block 13(ceiling X bm out om)
 (fields(ArithmeticSelectedStampWitness.lift 13 X)(up 13 Z)(fun i=>up 13(q i))(up 13 n)(up 13 E)
  (up 13 arg)(up 13 am)(up 13 body)(up 13 bm)(up 13 out)(up 13 om)Var).

Local Lemma fields_ren X Z q n E arg am body bm out om s h:
 rename_formula h(fields X Z q n E arg am body bm out om s)=
 fields(rx h X)(rn h Z)(rr h q)(rn h n)(rn h E)(rn h arg)(rn h am)(rn h body)(rn h bm)(rn h out)(rn h om)(rr h s).
Proof. unfold fields;cbn[rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename,
 !ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticFusedSelectedTypedMarkWitness.signed_ren,
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename.
 unfold tag;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Local Lemma fields_sub X Z q n E arg am body bm out om s h:
 subst_formula h(fields X Z q n E arg am body bm out om s)=
 fields(ArithmeticSelectedStampWitness.sub h X)(st h Z)(ss h q)(st h n)(st h E)(st h arg)(st h am)(st h body)(st h bm)(st h out)(st h om)(ss h s).
Proof. unfold fields;cbn[subst_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticContextInsertionSyntax.binary_subst,
 ArithmeticFusedSelectedTypedMarkWitness.signed_sub,ArithmeticHereditaryNormalSyntax.normal_subst.
 unfold move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;
 cbn[subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst.
 unfold tag;rewrite !ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma recovered_ren X Z q n E arg am body bm out om h:
 rename_formula h(recovered X Z q n E arg am body bm out om)=
 recovered(rx h X)(rn h Z)(rr h q)(rn h n)(rn h E)(rn h arg)(rn h am)(rn h body)(rn h bm)(rn h out)(rn h om).
Proof. unfold recovered;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_ren,ArithmeticSelectedStampWitness.ren_lift,!ArithmeticBoundedClauseSyntax.up_rename.
 unfold fields,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,rr;
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Local Lemma witness_bounds G X Z q n E arg am body bm out om s
 (H:derives G(fields X Z q n E arg am body bm out om s)):
 forall j,j<13->derives G(Le(s j)(ceiling X bm out om)).
Proof.
 pose(V:=ceiling X bm out om).
 assert(source_cap:derives G(Le(ArithmeticFusedSelectedSpineSyntax.width X)V))by apply ArithmeticAdditionCancellation.extend_right.
 assert(tail_cap:derives G(Le(Add bm(Add out om))V))by apply ArithmeticDigitBounds.extend_left.
 assert(bm_cap:derives G(Le bm V))by(eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticAdditionCancellation.extend_right|exact tail_cap]).
 assert(images:derives G(Le(Add out om)V))by(eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticDigitBounds.extend_left|exact tail_cap]).
 assert(raw_cap:derives G(Le out V))by(eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticAdditionCancellation.extend_right|exact images]).
 assert(om_cap:derives G(Le om V))by(eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticDigitBounds.extend_left|exact images]).
 pose(after_body:=and_right _ _ _ H);pose(after_mark:=and_right _ _ _ after_body);pose(after_out:=and_right _ _ _ after_mark).
 pose(rows:=and_right _ _ _ after_out);pose(sig0:=and_left _ _ _ (and_right _ _ _ rows)).
 pose(ranked:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ sig0)))).
 pose(parent_ty:=and_left _ _ _ rows);pose(child_ty:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rows))).
 pose(parent_field:=fun j=>ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.typed G X _ _ _ _ j parent_ty)source_cap).
 pose(child_field:=ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.typed G X _ _ _ _ 3 child_ty)source_cap).
 pose(rank_field:=fun j=>ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ j ranked)source_cap).
 pose(src_marks:=ArithmeticFusedSelectedPathRows.kids G V false(s 2)Zero(s 3)(s 4)
    (ArithmeticOrderDeductions.left_equality _ _ _ _ (and_left _ _ _ after_body)bm_cap)).
 pose(dst_marks:=ArithmeticFusedSelectedPathRows.kids G V false(s 2)Zero(s 10)(s 11)
    (ArithmeticOrderDeductions.left_equality _ _ _ _ (and_left _ _ _ after_out)om_cap)).
 pose(dst_raw:=ArithmeticOrderDeductions.left_equality _ _ _ _ (and_left _ _ _ after_mark)raw_cap).
 pose(below_left:=fun f x (h:derives G(Le(app f x)V))=>ArithmeticOrderDeductions.transitive _ _ _ _
  (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TApp f x))h).
 pose(below_right:=fun f x (h:derives G(Le(app f x)V))=>ArithmeticOrderDeductions.transitive _ _ _ _
  (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.second_bound G TApp f x))h).
 intros j lim;do 13(destruct j as [|j];[first[exact(parent_field 3)|exact child_field|exact(rank_field 4)|exact(rank_field 5)|
   exact(and_left _ _ _ src_marks)|exact(and_left _ _ _ (and_right _ _ _ src_marks))|exact(and_right _ _ _ (and_right _ _ _ src_marks))|
   exact(and_left _ _ _ (and_right _ _ _ dst_marks))|exact(and_right _ _ _ (and_right _ _ _ dst_marks))|
   exact(below_left _ _ (parent_field 2))|exact(below_right _ _ (parent_field 2))|exact(below_left _ _ dst_raw)|exact(below_right _ _ dst_raw)]|]);lia.
Qed.
Local Lemma pack G X Z q n E arg am body bm out om s
 (H:derives G(fields X Z q n E arg am body bm out om s)):
 derives G(recovered X Z q n E arg am body bm out om).
Proof. unfold recovered;eapply(ArithmeticWitnessAssignments.witnesses _ 13 _ _ s);[exact(witness_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ H)|].
 rewrite fields_sub,ArithmeticSelectedStampWitness.assign_lift,!ArithmeticLocalAssignments.assign_up.
 unfold fields,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,ss;
 rewrite !ArithmeticLocalAssignments.assign_up;exact H. Qed.
Theorem recovered_bounded X Z q n E arg am body bm out om:bounded(recovered X Z q n E arg am body bm out om).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold fields,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel.
 repeat first[apply ArithmeticDevelopedSourcePolicy.signed_bound|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_eq|apply bounded_and]. Qed.
Theorem open_right G X Z q n E arg am body bm out om A
 (H:derives G(recovered X Z q n E arg am body bm out om))
 (use:forall J h s,ext G J h->derives J(fields(rx h X)(rn h Z)(rr h q)(rn h n)(rn h E)
  (rn h arg)(rn h am)(rn h body)(rn h bm)(rn h out)(rn h om)s)->derives J(rename_formula h A)):derives G A.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 13);[|exact H].
 unfold ArithmeticQuantifierBlocks.raise;eapply(use _ (fun i=>13+i)Var);[|apply here].
 apply ArithmeticSourceModelWitnesses.under_block. Qed.

(** Start with the signed row of the actual returned body. The same physical
    copy produces both contractum components and the child copy below. *)
Local Lemma from_application G X Z q n E arg am body bm out om f x W
 (cfg:derives G(conditions(obs X)))(machine:derives G(model q))
 (body_eq:derives G(Eq body(app f x)))
 (source:derives G(operator X Z n E body W bm))
 (copy:derives G(move q Zero arg am body bm out om)):
 derives G(recovered X Z q n E arg am body bm out om).
Proof.
 pose(chart:=and_left _ _ _ source).
 assert(row:derives G(ArithmeticFusedSelectedTypedMark.row X Z n E(app f x)W bm))
 by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ source)];eqs).
 eapply(ArithmeticFusedSelectedTypedMarkView.application G X Z n E f x W bm _ chart row).
 intros J h o more stamp origin left right;rewrite recovered_ren.
 pose proof(more _ body_eq)as subj;cbn[rename_formula]in subj;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 pose proof(more _ copy)as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
 assert(actual:derives J(move(rr h q)Zero(rn h arg)(rn h am)(app(rn h f)(rn h x))
  (tag(o 5)(o 10)(o 12))(rn h out)(rn h om))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cp)]|
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cp)]];eqs. }
 pose(head:=and_left _ _ _ origin);pose(dec:=and_right _ _ _ (and_right _ _ _ origin)).
 pose(payload:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ dec))).
 assert(signature:derives J(signed(rx h X)(rn h Z)(rn h n)(rn h E)(rn h x)(o 0)(o 3)(o 12)(o 13)))by(exact(and_intro _ _ _ payload right)).
 pose(parent_ty:=and_left _ _ _ (and_right _ _ _ head)).
 pose(child_ty:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ head)))).
 pose(normal:=ArithmeticFusedZeroHead.second J(obs(rx h X))ArithmeticBinaryConstructors.AppNode(rn h n)(rn h f)(rn h x)
  ltac:(lift more cfg conditions_rename)(and_left _ _ _ head)).
 eapply(ArithmeticOccurrenceApplicationImages.children J(rr h q)Zero(rn h arg)(rn h am)(rn h f)(rn h x)
   (o 10)(o 12)(o 5)(rn h out)(rn h om)_ ltac:(lift more machine ArithmeticOccurrenceCopyDescent.models_ren)actual).
 intros K j y z b c next raw stamp0 _ rhs;rewrite recovered_ren.
 pose(s:=fun i=>nth i[rn j(rn h f);rn j(rn h x);rn j(o 5);rn j(o 10);rn j(o 12);
   rn j(o 0);rn j(o 3);rn j(o 13);y;z;b;c;rn j(rn h W)]Zero).
 apply(pack _ _ _ _ _ _ _ _ _ _ _ _ s).
 unfold fields;apply and_intro;[|apply and_intro;[|apply and_intro;[|apply and_intro;
  [|apply and_intro;[|apply and_intro;[|apply and_intro;[|apply and_intro]]]]]]].
 - pose proof(next _ subj)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - pose proof(next _ stamp)as e;cbn[rename_formula]in e;unfold ArithmeticFusedSelectedApplication.label,tag in e;rewrite !ArithmeticCallSyntax.pair_rename in e;exact e.
 - exact raw.
 - exact stamp0.
 - pose proof(next _ parent_ty)as a;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - lift next signature ArithmeticFusedSelectedTypedMarkWitness.signed_ren.
 - lift next child_ty ArithmeticTypedEnvironmentSyntax.typing_rename.
 - lift next normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact rhs.
Qed.

(** The source operator is at the left input of this recorded beta. Its own
    signed marked pass supplies the returned binder and its exact body stamp. *)
Theorem at_literal G X Z p D V parent child finish v
 (cfg:derives G(conditions(obs X)))(table:derives G(ready p))
 (cross:derives G(record p parent child finish v))
 (left:derives G(operator X Z(v 0)D(v 1)V(v 3)))
 (body:derives G(shape false(v 11))):
 derives G(recovered X Z(box p)(Succ(v 0))(xt D(v 7))(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)).
Proof.
 pose(edge:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cross))).
 pose(callee:=ArithmeticDevelopedSignedMarkedPass.at_operator G X Z(grid p)(v 0)D(v 1)V(v 3)
  (lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17))cfg(and_left _ _ _ table)left edge).
 pose(actual:=ArithmeticDevelopedBetaCrossing.at_crossing G p parent child finish v table cross).
 pose(machine:=and_right _ _ _ table).
 eapply(ArithmeticFusedSelectedTypedMarkView.binder G X Z true(v 0)D(v 7)(v 11)V _ _
  (and_left _ _ _ callee)(and_right _ _ _ callee)).
 intros J h a i g W al bl more label _ _ _ signed_body;rewrite recovered_ren,ArithmeticBinaryConstructors.binary_rename.
 unfold bind in label;rewrite !ArithmeticCallSyntax.pair_rename in label.
 pose(last:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ label)).
 assert(row:derives J(operator(rx h X)(rn h Z)(Succ(rn h(v 0)))(xt(rn h D)(rn h(v 7)))(rn h(v 11))W(rn h(v 17)))).
 { apply and_intro;[lift more (and_left _ _ _ callee) ArithmeticFusedSelectedTypedMarkTable.model_ren|].
   eapply ArithmeticFactTransport.transport;[|exact signed_body];eqs. }
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head J false(rn h(v 11))_ ltac:(lift more body ArithmeticFusedOccurrenceCopyHead.shape_ren)).
 intros K j f x next sub;rewrite recovered_ren.
 eapply from_application with(f:=f)(x:=x)(W:=rn j W).
 - pose proof(more _ cfg)as c0;rewrite conditions_rename in c0;lift next c0 conditions_rename.
 - pose proof(more _ machine)as m0;change(derives J(rename_formula h(model(box p))))in m0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in m0;
   lift next m0 ArithmeticOccurrenceCopyDescent.models_ren.
 - exact sub.
 - pose proof(next _ row)as r;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren in r;exact r.
 - pose proof(more _ actual)as c0;rewrite ArithmeticOccurrenceCopyDescent.move_ren in c0;lift next c0 ArithmeticOccurrenceCopyDescent.move_ren.
Qed.

Local Abbreviation finish m F x g L B:=(key m(app F x)(tag g L B)).
Definition replacement p (v:fs):=And(pick(box p)Zero(v 11))(And(shape false(v 8))(And(Eq(v 12)(v 8))(Eq(v 13)(v 10)))).
Local Abbreviation right X Z p D v:=(recovered X Z(box p)(Succ(v 0))(xt D(v 7))(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)).
Theorem at_exception G X Z p D V parent child v m F x g L B
 (cfg:derives G(conditions(obs X)))(table:derives G(ready p))
 (bound:ArithmeticDevelopedPathInvariant.bounds G p m(app F x)(tag g L B))
 (cross:derives G(record p parent child(finish m F x g L B)v))
 (post:derives G(ArithmeticDevelopedObservedNode.now p(v 0)(v 12)(v 13)))
 (left:derives G(operator X Z(v 0)D(v 1)V(v 3))):
 derives G(Or(right X Z p D v)(replacement p v)).
Proof.
 eapply or_elim;[exact(ArithmeticDevelopedSelectedCrossingInduction.exception_origins _ _ _ _ _ _ _ _ _ _ _ table bound cross post)| |].
 - apply or_left;eapply at_literal;[apply under;exact cfg|apply under;exact table|apply under;exact cross|apply under;exact left|apply here].
 - apply or_right,here.
Qed.

Theorem at_registered G X Z P w Q U D V T oh th p N E k c n uf l parent child v m F x g L B
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (anchor:derives G(ArithmeticFusedSelectedIndexedPosition.anchor X P w N E k c n uf))
 (src:ArithmeticDevelopedOffsetInduction.bounds G p n uf l)(dst:ArithmeticDevelopedOffsetInduction.bounds G p(v 0)(v 1)(v 3))
 (path:derives G(ArithmeticDevelopedOffsetPrefix.path p(key n uf l)(key(v 0)(v 1)(v 3))))
 (depth:derives G(Eq(v 0)(w 3)))(mark:derives G(Eq l(w 6)))
 (table:derives G(ready p))(bound:ArithmeticDevelopedPathInvariant.bounds G p m(app F x)(tag g L B))
 (cross:derives G(record p parent child(finish m F x g L B)v))
 (post:derives G(ArithmeticDevelopedObservedNode.now p(v 0)(v 12)(v 13))):
 derives G(Or(right X Z p D v)(replacement p v)).
Proof.
 eapply at_exception;[exact(and_left _ _ _ (and_right _ _ _ grant))|exact table|exact bound|exact cross|exact post|].
 exact(ArithmeticDevelopedRegisteredOperator.at_path G X Z P w Q U D V T oh th p N E k c n uf l(v 0)(v 1)(v 3) grant anchor src dst path depth mark).
Qed.

Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation capacity:=ArithmeticFusedSelectedPath.capacity.
Local Abbreviation reached:=ArithmeticFusedSelectedPath.reached.
Local Abbreviation room:=ArithmeticFusedSelectedPathRows.room.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation prior:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation visit:=ArithmeticDevelopedOperandAncestry.visit.
Local Abbreviation route:=ArithmeticDevelopedOperandAncestry.Route.

(** Identify the literal callee in the very grant that supplies the signed
    operator; both the term and the entire binder decoration are preserved. *)
Theorem registered_callee G X Z P w Q U D V T oh th p N E k c n uf l parent child finish v
 (paid:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(anchor X P w N E k c n uf))
 (src:bounds G p n uf l)(dst:bounds G p(v 0)(v 1)(v 3))
 (path:derives G(prior p(key n uf l)(key(v 0)(v 1)(v 3))))
 (depth:derives G(Eq(v 0)(w 3)))(mark:derives G(Eq l(w 6)))
 (table:derives G(ready p))(cross:derives G(record p parent child finish v)):
 derives G(And(Eq(lam(v 7)(v 11))(w 5))(Eq(bind(v 14)(v 15)(v 16)(v 17))(w 6))).
Proof.
 pose(op:=ArithmeticDevelopedRegisteredOperator.at_path G X Z P w Q U D V T oh th p N E k c n uf l(v 0)(v 1)(v 3)paid loc src dst path depth mark).
 pose(input:=ArithmeticDevelopedRootCallee.returned G X P w N E k c n uf l p(v 0)(v 1)(v 3)
   (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ paid))))loc depth src dst path).
 pose(initial:=transitivity _ _ _ _ (ArithmeticDevelopedOffsetInduction.same_label _ _ _ _ _ _ _ _ src dst path)mark).
 pose(edge:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cross))).
 pose(same:=ArithmeticDevelopedSignedMarkedPass.fixed G X Z(grid p)(v 0)D(v 1)V(v 3)
  (lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17))(and_left _ _ _ (and_right _ _ _ paid))
  (and_left _ _ _ op)(and_left _ _ _ table)(and_right _ _ _ op)edge).
 apply and_intro;[eapply transitivity;[apply symmetry;exact(and_left _ _ _ same)|exact(and_right _ _ _ input)]|
 eapply transitivity;[apply symmetry;exact(and_right _ _ _ same)|exact initial]].
Qed.

(** Register the address in the grant's existing path table. Its root is the
    original literal callee (w 5,w 6); the two actual moves are binder body,
    then application right. All size bounds follow from the same signed rows. *)
Theorem at_callee_address G X Z P w Q U D V T oh th q (v s:fs)
 (paid:derives G(grant X Z P w Q U D V T oh th))
 (identity:derives G(And(Eq(lam(v 7)(v 11))(w 5))(Eq(bind(v 14)(v 15)(v 16)(v 17))(w 6))))
 (r:derives G(fields X Z q(Succ(v 0))(xt D(v 7))(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)s)):
 derives G(reached(w 14)(capacity(width X w))D(w 5)(w 6)(xt D(v 7))(Succ Zero)(s 1)(s 4)).
Proof.
 pose(wide:=ArithmeticFusedSelectedQueryCopy.includes_source G X w).
 pose(old:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ paid)).
 assert(sig0:derives G(signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(EAProofTactics.ProjectField.field paid).
 pose(mark0:=ArithmeticFusedSelectedTypedMarkRules.marked _ _ _ _ _ _ _ _ (and_left _ _ _ sig0)).
 pose(typed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))))).
 pose(cap0:=fun i=>ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ i old)wide).
 pose(cap1:=fun i=>ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.typed _ X _ _ _ _ i typed)wide).
 pose(cs:=ArithmeticOrderDeductions.transitive _ _ _ _ mark0 wide).
 assert(root_room:derives G(room(width X w)D Zero(w 5)(w 6))).
 { apply and_intro;[exact(cap0 1)|apply and_intro;[apply ArithmeticOrderDeductions.zero|apply and_intro;[exact(cap0 2)|exact cs]]]. }
 assert(table:derives G(ArithmeticFusedSelectedPath.model(capacity(width X w))(w 14)))by(EAProofTactics.ProjectField.field paid).
 pose(root:=ArithmeticFusedSelectedPathRows.root _ _ _ _ _ _ table root_room).
 pose(eraw:=and_left _ _ _ identity);pose(elab:=and_right _ _ _ identity).
 pose(raw_bound:=ArithmeticOrderDeductions.left_equality _ _ _ _ (symmetry _ _ _ eraw)(cap0 2)).
 pose(lab_bound:=ArithmeticOrderDeductions.left_equality _ _ _ _ (symmetry _ _ _ elab)cs).
 assert(raw_room:derives G(room(width X w)D Zero(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17)))).
 { apply and_intro;[exact(cap0 1)|apply and_intro;[apply ArithmeticOrderDeductions.zero|apply and_intro;assumption]]. }
 assert(start:derives G(reached(w 14)(capacity(width X w))D(w 5)(w 6)D Zero(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17)))).
 { unfold reached;eapply ArithmeticFactTransport.transport;[|exact root];eqs. }
 pose(marks:=ArithmeticFusedSelectedPathRows.kids G(width X w)true(v 14)(v 15)(v 16)(v 17)lab_bound).
 assert(body_room:derives G(room(width X w)(xt D(v 7))(Succ Zero)(v 11)(v 17))).
 { apply and_intro;[exact(cap1 1)|apply and_intro;[eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticOrderDeductions.zero|exact(cap1 0)]|apply and_intro]].
   - eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.second_bound|exact raw_bound].
   - exact(and_right _ _ _ (and_right _ _ _ marks)). }
 pose(body:=ArithmeticFusedSelectedPathRows.descend G(width X w)(w 14)D(w 5)(w 6)D Zero(v 7)(v 11)(v 16)(v 17)(v 14)(v 15)
  true true true table root_room raw_room start body_room).
 pose(e:=and_left _ _ _ r);pose(lab:=and_left _ _ _ (and_right _ _ _ r)).
 pose(path0:=route(w 14)(width X w)D(w 5)(w 6)(Succ Zero)(w 5)).
 assert(at_app:derives G(visit path0(xt D(v 7))(app(s 0)(s 1))(tag(s 2)(s 3)(s 4)))).
 { apply and_intro.
   - apply and_intro;[exact(cap1 1)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ body_room))|apply and_intro]].
     + exact(cap1 2).
     + eapply ArithmeticOrderDeductions.left_equality;[exact lab|exact(and_right _ _ _ (and_right _ _ _ marks))].
   - unfold reached;eapply ArithmeticFactTransport.transport;[|exact body];eqs. }
 exact(and_right _ _ _ (ArithmeticDevelopedOperandAncestry.child G path0(xt D(v 7))(s 0)(s 1)(s 2)(s 3)(s 4)true at_app(and_intro _ _ _ table root_room))).
Qed.

(** One call from the earlier registered left source. The consumer receives
    the source and output witnesses together with the depth-one path to that
    exact right term and stamp in the original literal callee. *)
Theorem at_registered_body G X Z P w Q U D V T oh th p N E k c n uf l parent child finish v goal
 (paid:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(anchor X P w N E k c n uf))
 (src:bounds G p n uf l)(dst:bounds G p(v 0)(v 1)(v 3))
 (path:derives G(prior p(key n uf l)(key(v 0)(v 1)(v 3))))
 (depth:derives G(Eq(v 0)(w 3)))(mark:derives G(Eq l(w 6)))
 (table:derives G(ready p))(cross:derives G(record p parent child finish v))(body:derives G(shape false(v 11)))
 (use:forall J h s,ext G J h->
 derives J(fields(rx h X)(rn h Z)(rr h(box p))(Succ(rn h(v 0)))(xt(rn h D)(rn h(v 7)))
 (rn h(v 8))(rn h(v 10))(rn h(v 11))(rn h(v 17))(rn h(v 12))(rn h(v 13))s)->
 derives J(reached(rn h(w 14))(capacity(width(rx h X)(rr h w)))(rn h D)(rn h(w 5))(rn h(w 6))
 (xt(rn h D)(rn h(v 7)))(Succ Zero)(s 1)(s 4))->derives J(rename_formula h goal)):derives G goal.
Proof.
 pose(id0:=registered_callee G X Z P w Q U D V T oh th p N E k c n uf l parent child finish v paid loc src dst path depth mark table cross).
 pose(left:=ArithmeticDevelopedRegisteredOperator.at_path G X Z P w Q U D V T oh th p N E k c n uf l(v 0)(v 1)(v 3)paid loc src dst path depth mark).
 pose(r:=at_literal G X Z p D V parent child finish v(and_left _ _ _ (and_right _ _ _ paid))table cross left body).
 eapply open_right;[exact r|]. intros J h s more got;rewrite ArithmeticBinaryConstructors.binary_rename in got.
 eapply(use J h s more got).
 pose proof(more _ paid)as auth;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in auth.
 pose proof(more _ id0)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 unfold bind in eq0;rewrite !ArithmeticCallSyntax.pair_rename in eq0.
 exact(at_callee_address J(rx h X)(rn h Z)(ArithmeticOffsetSubstitutionSetup.rename_parameters h P)(rr h w)
  (rn h Q)(rn h U)(rn h D)(rn h V)(rn h T)(rn h oh)(rn h th)(rr h(box p))(rr h v)s auth eq0 got).
Qed.

(** Consume the negative-address certificate recorded by the route induction.
    Only the second arm hands off to the whole-operand replacement. *)
Theorem at_recorded_exception G X Z P w Q U D V T oh th p N E k c n uf l parent child v m F x g L B goal
 (paid:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(anchor X P w N E k c n uf))
 (src:bounds G p n uf l)(dst:bounds G p(v 0)(v 1)(v 3))
 (path:derives G(prior p(key n uf l)(key(v 0)(v 1)(v 3))))
 (depth:derives G(Eq(v 0)(w 3)))(mark:derives G(Eq l(w 6)))
 (table:derives G(ready p))(bound:ArithmeticDevelopedPathInvariant.bounds G p m(app F x)(tag g L B))
 (event:derives G(ArithmeticDevelopedSelectedCrossingInduction.other_at p parent child(finish m F x g L B)v))
 (literal:forall J h s,ext G J h->
 derives J(fields(rx h X)(rn h Z)(rr h(box p))(Succ(rn h(v 0)))(xt(rn h D)(rn h(v 7)))
 (rn h(v 8))(rn h(v 10))(rn h(v 11))(rn h(v 17))(rn h(v 12))(rn h(v 13))s)->
 derives J(reached(rn h(w 14))(capacity(width(rx h X)(rr h w)))(rn h D)(rn h(w 5))(rn h(w 6))
 (xt(rn h D)(rn h(v 7)))(Succ Zero)(s 1)(s 4))->
 derives J(Not(pick(box(rr h p))Zero(s 1)))->derives J(rename_formula h goal))
 (whole:derives G(Imp(replacement p v)goal)):derives G goal.
Proof.
 pose(cross:=and_left _ _ _ event);pose(post:=and_left _ _ _ (and_right _ _ _ event)).
 pose(miss:=and_right _ _ _ (and_right _ _ _ event)).
 eapply or_elim;[exact(ArithmeticDevelopedSelectedCrossingInduction.exception_origins _ _ _ _ _ _ _ _ _ _ _ table bound cross post)| |].
 - eapply(at_registered_body _ X Z P w Q U D V T oh th p N E k c n uf l parent child(finish m F x g L B)v);
   [apply under;exact paid|apply under;exact loc|destruct src as [[a b]d];repeat split;apply under;assumption|
    destruct dst as [[a b]d];repeat split;apply under;assumption|
    apply under;exact path|apply under;exact depth|apply under;exact mark|apply under;exact table|apply under;exact cross|apply here|].
   intros J h s more evidence address.
   assert(ext0:ext G J h)by(intros A pr;apply more,under;exact pr).
   apply(literal J h s ext0 evidence address).
   eapply(ArithmeticDevelopedSelectedCrossingInduction.miss_at_application J(rr h p)(rn h(v 11))(s 0)(s 1));
   [exact(and_left _ _ _ evidence)|].
   pose proof(ext0 _ miss)as d;cbn[Not rename_formula]in d;rewrite ArithmeticDevelopedSelectedCrossingInduction.selected_ren in d;exact d.
 - eapply imp_elim;[apply under;exact whole|apply here].
Qed.

(** If the retained application itself occurs in an indexed launch, its
    original index supplies the parent's path, selection and copy. Descend
    all three at the identified right address and install the full contents. *)
Theorem at_indexed_body G X Z P w Q U D V T oh th q n E arg am t l u a (s:fs) b c m repl
 (paid:derives G(grant X Z P w Q U D V T oh th))
 (r:derives G(fields X Z q n E arg am t l u a s))
 (parent:derives G(ArithmeticFusedSelectedIndexedQuery.occurrence X P w n E b c m repl
   (app(s 0)(s 1))(tag(s 2)(s 3)(s 4))(app(s 8)(s 9))(tag(s 2)(s 10)(s 11)))):
 derives G(ArithmeticFusedSelectedIndexedQuery.contents X Z P w n E b c m repl
   (s 1)(s 4)(s 9)(s 11)(s 5)(s 6)(s 7)).
Proof.
 pose(rows:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r)))).
 pose(pos:=and_right _ _ _ parent).
 pose(cap0:=ArithmeticFusedSelectedIndexedPath.pays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos(and_left _ _ _ rows)).
 pose(path0:=ArithmeticDevelopedOperandAncestry.for_source X w b).
 pose(addr:=ArithmeticDevelopedOperandAncestry.child G path0 E(s 0)(s 1)(s 2)(s 3)(s 4)true
  (and_intro _ _ _ cap0(and_left _ _ _ parent))(ArithmeticDevelopedOperandAncestry.from_grant _ _ _ _ _ _ _ _ _ _ _ _ b paid)).
 assert(machines:derives G(ArithmeticDevelopedSourceChecks.models X w))by(EAProofTactics.ProjectField.field paid).
 pose(children:=ArithmeticSelectedStampViews.application G(ArithmeticSelectedStampStorage.size(obs X))(ArithmeticSelectedStampWitness.selections X)
  (syntax_bound(obs X))(syntax_table(obs X))n c(s 0)(s 1)(s 3)(s 4)(s 2)(w 7)
  (and_left _ _ _ (and_right _ _ _ machines))(and_left _ _ _ (and_right _ _ _ pos))).
 pose(copies:=ArithmeticOccurrenceCopyDescent.application G(ArithmeticFusedSelectedQuerySource.box w)c repl(w 6)(s 0)(s 1)
  (s 3)(s 4)(s 2)(s 8)(s 9)(s 10)(s 11)(s 2)(and_right _ _ _ (and_right _ _ _ machines))(and_right _ _ _ (and_right _ _ _ pos))).
 pose(sign:=and_left _ _ _ (and_right _ _ _ rows)).
 pose(typed:=and_right _ _ _ (and_right _ _ _ rows)).
 apply and_intro.
 - apply and_intro;[exact(and_right _ _ _ addr)|apply and_intro;[exact(and_left _ _ _ pos)|apply and_intro]].
   + exact(and_right _ _ _ children).
   + exact(and_right _ _ _ (and_right _ _ _ copies)).
 - apply and_intro;[exact(and_right _ _ _ sign)|apply and_intro;[exact(and_left _ _ _ typed)|apply and_intro]].
   + exact(and_left _ _ _ (and_right _ _ _ typed)).
   + exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ sign)))).
Qed.

(** The same address is one binder below the literal root. An indexed
    position counted from that root cannot identify its cutoff with the
    physical beta's local zero. A fresh body-rooted index is a different call. *)
Theorem positive_depth_cutoff G X P (w:fs) N E b n arg:
 derives G(Not(anchor X P w N E(Succ b)Zero n arg)).
Proof. apply imp_intro;assert(z:derives (anchor X P w N E(Succ b)Zero n arg::G)(Eq Zero(Add(w 4)(Succ b))))by(eapply and_left;apply here).
 eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;eapply transitivity;[exact z|apply arithmetic,addition_successor]].
Qed.
End ArithmeticDevelopedLiteralExceptionSource.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.open_right.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.at_literal.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.at_exception.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.at_registered.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.registered_callee.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.at_callee_address.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.positive_depth_cutoff.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.at_registered_body.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.at_indexed_body.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.recovered_bounded.
Print Assumptions ArithmeticDevelopedLiteralExceptionSource.at_recorded_exception.
