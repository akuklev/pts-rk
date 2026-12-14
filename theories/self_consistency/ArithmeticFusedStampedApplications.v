(** Induct on the original typing stamp. Every remaining application step
    carries its strict predecessor, normal source and actual readback clause. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandLambda ArithmeticFusedOperandProduct ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedLambdaOperandTyping ArithmeticCapturedBinderRows
 ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes
 ArithmeticSourceModelWitnesses ArithmeticPrefixRules ArithmeticBinderSkeletonCertified ArithmeticBinderSkeletonGrammar ArithmeticTypingLeafValues ArithmeticSortedHeadExclusion
 ArithmeticGuardedPlateauDescent ArithmeticTypedHeadCases ArithmeticSubstitutionVariableCases ArithmeticFusedComponentApplicationClock ArithmeticFusedOperandBranches ArithmeticFusedOperandStamp ArithmeticJointBetaInputs ArithmeticCapturedInnerReadCases ArithmeticFusedPathDeclarationProductClock.
Module ArithmeticFusedStampedApplications.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation prevrow:=ArithmeticFusedOperandStamp.row. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation leaf_tag:=ArithmeticBinderSkeletonGrammar.leaf_tag.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].


Local Abbreviation cls_at:=ArithmeticFusedOperandBranches.classifier.
Local Abbreviation move_cls:=ArithmeticFusedOperandBranches.move_classifier.
Local Abbreviation same_obs:=ArithmeticFusedOperandBranches.change.
Local Abbreviation same_row:=ArithmeticFusedOperandBranches.change_row.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation seen:=ArithmeticCapturedInnerReadCases.result.

Definition applications:=forall G Q K N F T R budget v r j n k C D u f a X x h y z d A g gv U V ca av cb bv tr hc ha fr ar kind w,
 sup G Q K N F T R budget v r->derives G(prevrow Q K N F v r j)->derives G(scene Q F v r n k C D u)->
 derives G(Le(Succ j)(low Q))->derives G(nf N(Succ n)(app f a))->derives G(mix Q N j(Succ n)C f a X U V ca av cb bv tr hc ha)->
 derives G(Eq x(app fr ar))->derives G(raw K k u f fr)->derives G(raw K k u a ar)->derives G(seen kind K n fr ar h y w)->
 cls_at G K(dst F T R)n k D u X z d A g gv->derives G(ty(dst F T R)n D y A).

Lemma read_cases G Q K N F T R budget v r j n k C D u f a X x h y z d A g gv U V ca av cb bv tr hc ha fr ar
 (res:sup G Q K N F T R budget v r)(prev:derives G(prevrow Q K N F v r j))(place:derives G(scene Q F v r n k C D u))
 (fit:derives G(Le(Succ j)(low Q)))(normal:derives G(nf N(Succ n)(app f a)))(src:derives G(mix Q N j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (shape:derives G(Eq x(app fr ar)))(sf:derives G(raw K k u f fr))(sa:derives G(raw K k u a ar))(rd:derives G(ArithmeticTypedSourcePackets.read K n x h y))
 (cls:cls_at G K(dst F T R)n k D u X z d A g gv)(use:applications):derives G(ty(dst F T R)n D y A).
Proof.
 assert(trace:derives G(ArithmeticTypedSourcePackets.read K n(app fr ar)h y))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 eapply(ArithmeticCapturedInnerReadCases.trace G K n fr ar h y _ (ArithmeticFusedPathDeclarationProductRanks.compact res)trace).
 intros J e kind w m see;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply(use J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
 (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)(rn e f)(rn e a)(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv)
 (rn e U)(rn e V)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e tr)(rn e hc)(rn e ha)(rn e fr)(rn e ar)kind w
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res) ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)
 ltac:(lift m place ArithmeticFusedOperandScene.scene_ren)(m _ fit)).
 - pose proof(m _ normal)as z0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
 - lift m src ArithmeticFusedPathDeclarationApplicationSource.mixture_ren.
 - pose proof(m _ shape)as z0;cbn[rename_formula]in z0;rewrite ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
 - lift m sf fact_rename.
 - lift m sa fact_rename.
 - exact see.
 - exact(move_cls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls).
Qed.

Lemma physical G Q K N F T R budget v r p n k C D u f a X x h y z d A g gv U V ca av cb bv s hs b
 (res:sup G Q K N F T R budget v r)(ih:derives G(prevrow Q K N F v r p))(geo:derives G(scene Q F v r n k C D u))
 (fit:derives G(Le(Succ p)(low Q)))(normal:derives G(nf N(Succ n)(app f a)))(parts:derives G(mix Q N p(Succ n)C f a X U V ca av cb bv s hs b))
 (op:derives G(row K n k u(app f a)x h y))(cls:cls_at G K(dst F T R)n k D u X z d A g gv)(use:applications):
 derives G(ty(dst F T R)n D y A).
Proof.
 eapply(ArithmeticFusedComponentApplicationClock.raw_children G K n k u f a x h y _ (ArithmeticFusedPathDeclarationProductRanks.compact res)(and_left _ _ _ op)(and_right _ _ _ op)).
 intros J e fr ar m same sf sa rd;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ ih)as smaller;rewrite ArithmeticFusedOperandStamp.row_ren in smaller.
 pose proof(m _ normal)as norm;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in norm.
 exact(read_cases J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
 (rn e p)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)(rn e f)(rn e a)(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv)
 (rn e U)(rn e V)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e s)(rn e hs)(rn e b)fr ar
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)smaller ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)(m _ fit)norm
 ltac:(lift m parts ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)same sf sa rd(move_cls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls)use).
Qed.


Lemma application G Q K N F T R budget v r j n k C D u f a X x h y z d A g gv
 (res:sup G Q K N F T R budget v r)(prev:derives G(prevrow Q K N F v r j))(place:derives G(scene Q F v r n k C D u))(fit:derives G(Le(Succ j)(low Q)))
 (old:derives G(obs Q N(Succ j)(Succ n)C(app f a)X))(subject:derives G(row K n k u(app f a)x h y))
 (cls:cls_at G K(dst F T R)n k D u X z d A g gv)(use:applications):derives G(ty(dst F T R)n D y A).
Proof.
 pose(norm:=and_right _ _ _ (and_left _ _ _ old)).
 eapply(ArithmeticFusedPathDeclarationApplicationSource.descend_mixed G Q N j(Succ n)C(app f a)X f a _
 (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))fit(ArithmeticFusedPathDeclarationProductRanks.normal res)norm
 (and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ old))(and_right _ _ _ old))(eq_reflexivity _ _)).
 intros J e U V ca av cb bv tr hc ha m src;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ norm)as hn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in hn.
 pose proof(m _ subject)as op;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in op.
 exact(physical J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
 (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)(rn e f)(rn e a)(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv)
 U V ca av cb bv tr hc ha(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)
 ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m place ArithmeticFusedOperandScene.scene_ren)(m _ fit)hn src op(move_cls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls)use).
Qed.
Definition lambda G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv
 (res:sup G Q K N F T R budget v r)(ih:derives G(prevrow Q K N F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le(Succ j)(low Q)))
 (old:derives G(obs Q N(Succ j)(Succ n)C(lam U t)X))(op:derives G(row K n k u(lam U t)x h y))(cls:cls_at G K(dst F T R)n k D u X z d A g gv):
 derives G(ty(dst F T R)n D y A).
Proof.
 destruct cls as [[rd formed]|[ex _]].
 - exact(ArithmeticFusedOperandLambda.earlier G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv res ih geo fit old op rd formed).
 - apply false_elim;eapply(ArithmeticSortedHeadExclusion.lambda G Q(Succ n)C U t g(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))).
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ old))];eqs.
Qed.

Theorem dispatch G Q K N F T R budget v r j n k C D u t X x h y z d A g gv
 (res:sup G Q K N F T R budget v r)(ih:derives G(prevrow Q K N F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le(Succ j)(low Q)))
 (old:derives G(obs Q N(Succ j)(Succ n)C t X))(op:derives G(row K n k u t x h y))(cls:cls_at G K(dst F T R)n k D u X z d A g gv)(use:applications):
 derives G(ty(dst F T R)n D y A).
Proof.
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ n)C t X _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))(and_left _ _ _ (and_left _ _ _ old))).
 - intros J e flag a m shape;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
   pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o.
   pose proof(m _ op)as rd;rewrite ArithmeticCapturedBinderRows.row_ren in rd.
   exact(ArithmeticFusedOperandBranches.leaf J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
   (Succ(rn e j))(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)flag a(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv)
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)(m _ fit)
   (same_obs _ _ _ _ _ _ _ _ _ _ shape(eq_reflexivity J _)o)(same_row _ _ _ _ _ _ _ _ _ _ shape rd)(move_cls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls)).
 - intros J e kind a b m shape;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
   pose(res1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res).
   pose proof(m _ geo)as place;rewrite ArithmeticFusedOperandScene.scene_ren in place.
   pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o.
   pose proof(m _ op)as rd;rewrite ArithmeticCapturedBinderRows.row_ren in rd.
   pose proof(m _ ih)as smaller;rewrite ArithmeticFusedOperandStamp.row_ren in smaller.
   pose(orig:=same_obs _ _ _ _ _ _ _ _ _ _ shape(eq_reflexivity J _)o).
   pose(whole:=same_row _ _ _ _ _ _ _ _ _ _ shape rd).

   pose(cc:=move_cls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m cls).
   destruct kind.
   + eapply(ArithmeticFusedOperandProduct.earlier J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r) (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)a b(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A));[exact res1|exact smaller|exact place|exact(m _ fit)|exact orig|exact whole|exact(ArithmeticFusedOperandBranches.link _ _ _ _ _ _ _ _ _ _ _ _ _ cc)].
   + eapply(lambda J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r) (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)a b(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv));[exact res1|exact smaller|exact place|exact(m _ fit)|exact orig|exact whole|exact cc].
   + eapply(application J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r) (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)a b(rn e X)(rn e x)(rn e h)(rn e y)(rn e z)(rn e d)(rn e A)(rn e g)(rn e gv));[exact res1|exact smaller|exact place|exact(m _ fit)|exact orig|exact whole|exact cc|exact use].
Qed.


Lemma retime G Q N j p n C t X (e:derives G(Eq j p))(old:derives G(obs Q N j n C t X)):derives G(obs Q N p n C t X).
Proof. apply and_intro;[exact(and_left _ _ _ old)|eapply ArithmeticFusedPathDeclarationProductClock.retime;[exact e|exact(and_right _ _ _ old)]]. Qed.

Theorem step G Q K N F T R budget v r j(res:sup G Q K N F T R budget v r)(prev:derives G(prevrow Q K N F v r j))(use:applications):
 derives G(prevrow Q K N F v r(Succ j)).
Proof.
 apply ArithmeticFusedOperandStamp.intro;intros J e s m eq;apply imp_intro.
 match goal with |-derives (?H::?B) _=>pose(req:=here B H)end.
 eapply or_elim;[exact req| |].
 all:match goal with |-derives (?H::?B) _=>pose(st:=here B H);assert(more:mv G(H::B)e)by(intros Y h0;apply under,under,m;exact h0)end.
 all:pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 all:pose proof(more _ prev)as smaller;rewrite ArithmeticFusedOperandStamp.row_ren in smaller.
 all:pose(place:=and_left _ _ _ st);pose(lim:=and_left _ _ _ (and_right _ _ _ st));pose(rest:=and_right _ _ _ (and_right _ _ _ st)).
 all:pose(old:=and_left _ _ _ rest);pose(subj:=and_left _ _ _ (and_right _ _ _ rest));pose(cf:=and_right _ _ _ (and_right _ _ _ rest)).
 all:match goal with |-derives ?L _=>assert(same:derives L(Eq(s 0)(Succ(rn e j))))by(apply under,under;exact eq)end.
 all:pose(age:=left_equality _ _ _ _ same lim).
 all:pose(orig:=retime _ _ _ _ _ _ _ _ _ same old).
 - eapply(dispatch _(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
   (rn e j)(s 1)(s 2)(s 3)(s 4)(s 5)(s 15)(s 6)(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)(s 13)(s 14)rs smaller place age orig subj);[left;split;[exact(and_left _ _ _ cf)|exact(and_right _ _ _ cf)]|exact use].
 - eapply(dispatch _(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
   (rn e j)(s 1)(s 2)(s 3)(s 4)(s 5)(s 15)(srt(s 13))(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)(s 13)(s 14)rs smaller place age orig subj);[right;split;[apply eq_reflexivity|apply symmetry;exact cf]|exact use].
Qed.

Theorem all_rows G Q K N F T R budget v r(res:sup G Q K N F T R budget v r)(use:applications):
 derives G(All(ArithmeticFusedOperandStamp.property Q K N F v r)).
Proof. apply ArithmeticFusedOperandStamp.induction;intros J e j m prev;eapply step;[exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)|exact prev|exact use]. Qed.
End ArithmeticFusedStampedApplications.
Print Assumptions ArithmeticFusedStampedApplications.dispatch.
Print Assumptions ArithmeticFusedStampedApplications.all_rows.
