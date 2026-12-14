(** Return both the parent read and its literal insertion into the
    physical endpoint. With 1,800 rows for the inputs, the independently
    reconstructed script fits the predecessor's 2,352-row allowance. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticTermTowerBounds ArithmeticFusedResidentLoweredRead ArithmeticFusedResidentReadShiftAgreement
 ArithmeticFusedResidentScriptBounds ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax.
Module ArithmeticFusedResidentParentRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation op W R x y:=(fact R(Succ W)Shift[Zero;x;y]). Local Abbreviation mod W R:=(model W R(Succ W)).
Local Opaque iterate.
Definition result G M v n old H Z:=forall J g W R e new,mv G J g->derives J(mod W R)->
 derives J(op W R new(rn g H))->derives J(Le e(rn g v))->derives J(read(rename_parameters g M)(rn g n)(rn g old)e new)->derives J(rename_formula g Z).
Lemma carry G M v n old H Z J g (m:mv G J g)(go:result G M v n old H Z):result J(rename_parameters g M)(rn g v)(rn g n)(rn g old)(rn g H)(rename_formula g Z).
Proof.
 intros K f W R e new more cfg sh bd rd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite rename_term_comp in sh,bd;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rd.
 exact(go K _ W R e new(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)cfg sh bd rd).
Qed.

Lemma at_parent G P M W R n old raised H d e new v Z (mp:derives G(conditions P))(mm:derives G(conditions M))
 (mr:derives G(mod W R))(sh:derives G(op W R old raised))(rd:derives G(read P(Succ n)raised d H))
 (par:derives G(read M n old e new))(bd:derives G(Le e v))(go:result G M v n old H Z):derives G Z.
Proof.
 eapply(ArithmeticFusedResidentReadShiftAgreement.observe G P M W R n Zero old raised e new d H Z mp mm mr(zero _ _)sh par rd).
 intros J g B T m mt obs.
 exact(go J g B T(rn g e)(rn g new)m mt obs(m _ bd)ltac:(lift m par ArithmeticTypedSourcePackets.read_rename)).
Qed.
Theorem from_read G P M W R n old raised d H v Z (mp:derives G(conditions P))(mm:derives G(conditions M))
 (mr:derives G(mod W R))(sh:derives G(op W R old raised))(rd:derives G(read P(Succ n)raised d H))
 (nn:derives G(Le n v))(tt0:derives G(Le old v))(dd:derives G(Le d v))
 (bs:derives G(Le(iterate 552 v)(syntax_bound M)))(bn:derives G(Le(iterate 552 v)(normal_bound M)))
 (go:result G M(iterate 552 v)n old H Z):derives G Z.
Proof.
 eapply(ArithmeticFusedResidentLoweredRead.from_read G P M v n old raised H d W R Z mp mm rd mr sh nn tt0 dd bs bn).
 intros J g new m path receipt.
 pose(cont:=carry _ _ _ _ _ _ _ _ _ m go). rewrite iterate_rename in cont.
 pose(p:=ltac:(lift m mp conditions_rename):derives J(conditions(rename_parameters g P))).
 pose(q:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 pose(r:=ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename):derives J(read(rename_parameters g P)(Succ(rn g n))(rn g raised)(rn g d)(rn g H))).
 pose(s:=ltac:(lift m sh fact_rename):derives J(op(rn g W)(rn g R)(rn g old)(rn g raised))).
 pose(c:=ltac:(lift m mr model_rename):derives J(mod(rn g W)(rn g R))).
 eapply(ArithmeticFusedResidentScriptBounds.use J true(rename_parameters g M)(rn g n)(rn g old)(iterate 552(rn g v))new(rename_formula g Z)receipt).
 intros K f e more bd parent.
 eapply(at_parent K(rename_parameters f(rename_parameters g P))(rename_parameters f(rename_parameters g M))(rn f(rn g W))(rn f(rn g R))(rn f(rn g n))(rn f(rn g old))(rn f(rn g raised))(rn f(rn g H))(rn f(rn g d))e(rn f new)(rn f(iterate 552(rn g v)))(rename_formula f(rename_formula g Z)));
 [lift more p conditions_rename|lift more q conditions_rename|lift more c model_rename|lift more s fact_rename|lift more r ArithmeticTypedSourcePackets.read_rename|exact parent|exact bd|exact(carry _ _ _ _ _ _ _ _ _ more cont)].
Qed.
Theorem at_price G P M W R n old raised d H v Z (mp:derives G(conditions P))(mm:derives G(conditions M))
 (mr:derives G(mod W R))(sh:derives G(op W R old raised))(rd:derives G(read P(Succ n)raised d H))
 (nn:derives G(Le n(iterate 1800 v)))(tt0:derives G(Le old(iterate 1800 v)))(dd:derives G(Le d(iterate 1800 v)))
 (bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(bn:derives G(Le(iterate 2352 v)(normal_bound M)))
 (go:result G M(iterate 2352 v)n old H Z):derives G Z.
Proof.
 eapply(from_read G P M W R n old raised d H(iterate 1800 v)Z mp mm mr sh rd nn tt0 dd);rewrite <-iterate_add;assumption.
Qed.
End ArithmeticFusedResidentParentRead.
Print Assumptions ArithmeticFusedResidentParentRead.at_price.
