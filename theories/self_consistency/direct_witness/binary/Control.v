(** Link the positive specialization, binary decoding and second application
    at one and the same original proof number. *)
From Stdlib Require Import Logic.ConstructiveEpsilon.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Observation.
From DirectBinder Require Import Source Cursor Shape.
From DirectBinary Require Import Language Dictionary Parse Evaluate Standard Second Reuse.
Import CommonCodes Core Structural.
Theorem source_at_success bottom p w : accepts (Source.query bottom) p w=true ->
 exists c, BC.decode p=Some c /\ Second.Ck.check c=true /\
 run Parse.parser (Dictionary.number p)=Cursor.raw c.
Proof. intro ok;destruct(Source.accepted_source _ _ _ ok) as [c [p0 h]].
 exists c;repeat split;auto using parse_selected. Qed.
Definition witness j : {w|accepts Published.ProofTrace (Check.quote(Second.before j)) w=true}.
Proof. apply constructive_indefinite_ground_description_nat;
 [intro w;apply Bool.bool_dec|apply Second.positive]. Defined.
Definition attack j := Standard.attack Op.ProofQuery (Check.quote(Second.before j))
 (proj1_sig(witness j))(proj2_sig(witness j)).
Definition written j := let t:=Reuse.actual j in app(app Reuse.build (Run.quote t))(Shape.provide t).
Lemma writes j : Typed ε (written j) Run.cell.
Proof.
 unfold written. set (t:=Reuse.actual j). pose proof (tApp Reuse.typed (Run.quote_typed t)) as H.
 unfold Cursor.reader_type in H;rewrite subst_arrow in H. eapply arrow_application;
 [exact H|apply Shape.provided].
Qed.
Definition standard_pair p w := Standard.instance Op.BottomQuery p w.
Theorem use_bottom p w (H:accepts Published.A p w=true) t :
 Typed ε t (Standard.classifier Op.BottomQuery) ->
 Typed ε (app(proj1_sig(Standard.bottom_attack p w H))t) Bottom.
Proof. apply arrow_application;apply proj2_sig. Qed.
Print Assumptions source_at_success.
Print Assumptions attack.
Print Assumptions writes.
Print Assumptions use_bottom.
