(** Keep the published arithmetic program and the rank-seven target shape.
    The two reader programs perform the same total word normalization. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Machine Run Graph Observation.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Language Formula Evaluate Dictionary Literal Parse Classifier Standard.
From DirectWord Require Import Normalize Interface.
Import ListNotations Core CommonCodes Structural.

Definition classifier q :=
 let book:=Standard.package (Standard.image q) in
 Interface.target (code(fst book)) (snd book) (code read_source) (code read_number).
Local Opaque Standard.package Evaluate.compiler Formula.query.
Theorem ranked q : Typed ε (classifier q) (𝓤 7).
Proof. exact (Interface.ranked (code(fst(Standard.package(Standard.image q))))
 (snd(Standard.package(Standard.image q))) (code read_source) (code read_number)). Qed.

Definition registers q p w pw ww src :=
 let book:=Standard.package(Standard.image q) in
 [code(fst book); snd book; Standard.image q; pw; ww; num p;num w;
  code read_source;src;code read_number].

Definition instance_on q p w pw ww src
 (p_read:run read_number pw=num p) (w_read:run read_number ww=num w)
 (s_read:run read_source pw=src) :
 {h:Term nat 0 | Typed ε h
   (Arrow (Standard.observed q p w) (Arrow (classifier q) Bottom))}.
Proof.
 pose (xs:=registers q p w pw ww src).
 pose proof (Interface.ground xs) as T.
 pose proof (evaluation (fst(Standard.package(Standard.image q))) (snd(Standard.package(Standard.image q)))) as D.
 unfold claim in D;rewrite Standard.accurate in D;destruct D as [link L].
 pose proof (evaluation read_number pw) as P;rewrite p_read in P;destruct P as [ip P].
 pose proof (evaluation read_number ww) as W;rewrite w_read in W;destruct W as [iw W].
 pose proof (evaluation read_source pw) as S;rewrite s_read in S;destruct S as [parsed S].
 unfold Interface.expected,Interface.types in T;cbn [fold_right] in T.
 pose proof (arrow_application _ _ _ _ _ T (Shape.provided pw)) as t1.
 pose proof (arrow_application _ _ _ _ _ t1 (Shape.provided ww)) as t2.
 pose proof (arrow_application _ _ _ _ _ t2 L) as t3.
 pose proof (arrow_application _ _ _ _ _ t3 P) as t4.
 pose proof (arrow_application _ _ _ _ _ t4 W) as t5.
 pose proof (arrow_application _ _ _ _ _ t5 (Shape.provided src)) as t6.
 pose proof (arrow_application _ _ _ _ _ t6 S) as t7.
 eexists;eapply tConv;[exact t7|eapply Standard.arrow_sorted;[apply Standard.obs_rank|
 eapply Standard.arrow_sorted;[apply ranked|exact Standard.bottom_sorted]]|].
 apply arrow_beta;[reflexivity|]. apply arrow_beta;[|reflexivity].
 unfold classifier,Interface.target,Interface.use_at.
 repeat (apply beta_app;[|apply Literal.agrees]);reflexivity.
Defined.

Definition instance q p w := instance_on q p w (Dictionary.number p) (Dictionary.number w)
 (run Parse.parser (Dictionary.number p)) (standard_number p)(standard_number w)(standard_source p).
Definition attack q p w (accepted:accepts (P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
      (Op.invoke q [E.Var 0])) p w=true) : {u:Term nat 0|Typed ε u (Arrow (classifier q) Bottom)}.
Proof. destruct (instance q p w) as [f F], (Standard.certified_observation q p w accepted) as [a A].
 exists (app f a);eapply arrow_application;eassumption. Defined.
Definition bottom_attack : forall p w, accepts Published.A p w=true ->
 {u:Term nat 0|Typed ε u (Arrow (classifier Op.BottomQuery) Bottom)} := attack Op.BottomQuery.
Theorem use_bottom p w H t : Typed ε t (classifier Op.BottomQuery) ->
 Typed ε (app (proj1_sig(bottom_attack p w H)) t) Bottom.
Proof. intro T;exact (arrow_application _ _ _ _ _ (proj2_sig(bottom_attack p w H)) T). Qed.
Print Assumptions ranked.
Print Assumptions instance.
Print Assumptions bottom_attack.
Print Assumptions use_bottom.
