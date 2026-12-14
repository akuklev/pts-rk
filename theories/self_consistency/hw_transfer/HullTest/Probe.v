(** Independent W2 classifier, with the original de Bruijn binders and
    negative connectives expanded. The quantified object is #1 under Good. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRCheck.
From HRealization Require HInterpretWFDomain.
From ClassifierTest Require Observation.
From HullTest Require Endpoint.
Import CommonCodes.
Module D := HInterpretWFDomain.WFDomain.

Definition literal_W2 : Term nat 0 :=
  Π D.domain (Π (app (lift_closed D.good) (var fzero))
    (let x : Term nat 2 := var (fsucc fzero) in
     let empty : Term nat 2 := lift_closed D.empty in
     let t := app (lift_closed D.singleton) empty in
     let contains := app (app (lift_closed Observation.containment) x) t in
     let equals := app (lift_closed Observation.equality) x in
     let bot : Term nat 2 := Π (𝓤 0) (var fzero) in
     let hull := Arrow (Arrow (app equals t) bot)
                   (Arrow (Arrow (app equals empty) bot) bot) in
     Arrow (Arrow (Arrow contains hull) (Arrow (Arrow hull contains) bot)) bot)).

Theorem witness_at_W2 : @Typing.typ nat Ranks.RankSorts 0 ε Endpoint.witness literal_W2.
Proof. RkCheck.certify_with 256. Qed.

Print Assumptions witness_at_W2.
