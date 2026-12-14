(** Every standard pair has a specialization. The evaluator's last argument
    is furnished exactly when the specified checker run returns one. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerArithmetization.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Machine Graph Run Observation Retained.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Language Formula Evaluate Dictionary Unpack Literal Parse Classifier.
Import ListNotations Core CommonCodes Structural.
Definition image q := Graph.code (Evaluate.compiler (query q)).
Definition package t :=
 let s:=packed t in if equal (decode s) t then (decoder,board s) else (Id,t).
Lemma accurate t : run (fst(package t))(snd(package t))=t.
Proof. unfold package; destruct (equal (decode (packed t)) t) eqn:E; [cbn [fst snd];rewrite decoder_ok;apply equal_true,E|reflexivity]. Qed.
Definition classifier q := let p:=package(image q) in Classifier.K (Graph.code(fst p))(snd p).
Local Opaque package Evaluate.compiler Formula.query.
Lemma ranked q : Typed ε (classifier q)(𝓤 7).
Proof. exact (Classifier.sorted (Graph.code(fst(package(image q)))) (snd(package(image q)))). Qed.
Definition observed q p w := Run.proof_at (quote (claim (Evaluate.compiler(query q))(input p w)(num 1))).
Lemma arrow_sorted {n} (G:Ctx nat n) A B a b (a0:Typed G A (𝓤 a))(b0:Typed G B(𝓤 b)) :
 Typed G (Arrow A B)(𝓤 (Nat.max(S a)b)).
Proof. apply tPi;[exact a0|change (Typed (G & A) (shift B) (shift (𝓤 b)));apply weakening;exact b0]. Qed.
Lemma bottom_sorted : Typed ε Bottom (𝓤 1). Proof. Retained.check_term. Qed.
Lemma obs_rank q p w : Typed ε (observed q p w)(𝓤 4).
Proof. unfold observed,proof_at;rewrite lift_closed_zero;eapply arrow_application;[exact family_typed|apply quote_typed]. Qed.
Definition instance q p w : {h:Term nat 0 | Typed ε h
 (Arrow (observed q p w) (Arrow (classifier q) Bottom))}.
Proof.
 pose (e:=Evaluate.compiler(query q)). pose (pack:=package(image q)).
 pose (xs:=[code(fst pack);snd pack;code e;Dictionary.number p;Dictionary.number w;num p;num w;code Parse.parser;run Parse.parser(Dictionary.number p)]).
 pose proof (Classifier.ground xs) as T.
 destruct (evaluation (fst pack)(snd pack)) as [link L].
 change (Typed ε link (proof_at(quote(fork (code(fst pack))(fork (snd pack)(run(fst pack)(snd pack))))))) in L.
 assert (B:run (fst pack)(snd pack)=code e) by exact (accurate (image q)). rewrite B in L.
 pose proof (evaluation integer(Dictionary.number p)) as cp; rewrite integer_ok in cp; destruct cp as [pc P].
 pose proof (evaluation integer(Dictionary.number w)) as cw; rewrite integer_ok in cw; destruct cw as [wc W].
 pose proof (Shape.provided (Dictionary.number p)) as GP.
 pose proof (Shape.provided (Dictionary.number w)) as GW.
 destruct (evaluation Parse.parser(Dictionary.number p)) as [pr PR].
 pose proof (Shape.provided(run Parse.parser(Dictionary.number p))) as GS.
 unfold expected in T; cbn [fold_right] in T.
 pose proof (arrow_application _ _ _ _ _ T GP) as word.
 pose proof (arrow_application _ _ _ _ _ word GW) as bound_word.
 pose proof (arrow_application _ _ _ _ _ bound_word L) as dictionary.
 pose proof (arrow_application _ _ _ _ _ dictionary P) as proof_number.
 pose proof (arrow_application _ _ _ _ _ proof_number W) as bound_value.
 pose proof (arrow_application _ _ _ _ _ bound_value GS) as tree.
 pose proof (arrow_application _ _ _ _ _ tree PR) as got.
 eexists; eapply tConv;[exact got|eapply arrow_sorted;[apply obs_rank|eapply arrow_sorted;[apply ranked|exact bottom_sorted]]|].
 apply arrow_beta;[reflexivity|]. apply arrow_beta;[|reflexivity]. unfold classifier,Classifier.K,Classifier.Kusing.
 repeat (apply beta_app;[|apply Literal.agrees]);reflexivity.
Defined.
Definition certified_observation q p w (H:accepts (P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
 (Op.invoke q [E.Var 0])) p w=true) : {s:Term nat 0|Typed ε s (observed q p w)}.
Proof. pose proof (evaluation (Evaluate.compiler(query q))(input p w)) as D.
 rewrite Evaluate.published,H in D; exact D. Defined.
Definition attack q p w (H:accepts (P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
 (Op.invoke q [E.Var 0])) p w=true) : {h:Term nat 0|Typed ε h (Arrow(classifier q)Bottom)}.
Proof. destruct (instance q p w) as [f F]. destruct (certified_observation q p w H) as [x X].
 exists (app f x); exact (arrow_application _ _ _ _ _ F X). Defined.
Definition bottom_attack : forall p w, accepts Published.A p w=true ->
 {h:Term nat 0 | Typed ε h (Arrow (classifier Op.BottomQuery) Bottom)} := attack Op.BottomQuery.
Definition identity_attack := attack Op.ProofQuery identity_code (proj1_sig identity_trace)(proj2_sig identity_trace).
Print Assumptions ranked.
Print Assumptions instance.
Print Assumptions bottom_attack.
Print Assumptions identity_attack.
