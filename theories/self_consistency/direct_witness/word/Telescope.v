(** Inhabit all eight premises of the existing binary classifier at the
    selected word and parsed source. Keep their order and the actual
    dictionary, integer, parser and final checker indices. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Machine Run Graph Observation.
From DirectBinder Require Import Shape Cursor.
From DirectBinary Require Import Dictionary Unpack Literal Parse Language Formula Evaluate Classifier Standard Second Control.
From DirectWord Require Import Alias.
Import ListNotations Core CommonCodes Structural.

Definition registers q p w word source :=
 let packed := Standard.package (Standard.image q) in
 [code(fst packed);snd packed;Standard.image q;word;Dictionary.number w;
  num p;num w;code Parse.parser;source].

Definition domains (xs : list tree) :=
 let at_slot := Run.values xs in
 [Shape.G (at_slot 3); Shape.G (at_slot 4);
  Classifier.row (at_slot 0) (at_slot 1) (at_slot 2);
  Classifier.row (lift_closed integer_code) (at_slot 3) (at_slot 5);
  Classifier.row (lift_closed integer_code) (at_slot 4) (at_slot 6);
  Shape.G (at_slot 8);
  Classifier.row (at_slot 7) (at_slot 3) (at_slot 8);
  Classifier.row (at_slot 2) (Run.combine (at_slot 6) (Run.combine (at_slot 5) (lift_closed Run.empty)))
   (lift_closed (Run.quote (num 1)))].

Fixpoint witnesses (ds:list (Term nat 0)) : Type := match ds with
 | [] => unit
 | d::rest => ({x:Term nat 0 | Typed ε x d} * witnesses rest)%type
 end.

Local Opaque Standard.package Evaluate.compiler Formula.query.
Definition fill q p w word source
 (number_read:run integer word=num p) (source_read:run Parse.parser word=source)
 (accepted:accepts (P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
      (Op.invoke q [E.Var 0])) p w=true) :
 witnesses (domains (registers q p w word source)).
Proof.
 pose proof (evaluation (fst(Standard.package(Standard.image q)))
                        (snd(Standard.package(Standard.image q)))) as D.
 unfold claim in D. rewrite Standard.accurate in D.
 pose proof (evaluation integer word) as I. rewrite number_read in I.
 pose proof (evaluation integer (Dictionary.number w)) as J. rewrite integer_ok in J.
 pose proof (evaluation Parse.parser word) as S. rewrite source_read in S.
 refine (pair (exist (fun t=>Typed ε t _) (Shape.provide word) (Shape.provided word)) _).
 refine (pair (exist (fun t=>Typed ε t _) (Shape.provide (Dictionary.number w)) (Shape.provided (Dictionary.number w))) _).
 refine (pair D _). refine (pair I _). refine (pair J _).
 refine (pair (exist (fun t=>Typed ε t _) (Shape.provide source) (Shape.provided source)) _).
 refine (pair S _). refine (pair _ tt).
 exact (Standard.certified_observation q p w accepted).
Defined.

Fixpoint supply (ds:list(Term nat 0)) (target f:Term nat 0)
 (F:Typed ε f (fold_right Arrow target ds)) (args:witnesses ds) :
 {t:Term nat 0|Typed ε t target}.
Proof.
 destruct ds as [|d rest]; [exact (exist _ f F)|].
 destruct args as [[x X] tail].
 exact (supply rest target (app f x) (arrow_application _ _ _ _ _ F X) tail).
Defined.

Definition consume q p w word source (bank:witnesses(domains(registers q p w word source))) :
 {t:Term nat 0 | Typed ε t (Arrow (Standard.classifier q) Bottom)}.
Proof.
 pose (xs:=registers q p w word source).
 pose proof (Classifier.ground xs) as T.
 change (Typed ε (Classifier.specialize xs)
   (fold_right Arrow (Arrow (Classifier.Kusing (Run.values xs 0)(Run.values xs 1)(Run.values xs 7))
     (lift_closed Bottom)) (domains xs))) in T.
 destruct (supply _ _ _ T bank) as [t H]. exists t.
 eapply tConv;[exact H|eapply Standard.arrow_sorted;[apply Standard.ranked|exact Standard.bottom_sorted]|].
 apply arrow_beta;[|reflexivity]. unfold Standard.classifier,Classifier.K,Classifier.Kusing.
 repeat (apply beta_app;[|apply Literal.agrees]);reflexivity.
Defined.

Definition at_empty q p w (H:accepts (P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
      (Op.invoke q [E.Var 0])) p w=true) :=
 fill q p w (singleton p) tip (integer_singleton p) (parser_singleton p) H.

Definition actual_application j :=
 at_empty Op.ProofQuery (Check.quote (Second.before j)) (proj1_sig (Control.witness j))
 (proj2_sig (Control.witness j)).

Theorem no_uniform_alignment :
 ~ (forall p w word source,
  witnesses (domains (registers Op.ProofQuery p w word source)) ->
  forall c, Parse.BC.decode p=Some c -> source=Cursor.raw c).
Proof.
 intro good. set (p:=Check.quote (Second.before 3)). set (w:=proj1_sig (Control.witness 3)).
 pose proof (good p w (singleton p) tip (actual_application 3)
  (Second.source 3) (Parse.BC.roundtrip (Second.source 3))) as H.
 exact (empty_is_no_source _ (eq_sym H)).
Qed.

Print Assumptions fill.
Print Assumptions consume.
Print Assumptions actual_application.
Print Assumptions no_uniform_alignment.
