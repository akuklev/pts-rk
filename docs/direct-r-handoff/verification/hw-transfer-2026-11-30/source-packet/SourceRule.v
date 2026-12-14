(** Package the rule without requiring the caller to supply its output checker.
    The children may have been saved in different original checkers. *)
From SubstitutionBinders Require Import Ops.
From SignedPacket Require Import Conversion.
From SignedPacket Require Packet Graft.
From RetainedCut Require Seed Cut.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticFiniteSetActions ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation U := (unary TSort).
Local Abbreviation rn := rename_term.
Local Opaque Seed.pad.
Local Definition act f (p : nat -> term) i := rn f (p i).

Lemma price_ren Q f : rn f (price Q) = price (rn f Q).
Proof. unfold price. now rewrite !Seed.pad_ren. Qed.
Lemma guards_ren R Q d D n t u A B g gv f :
  rename_formula f (guards R Q d D n t u A B g gv) =
    guards (rn f R) (rn f Q) (rn f d) (rn f D) (rn f n) (rn f t) (rn f u)
      (rn f A) (rn f B) (rn f g) (rn f gv).
Proof. unfold guards; cbn [ArithmeticClauseInvariant.formulas rename_formula]. now rewrite !fact_rename. Qed.
Lemma claims_ren d D t u A g p f :
  Packet.move f (claims d D t u A g p) =
  claims (rn f d) (rn f D) (rn f t) (rn f u) (rn f A) (rn f g) (act f p).
Proof. unfold Packet.move,claims; cbn [map fst snd].
  now rewrite ArithmeticTypedSourceApplicationRules.ej_rename, !ArithmeticTypedSourceTreeViews.tj_rename,
    ArithmeticArgumentPruning.unary_rename.
Qed.
Definition output d D t u A B g p q :=
  claims d D t u B g (result_codes d D t u A B g p q).
Lemma node_ren j r p q f :
  rn f (Graft.node j r p q) = Graft.node (rn f j) (rn f r) (rn f p) (rn f q).
Proof. unfold Graft.node, Expansion.Expansion.tree.
  rewrite !ArithmeticCallSyntax.pair_rename, ArithmeticTypedSourceApplicationRules.codes_rename; reflexivity.
Qed.
Lemma key_ren e d D t u A B g f :
  rn f (key e d D t u A B g) =
    key e (rn f d) (rn f D) (rn f t) (rn f u) (rn f A) (rn f B) (rn f g).
Proof. destruct e; unfold key;
  rewrite ArithmeticCallSyntax.pair_rename, ArithmeticTypedSourceApplicationRules.codes_rename; reflexivity.
Qed.
Lemma output_ren d D t u A B g p q f :
  Packet.move f (output d D t u A B g p q) =
    output (rn f d) (rn f D) (rn f t) (rn f u) (rn f A) (rn f B) (rn f g) (act f p) (act f q).
Proof. unfold output. rewrite claims_ren. unfold claims, act; cbn [result_codes].
  rewrite !node_ren, !key_ren, !ArithmeticTypedSourceTreeViews.tj_rename,
    !ArithmeticTypedSourceApplicationRules.ej_rename; reflexivity.
Qed.

Local Ltac bring mv h :=
  let H := fresh in pose proof (mv _ h) as H;
  rewrite ?Packet.rows_ren, ?claims_ren, ?guards_ren, ?model_rename in H;
  cbn [rename_term] in H; rewrite ?price_ren, ?ArithmeticArgumentPruning.unary_rename in H; exact H.

Lemma in_checker G Q R S d D n t u A B a g h gv p q
  (small : derives G (model Q R (Succ Q)))
  (large : derives G (model (price Q) S (Succ (price Q))))
  (site : derives G (guards R Q d D n t u A B g gv))
  (terms : derives G (Packet.rows R Q (claims d D t u A a p)))
  (types : derives G (Packet.rows R Q (claims d D A B (U g) h q))) :
  derives G (Packet.rows S (price Q) (output d D t u A B g p q)).
Proof.
  eapply (Cut.open_model G (Seed.pad Q)); intros J f T mv mid.
  rewrite Seed.pad_ren in mid. rewrite Packet.rows_ren, output_ren, price_ren.
  eapply (assemble J (rn f Q) (rn f R) T (rn f S) _ _ (rn f n) _ _ _ _
    (rn f a) _ (rn f h) (rn f gv)); [bring mv small|exact mid|bring mv large|
      bring mv site|bring mv terms|bring mv types].
Qed.

Theorem checker_price G Q : derives G (Le (price Q) (iterate 28 Q)).
Proof.
  unfold price. eapply transitive; [apply Seed.ceiling|].
  change 28 with (14+14). rewrite iterate_add. apply monotone, Seed.ceiling.
Qed.

Theorem storage_price G Q : derives G (Le (Packet.capacity (price Q)) (iterate 34 Q)).
Proof.
  pose (w := price Q).
  pose proof (expression_bound (Packet.capacity (Var 0)) G (fun _ => w) w (fun _ => reflexive G w)) as cap.
  change (derives G (Le (Packet.capacity w) (iterate 6 w))) in cap.
  eapply transitive; [exact cap|]. change 34 with (6+28). rewrite iterate_add.
  apply monotone, checker_price.
Qed.

Theorem source_rule G Q R V W d D n t u A B a g h gv p q
  (source_model : derives G (model Q R (Succ Q)))
  (site : derives G (guards R Q d D n t u A B g gv))
  (first_fits : derives G (Le V Q)) (second_fits : derives G (Le W Q))
  (first_child : derives G (Packet.saved V (claims d D t u A a p)))
  (second_child : derives G (Packet.saved W (claims d D A B (U g) h q))) :
  derives G (And (Le (Packet.capacity (price Q)) (iterate 34 Q))
    (Packet.saved (price Q) (output d D t u A B g p q))).
Proof.
  pose (terms := Packet.read_packet _ _ _ _ _ first_fits source_model first_child).
  pose (types := Packet.read_packet _ _ _ _ _ second_fits source_model second_child).
  apply and_intro; [apply storage_price|]. apply Packet.save; intros J f S mv large.
  rewrite price_ren in large. rewrite price_ren, output_ren.
  eapply (in_checker J (rn f Q) (rn f R) S _ _ (rn f n) _ _ _ _ (rn f a) _ (rn f h) (rn f gv));
    [bring mv source_model|exact large|bring mv site|bring mv terms|bring mv types].
Qed.

Definition inference Q R V W d D n t u A B a g h gv p q :=
  Imp (ArithmeticClauseInvariant.formulas
    [model Q R (Succ Q); guards R Q d D n t u A B g gv; Le V Q; Le W Q;
     Packet.saved V (claims d D t u A a p); Packet.saved W (claims d D A B (U g) h q)])
    (And (Le (Packet.capacity (price Q)) (iterate 34 Q))
      (Packet.saved (price Q) (output d D t u A B g p q))).

Theorem deduction Q R V W d D n t u A B a g h gv p q :
  derives [] (inference Q R V W d D n t u A B a g h gv p q).
Proof.
  unfold inference. apply imp_intro.
  match goal with |- derives (?H :: ?C) _ => pose (inputs := here C H) end.
  eapply (source_rule _ Q R V W d D n t u A B a g h gv p q);
    [slot 0 inputs|slot 1 inputs|slot 2 inputs|slot 3 inputs|slot 4 inputs|slot 5 inputs].
Qed.

Theorem inference_bounded Q R V W d D n t u A B a g h gv p q :
  bounded (inference Q R V W d D n t u A B a g h gv p q).
Proof.
  unfold inference,guards; cbn [ArithmeticClauseInvariant.formulas].
  repeat first [apply Packet.saved_bounded|apply ArithmeticHornModelSubstitution.original_model_bounded|
    apply fact_bounded|apply bounded_eq|apply bounded_le|apply bounded_and|apply bounded_imp].
Qed.

(** The two original equality codes are exactly the two strict children of
    the new tag-15 code. Generated typing witnesses never become recursive inputs. *)
Theorem proper_children G d D t u A B g p q :
  let c := result_codes d D t u A B g p q 0 in
  derives G (And (Le (Succ (p 0)) c) (Le (Succ (q 0)) c)).
Proof.
  cbv zeta. unfold result_codes, Graft.node, Expansion.Expansion.tree; cbn [codes].
  apply and_intro.
  all: do 2 (eapply transitive; [|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
  - apply ArithmeticPairDeductions.left_bound.
  - eapply transitive; [apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Print Assumptions checker_price.
Print Assumptions storage_price.
Print Assumptions proper_children.
Print Assumptions source_rule.
Print Assumptions deduction.
Print Assumptions inference_bounded.
