(** Recover the predicate graph atoms behind ordinary functional EA claims.
    Outside the graph language a fixed closed formula keeps the logical
    macros well formed. Only checked axiom cases use this extension. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories EAInterpretation RelationalInterpretation
 FullNATInterpretation TheoryPropositionalSeeds.
From Pi1Reflection Require StandardPart.
Unset Implicit Arguments.

Definition equality_graph a b :=
  match a,b with
  | _, Fn0 0 => Rel1 0 a
  | Fn1 f x, _ => Rel2 (S f) x b
  | Fn2 f x y, _ => Rel3 f x y b
  | _,_ => Eq a b
  end.

Definition guarded_atom p :=
  if formula_wf TPred p then p else theory_false.

Fixpoint decode p :=
  match p with
  | Imp a b => Imp (decode a) (decode b)
  | Not a => Not (decode a)
  | All a => All (decode a)
  | Eq a b => guarded_atom (equality_graph a b)
  | a => guarded_atom a
  end.

Lemma atom_language p : formula_wf TPred (guarded_atom p) = true.
Proof. unfold guarded_atom; destruct (formula_wf TPred p) eqn:ok; auto. Qed.

Lemma language p : formula_wf TPred (decode p) = true.
Proof. induction p; cbn [decode formula_wf]; auto using atom_language; now rewrite IHp1, IHp2. Qed.

Lemma variables t : term_wf TPred t = true -> exists i, t = Var i.
Proof. destruct t; cbn; eauto; discriminate. Qed.

Theorem retract p : formula_wf TPred p = true -> decode (StandardPart.flat p) = p.
Proof.
  induction p as [a b|f a|f a b|f a b c|p ip q iq|p ip|p ip]; intro ok;
    cbn [formula_wf] in ok; repeat rewrite andb_true_iff in ok.
  - destruct ok as [aok bok]; destruct (variables _ aok) as [i ->], (variables _ bok) as [j ->]; reflexivity.
  - destruct ok as [fok aok]; destruct (variables _ aok) as [i ->]; destruct f; [reflexivity|discriminate].
  - destruct ok as [[fok aok] bok]; destruct (variables _ aok) as [i ->], (variables _ bok) as [j ->].
    destruct f as [|[|[|f]]]; try reflexivity; discriminate.
  - destruct ok as [[[fok aok] bok] cok]; destruct (variables _ aok) as [i ->],
      (variables _ bok) as [j ->], (variables _ cok) as [k ->].
    destruct f as [|[|f]]; try reflexivity; discriminate.
  - cbn [decode StandardPart.flat]; f_equal; tauto.
  - cbn [decode StandardPart.flat]; now rewrite ip.
  - cbn [decode StandardPart.flat]; now rewrite ip.
Qed.

Lemma atom_ren f p : guarded_atom (ren f p) = ren f (guarded_atom p).
Proof.
  unfold guarded_atom; rewrite formula_wf_ren; destruct (formula_wf TPred p); reflexivity.
Qed.
Lemma equality_ren f a b :
  equality_graph (ren_term f a) (ren_term f b) = ren f (equality_graph a b).
Proof. destruct a,b; try destruct n0; try destruct n; reflexivity. Qed.

Lemma decode_ren f p : decode (ren f p) = ren f (decode p).
Proof.
  revert f; induction p; intro f; cbn [decode ren]; try (f_equal; auto; fail).
  - rewrite equality_ren; apply atom_ren.
  - exact (atom_ren f (Rel1 n t)).
  - exact (atom_ren f (Rel2 n t t0)).
  - exact (atom_ren f (Rel3 n t t0 t1)).
Qed.

Definition image m p := full_nat_translation m (decode p).
Lemma image_language m p : formula_wf TH (image m p) = true.
Proof. apply full_nat_translation_language,language. Qed.
Lemma image_ren m f p : image m (ren f p) = ren f (image m p).
Proof. unfold image,full_nat_translation; rewrite decode_ren,translate_ren; auto using full_nat_interpretation_scoped. Qed.

Print Assumptions retract.
Print Assumptions image_ren.
