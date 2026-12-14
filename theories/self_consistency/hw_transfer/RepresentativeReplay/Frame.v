(** One H binder introduces the two coordinates of the new representative.
    A selected segment's capacity is weakened at each R binder. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module L := Uniform.Language.
Record site := Site {
 arity : nat; carrier : Carrier.carrier arity; context : list (formula arity);
 valuation : nat -> term arity; fresh : nat; representatives : nat -> Language.coordinate
}.
Definition conclusion s p := Language.read (carrier s) (valuation s)
 (Language.translate (fresh s) (representatives s) p).
Definition proves s p := derives (context s) (conclusion s p).
Definition descend s :=
 let i := fresh s in let code := L.V i in let level := L.V (S i) in
 let c := Carrier.lift (Carrier.lift (carrier s)) in
 let e := L.up (L.up (valuation s) i) (S i) in
 Site _ c (Language.read c e (Language.accepts code level) ::
    map (frename fsucc) (map (frename fsucc) (context s)))
    e (S (S i)) (Language.push (code,level) (representatives s)).
Lemma gen s p : proves (descend s) p -> proves s (H.All p).
Proof. intro h;apply universal_intro,universal_intro,implication_intro;exact h. Qed.
Lemma mp s p q : proves s (H.Imp p q) -> proves s p -> proves s q.
Proof. exact (implication_elim _ _ _ _). Qed.
Definition root {n} (c:Carrier.carrier n) (G:list(formula n)) :=
 Site n c G L.empty 0 Language.origin.
Print Assumptions gen.
