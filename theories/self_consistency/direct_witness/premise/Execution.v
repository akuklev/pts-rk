(** Pay the annotated fold from the ordinary finite computation, including
    failed checks. Each original child is constructed from its actual rule. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Graph.
From DirectBinder Require Import Shape.
From DirectPremise Require Import History.
Import Core CommonCodes Structural ListNotations.

Definition evidence (A:closed_term) := {u:closed_term | Typed ε u A}.
Definition both_rows j := (Run.certified j * evidence(at_row(quote j)))%type.
Lemma grounded r xs :
 Typed ε (replace (fun i=>values xs (Run.number i)) (compile_open(constructor r))) (result (values xs) r).
Proof.
 pose proof (typing_replace _ _ _ (open_rule r) 0 ε (fun i=>values xs (Run.number i))) as H.
 specialize (H ltac:(intro i; rewrite context_type; unfold cell_at;
   rewrite replace_lift_closed,lift_closed_zero;apply quote_typed)).
 destruct r; cbn [result antecedents Run.args seq schema arity earlier conclusion map List.app fold_right interpret] in *;
 repeat rewrite replace_arrow in H; unfold at_row,proof_at,Shape.G,Run.combine in *;
 repeat rewrite replace_application in H; repeat rewrite replace_lift_closed in H; exact H.
Qed.
(* Construct the typed arguments structurally, so extraction never has to
   choose a list index by eliminating existential membership in Prop. *)
Fixpoint put_args {X:Type} (xs:list X) (A:X->closed_term)
 (item:forall x,evidence(A x)) (B:closed_term) :
 evidence(fold_right Arrow B (map A xs)) -> evidence B.
Proof.
 destruct xs as [|x xs];intros [u U];[now exists u|].
 destruct (item x) as [t T]. apply (put_args _ xs A item B).
 exact (exist _ (app u t) (arrow_application _ _ _ _ _ U T)).
Defined.
Fixpoint child_args {F:tree->Type} (xs:list tree) ps (A:tree->closed_term)
 (item:forall j,F j->evidence(A j)) (B:closed_term) :
 proofs F xs ps -> evidence(fold_right Arrow B (map (fun p=>A(fill p xs)) ps)) -> evidence B.
Proof.
 destruct ps as [|p ps];intros pre [u U];[now exists u|].
 destruct pre as [ch rest],(item _ ch) as [t T]. apply (child_args _ xs ps A item B rest).
 exact (exist _ (app u t) (arrow_application _ _ _ _ _ U T)).
Defined.
Fixpoint plain xs ps : proofs both_rows xs ps -> proofs Run.certified xs ps.
Proof. destruct ps;[exact (fun _=>tt)|]. intros [[u _] tail];exact (u,plain xs ps tail). Defined.
Definition put r xs (arity_ok:length xs=arity(schema r))
 (pre:proofs both_rows xs (earlier(schema r))) : both_rows(fill(conclusion(schema r))xs).
Proof.
 split;[exact (Run.introduce r xs arity_ok (plain xs _ pre))|].
 pose proof (grounded r xs) as T.
 unfold result,antecedents in T. rewrite fill_quote in T.
 rewrite !fold_right_app in T.
 refine (child_args xs _ (fun j=>at_row(quote j)) (fun j c=>snd c) _ pre _).
 refine (child_args xs _ (fun j=>proof_at(quote j)) (fun j c=>fst c) _ pre _).
 refine (put_args (Run.args r) (fun i=>Shape.G(values xs i))
   (fun i=>exist (fun u=>Typed ε u (Shape.G(values xs i))) _ (Shape.provided(nth i xs tip))) _ (exist _ _ _)).
 destruct r; cbn [schema earlier map] in *; repeat rewrite fill_quote in T;exact T.
Defined.
Definition run_both := Graph.evaluate both_rows put.
Definition full p x := snd(run_both p x).
Print Assumptions grounded.
Print Assumptions full.
