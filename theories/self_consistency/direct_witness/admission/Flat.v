(** The actual published classifier has a lower bound computable without
    constructing its expanded program. Follow a single formula branch. *)
From Stdlib Require Import Lists.List NArith Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
From DirectWitness Require Import Observation Machine Graph Run Reading.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.

Fixpoint binders (path:list bool) (F:pformula) :=
 match path with
 | [] => 0%nat
 | b::rest => match F with
   | PAll _ A | PEx _ A => S (binders rest A)
   | PAnd A B | POr A B | PImp A B => binders rest (if b then B else A)
   | _ => 0%nat end
 end.
(* Right to the final query row, then to the bound on its digit. Follow
   the left operand of each addition into the numeral in the pair code. *)
Definition query_path := [false;false;false;true; false;true;
 false;false;false; true;true;true] ++ repeat false 100.
Lemma query_binders : binders query_path Observation.Published.A = 46%nat.
Proof. reflexivity. Qed.

Local Open Scope N_scope.
Fixpoint copies k : N := match k with O=>1 | S n=>let a:=copies n in a+a end.
Fixpoint instructions p : N := match p with
 | Both a b | Then a b | Loop a b => 1+(instructions a+instructions b)
 | _ => 1 end.
Lemma nonempty p : 1 <= instructions p.
Proof. destruct p; cbn [instructions]; lia. Qed.
Lemma scan_duplicates lim p : instructions p+instructions p <= instructions (scanp lim p).
Proof. cbn [scanp loop inv times andp nonzero plus instructions]. lia. Qed.
Lemma inverse_contains p : instructions p <= instructions (inv p).
Proof. cbn [inv loop instructions]. lia. Qed.
Lemma binary_contains F G : forall b op,
 In op [PAnd;POr;PImp] ->
 instructions (compile (if b:bool then G else F)) <= instructions (compile (op F G)).
Proof.
 intros [] op [<-|[<-|[<-|[]]]];
 cbn [compile inv andp times plus prev param nonzero loop instructions]; lia.
Qed.
Theorem compiled_path path : forall F, copies (binders path F) <= instructions (compile F).
Proof.
 induction path as [|b path IH]; intros F; [apply nonempty|].
 destruct F; cbn [binders copies]; try apply nonempty.
 - eapply N.le_trans; [apply IH|apply binary_contains; cbn; auto].
 - eapply N.le_trans; [apply IH|apply binary_contains; cbn; auto].
 - eapply N.le_trans; [apply IH|apply binary_contains; cbn; auto].
 - eapply N.le_trans; [apply N.add_le_mono; apply IH|apply scan_duplicates].
 - eapply N.le_trans; [|apply inverse_contains].
   eapply N.le_trans; [|apply scan_duplicates].
   apply N.add_le_mono; (eapply N.le_trans; [apply IH|apply inverse_contains]).
Qed.

Fixpoint cells t : N := match t with tip=>1 | fork a b=>1+(cells a+cells b) end.
Lemma encoded_program p : instructions p <= cells (Graph.code p).
Proof. induction p; cbn [instructions Graph.code Graph.instruction cells]; lia. Qed.
Fixpoint nodes {n} (t:Term nat n) : N := match t with
 | Π a b | lam a b => 1+(nodes a+nodes b)
 | app a b => 1+(nodes a+nodes b) | _=>1 end.
Lemma nodes_positive {n} (t:Term nat n) : 1 <= nodes t.
Proof. destruct t; cbn [nodes]; lia. Qed.
Lemma quoted_tree t : cells t <= nodes (Run.quote t).
Proof. induction t; cbn [cells Run.quote Run.combine nodes]; [apply nodes_positive|lia]. Qed.
Lemma parameter_size {n} (q g r:Term nat n) : nodes q <= nodes (Reading.Kusing q g r).
Proof. unfold Reading.Kusing. cbn [nodes]. lia. Qed.
Theorem classifier_nodes : 70368744177664 <= nodes Reading.direct_classifier.
Proof.
 pose proof (compiled_path query_path Observation.Published.A) as P.
 rewrite query_binders in P. change (70368744177664 <= instructions (compile Observation.Published.A)) in P.
 eapply N.le_trans; [exact P|].
 eapply N.le_trans; [apply encoded_program|].
 eapply N.le_trans; [apply quoted_tree|].
 apply parameter_size.
Qed.
Print Assumptions query_binders.
Print Assumptions compiled_path.
Print Assumptions classifier_nodes.
