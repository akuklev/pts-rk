(** Count the exact input bytes compositionally. Neither compiler needs
    to materialize a quoted instruction tree for this measurement. *)
From Stdlib Require Import NArith Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
From DirectWitness Require Import Machine Graph Run Reading Observation.
From DirectAdmission Require Import Flat Compact.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Local Open Scope N_scope.

Fixpoint digits fuel (rank:nat) := match fuel,rank with
 | S f,S r => 1+digits f (Nat.div r 255) | _,_ => 0 end.
Fixpoint bytes {n} (t:Term nat n) : N := match t with
 | 𝓤 r => 2+digits r r | var _=>5
 | Π a b | lam a b => 1+(bytes a+bytes b) | app a b => 1+(bytes a+bytes b) end.
Lemma tags_fit {n} (t:Term nat n) : Flat.nodes t <= bytes t.
Proof. induction t; cbn [Flat.nodes bytes]; lia. Qed.

Fixpoint forks t : N := match t with tip=>0 | fork a b=>1+forks a+forks b end.
Fixpoint weight p : N := match p with
 | Id=>1 | Nil=>2 | Head=>3 | Tail=>4
 | Both a b => 6+weight a+weight b | Then a b => 7+weight a+weight b
 | Loop a b => 8+weight a+weight b end.
Lemma code_weight p : forks (code p) = weight p.
Proof. induction p; cbn [code instruction forks weight num]; lia. Qed.
Definition empty_bytes := bytes Run.empty.
Definition fork_bytes := 2+bytes (@Interpretation_of_R.DirectRCommonCodes.CommonCodes.lift_closed 0 Run.node_term)+empty_bytes.
Lemma quote_bytes t : bytes (quote t) = empty_bytes + fork_bytes * forks t.
Proof.
 induction t; cbn [forks quote Run.combine bytes]; [unfold empty_bytes; ring|].
 rewrite IHt1,IHt2. unfold fork_bytes; ring.
Qed.

Definition neg_cost x := x+(weight (inv Id)-1).
Definition and_cost x y := x+y+(weight (andp Id Id)-2).
Definition scan_cost (small:bool) l x :=
 if small then l+x+(weight (scan1 Id Id)-2)
 else l+(x+x)+(weight (scanp Id Id)-3).
Local Ltac expand_cost :=
 cbv beta iota zeta delta [neg_cost and_cost scan_cost scan1 step scanp inv
   loop one succ andp nonzero times plus prev param weight]; lia.
Lemma neg_cost_ok p : weight (inv p)=neg_cost (weight p).
Proof. expand_cost. Qed.
Lemma and_cost_ok p q : weight (andp p q)=and_cost (weight p) (weight q).
Proof. expand_cost. Qed.
Lemma scan_cost_ok (small:bool) p q : weight ((if small then scan1 else scanp) p q)=
 scan_cost small (weight p) (weight q).
Proof. destruct small; expand_cost. Qed.

Definition slot_cost i := 3+11*N.of_nat i.
Lemma slot_cost_ok i : weight (slot i)=slot_cost i.
Proof. induction i; cbn [slot weight]; unfold slot_cost in *; lia. Qed.

Fixpoint cost (small:bool) F : N := match F with
 | Atom a=>weight (atom_prog a) | PBot=>2
 | PAnd a b=>and_cost (cost small a) (cost small b)
 | POr a b=>neg_cost (and_cost (neg_cost (cost small a)) (neg_cost (cost small b)))
 | PImp a b=>neg_cost (and_cost (cost small a) (neg_cost (cost small b)))
 | PAll i a=>scan_cost small (slot_cost i) (cost small a)
 | PEx i a=>neg_cost (scan_cost small (slot_cost i) (neg_cost (cost small a)))
 end.
Definition program_for (small:bool) := if small then Compact.compiler else Machine.compile.
Lemma cost_exact small F : weight (program_for small F)=cost small F.
Proof.
 destruct small; unfold program_for; induction F;
 cbn [cost Compact.compiler Machine.compile]; rewrite ?neg_cost_ok,?and_cost_ok,?neg_cost_ok;
 try (rewrite (scan_cost_ok true)); try (rewrite (scan_cost_ok false));
 rewrite ?neg_cost_ok,?slot_cost_ok,?IHF,?IHF1,?IHF2; reflexivity.
Qed.
Definition K small F := Kusing (quote (code (program_for small F))) (quote (code canonical)) (quote (code window)).
Definition fixed_bytes := 3+bytes (@Interpretation_of_R.DirectRCommonCodes.CommonCodes.lift_closed 0 classifier)
 +bytes (quote (code canonical))+bytes (quote (code window)).
Definition length small F := fixed_bytes+empty_bytes+fork_bytes*cost small F.
Theorem length_exact small F : bytes (K small F)=length small F.
Proof. unfold K,Kusing,length,fixed_bytes. cbn [bytes].
 rewrite (quote_bytes (code (program_for small F))),code_weight,cost_exact. ring.
Qed.
Theorem flat_limit : 70368744177664 <= bytes Reading.direct_classifier.
Proof. eapply N.le_trans; [apply Flat.classifier_nodes|apply tags_fit]. Qed.
Print Assumptions length_exact.
Print Assumptions flat_limit.
