(** An accepted dependent application whose operator is converted by
    product congruence. Its family really uses the changed variable. *)
From Stdlib Require Import Lists.List Bool.Bool Logic.ConstructiveEpsilon.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker ElementaryArithmeticSyntax.
From DirectWitness Require Import Observation.
Module O := Observation.Source.
Local Abbreviation U := (𝓤 0).
Fixpoint domain {m} height : Term nat m := match height with
 |0=>U|S h=>app(lam U(var fzero))(domain h) end.
Lemma rename_domain {m n} (f:Fin m->Fin n) h : rename f (domain h)=domain h.
Proof. induction h;cbn;congruence. Qed.
Definition under {m} {D:Ctx nat m}(d:O.wf D) := O.wf_extend D U 0 (O.typ_sort D 0 d).
Definition identity {m} {D:Ctx nat m}(d:O.wf D) :=
 O.typ_lambda D U U (var fzero) 0 0 (O.typ_sort D 0 d)(O.typ_sort _ 0(under d))
 (O.typ_variable _ fzero(under d)).
Fixpoint formation {m} {D:Ctx nat m} (d:O.wf D) h : O.typ D (domain h) U :=
 match h with 0=>O.typ_sort D 0 d|S k=>O.typ_application D U U (lam U(var fzero))(domain k)
 (identity d)(formation d k) end.
Fixpoint equation {m} {D:Ctx nat m}(d:O.wf D) h : O.equal D (domain h) U U :=
 match h with 0=>O.equal_reflexive _ _ _ (O.typ_sort D 0 d)|S k=>
 O.equal_transitive D (domain(S k))(domain k) U U
 (O.equal_beta D U U (var fzero)(domain k) 0 0 (O.typ_sort D 0 d)
 (O.typ_sort _ 0(under d))(O.typ_variable _ fzero(under d))(formation d k))
 (equation d k) end.
Definition old_binder {m} {D:Ctx nat m}(d:O.wf D) h := O.wf_extend D (domain h) 0 (formation d h).
Definition body {m} {D:Ctx nat m}(d:O.wf D) h : O.typ(D & domain h)(var fzero) U.
Proof.
 pose proof(O.typ_variable _ fzero(old_binder d h)) as V.
 change(O.typ(D & domain h)(var fzero)(shift(domain h))) in V.
 unfold shift in V;rewrite rename_domain in V.
 exact(O.typ_conversion _ (var fzero)(domain h) U 0 V(equation(old_binder d h)h)).
Defined.
Definition product {m} h : Term nat m := Π (domain h)(var fzero).
Definition context h := ε & @product 0 h.
Definition valid h : O.wf(context h) :=
 O.wf_extend ε (product h) 1 (O.typ_product ε (domain h)(var fzero) 0 0
 (formation O.wf_empty h)(body O.wf_empty h)).
Definition congruence h : O.equal(context h)(product h)(product 0)(𝓤 1) :=
 O.equal_product (context h)(domain h) U (var fzero)(var fzero) 0 0 (equation(valid h)h)
 (O.equal_reflexive _ _ _ (body(valid h)h)).
Definition converted h : O.typ(context h)(var fzero)(product 0).
Proof.
 pose proof(O.typ_variable _ fzero(valid h)) as V.
 change(O.typ(context h)(var fzero)(Π (rename fsucc (domain h))(var fzero))) in V.
 rewrite rename_domain in V;exact(O.typ_conversion _ _ (product h)(product 0) 1 V(congruence h)).
Defined.
Definition source h j : O.typ(context h)(app(var fzero)(𝓤 j))(𝓤 j) :=
 O.typ_application (context h) U (var fzero)(var fzero)(𝓤 j)(converted h)(O.typ_sort _ j(valid h)).
Definition witness h j : {w | accepts Published.ProofTrace (Check.quote(source h j))w=true}.
Proof.
 apply constructive_indefinite_ground_description_nat;[intro;decide equality|].
 destruct(proj2(Published.proof_trace_exact(ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.extend
 (Check.quote(source h j))(fun _=>0)))(Check.quoted_proof_checked _ _ _ _ (source h j))) as [w ok].
 exists w;apply exact_eval;exact ok.
Defined.
Print Assumptions congruence.
Print Assumptions source.
Print Assumptions witness.
