(** Recover finite replay data in Type from a signed source equality. The
    bound counts parallel steps. It imposes no normal-form requirement. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateConversionBounds
 CertificateParallelTraces CertificateEqualityOperations ExplicitJudgments.
From DirectCounted Require Import Binder Diagonal.
Import ListNotations.
Module N := NativeProofCodes.NativeProofCodes.
Module P := CertificateParallelTraces.CertificateParallelTraces.
Module C := CertificateConversionBounds.CertificateConversionBounds.
Module E := CertificateEqualityOperations.CertificateEqualityOperations.

Definition pairs {A B D} (f:A->B->D) (xs:list A) (ys:list B) :=
 flat_map (fun x=>map (f x) ys) xs.
Lemma in_pairs {A B D} (f:A->B->D) xs ys x y :
 In x xs -> In y ys -> In (f x y) (pairs f xs ys).
Proof. intros H K;apply in_flat_map;exists x;split;auto using in_map. Qed.

Fixpoint instructions {n} (t:Term nat n) : list(P.instruction n) :=
 P.Stay t :: match t with
 |Π A B=>pairs P.Product (instructions A)(instructions B)
 |lam A b=>pairs P.Lambda (instructions A)(instructions b)
 |app f u=>pairs P.Application (instructions f)(instructions u) ++
   match f with lam A b => pairs (P.Beta A)(instructions b)(instructions u) | _=>[] end
 |_=>[] end.
Lemma covers_instruction {n} (p:P.instruction n) : In p (instructions(P.source p)).
Proof.
 induction p; [destruct t;left;reflexivity|..];
 cbn [P.source instructions];right;try apply in_app_iff;
 auto using in_pairs.
Qed.

Fixpoint scripts {n} k (t:Term nat n) : list(list(P.instruction n)) :=
 match k with
 |0=>[[]]
 |S j=>flat_map(fun p=>map(cons p)(scripts j (P.target p)))(instructions t)
 end.
Lemma covers_script {n} (ps:list(P.instruction n)) t z :
 P.run ps t=Some z -> In ps (scripts(length ps)t).
Proof.
 revert t;induction ps as [|p ps IH];intros t good;[left;reflexivity|].
 cbn [P.run] in good. destruct(N.term_eqb t(P.source p))eqn:same;[|discriminate].
 apply N.term_eqb_correct in same;subst t;apply in_flat_map;exists p.
 split;[apply covers_instruction|apply in_map,IH,good].
Qed.

Definition joint {n} (l r:Term nat n) (ss:list(P.instruction n)*list(P.instruction n)) :=
 match P.run (fst ss) l,P.run(snd ss) r with
 |Some u,Some v=>N.term_eqb u v|_,_=>false end.
Definition search {n} k (l r:Term nat n) :=
 find (joint l r) (pairs pair (scripts k l)(scripts k r)).
Record span {n} (l r:Term nat n) := Span {
 common:Term nat n; left_steps:list(P.instruction n); right_steps:list(P.instruction n);
 left_ok:P.run left_steps l=Some common; right_ok:P.run right_steps r=Some common }.
Arguments Span {n l r}.
Definition read {n} (l r:Term nat n) ss (ok:joint l r ss=true) : span l r.
Proof.
 destruct ss as [ps qs];unfold joint in ok;cbn [fst snd] in ok.
 destruct(P.run ps l)as [u|]eqn:L;[|discriminate].
 destruct(P.run qs r)as [v|]eqn:R;[|discriminate].
 refine(Span u ps qs L _). apply N.term_eqb_correct in ok;now rewrite <-ok in R.
Defined.
Lemma found {n} (e:N.EqualityCode n) (ok:N.equality_check e=true) :
 search(C.rounds e)(N.equality_source e)(N.equality_target e)<>None.
Proof.
 destruct(P.checked_join_traces _ _ ok)as [u [ps [qs [lp [lq [a [b _]]]]]]].
 intro missing;unfold search in missing.
 assert(member:In(ps,qs)(pairs pair (scripts(C.rounds e)(N.equality_source e))
 (scripts(C.rounds e)(N.equality_target e)))).
 { apply in_pairs;[rewrite <-lp|rewrite <-lq];eapply covers_script;eassumption. }
 pose proof(find_none _ _ missing _ member) as no.
 unfold joint in no;cbn in no;rewrite a,b in no.
 rewrite (proj2(N.term_eqb_correct u u)eq_refl) in no;discriminate.
Qed.
Definition extract_span {n} k (l r:Term nat n) (exists_pair:search k l r<>None) : span l r.
Proof.
 destruct(search k l r)as [ss|]eqn:R.
 - apply(read _ _ ss). exact(proj2(find_some _ _ R)).
 - exfalso;exact(exists_pair eq_refl).
Defined.
Definition recover {n} (e:N.EqualityCode n) (ok:N.equality_check e=true) :=
 extract_span _ _ _ (found e ok).
Lemma found_at {n} (e:N.EqualityCode n) l r : E.witnessed e l r -> search(C.rounds e)l r<>None.
Proof. intros [ok [<- <-]];exact(found _ ok). Qed.
Definition source {n G l r A} (d:@ExplicitJudgments.ExplicitJudgments.equal n G l r A) : span l r.
Proof.
 apply(extract_span (C.rounds(E.compile_equality d)) l r).
 apply found_at,E.compile_equality_witnessed.
Defined.
Definition binder h := source(Binder.congruence h).
Definition growing := recover Diagonal.hidden (proj1 Diagonal.accepted_detour).
(** Replay a nontrivial, asymmetric instance, including its annotated binder. *)
Example changed_product :
 P.run (left_steps _ _ (binder 1)) (Binder.product 1)=Some(Binder.product 0) /\
 P.run (right_steps _ _ (binder 1)) (Binder.product 0)=Some(Binder.product 0).
Proof. vm_compute;split;reflexivity. Qed.
Example hidden_detour :
 P.run (left_steps _ _ growing) (𝓤 0)=Some(𝓤 0) /\
 P.run (right_steps _ _ growing) (𝓤 0)=Some(𝓤 0).
Proof. vm_compute;split;reflexivity. Qed.
Print Assumptions recover.
Print Assumptions source.
Print Assumptions changed_product.
Print Assumptions hidden_detour.
