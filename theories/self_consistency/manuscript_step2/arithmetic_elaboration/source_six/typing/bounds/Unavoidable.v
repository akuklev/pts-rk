(** Every quoted typing of the example's classifier exceeds the input.
    This includes the actual result of lookup_formed, irrespective of
    transports or additional conversions used in constructing its proof. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ExplicitRuleCodes ExplicitProofChecker ArithmeticTreeCodes StructuralCodes.
From ManuscriptFormationBounds Require Import FormationBound.
Import ListNotations StructuralCodes ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
 ExplicitProofChecker.ExplicitProofChecker.
Lemma first_slot r p ps : 3+depth p<=depth(node r(p::ps)).
Proof. cbn[node depth encode_list];lia. Qed.
Lemma second_slot r p q ps : 4+depth q<=depth(node r(p::q::ps)).
Proof. cbn[node depth encode_list];lia. Qed.
Definition context_floor {n}(G:Ctx nat n) h:=forall w:wf G,h<=depth(quote_context w).
Fixpoint typing_floor {n G t T}(p:@typ n G t T){struct p}:
 forall h,context_floor G h -> 3+h<=depth(quote_typing p).
Proof.
 destruct p;intros h M;cbn[quote_typing].
 all: eapply Nat.le_trans;[|apply first_slot];
 apply Nat.add_le_mono_l;first[apply M|
 match goal with |- _<=depth(quote_typing ?q) => pose proof(typing_floor _ _ _ _ q h M);lia end].
Qed.
Lemma extend_floor {n}(G:Ctx nat n)(A:Term nat n) b
 (lower:forall a(p:typ G A(𝓤 a)), b<=depth(quote_typing p)):
 context_floor (G&A)(3+b).
Proof.
 intros w;dependent elimination w as [wf_extend G A a p].
 eapply Nat.le_trans;[|apply first_slot];apply Nat.add_le_mono_l,lower.
Qed.
Definition product_subject {n}(t:Term nat n):Prop:=match t with Π _ _=>True|_=>False end.
Fixpoint product_floor {n G t T}(p:@typ n G t T){struct p}:
 forall h,context_floor G h -> product_subject t -> 13+h<=depth(quote_typing p).
Proof.
 destruct p;intros h M product;try contradiction.
 - cbn[quote_typing];eapply Nat.le_trans;[|apply second_slot].
   pose(extended:=extend_floor G A (3+h) (fun a q=>typing_floor q h M)).
   pose proof(typing_floor p2 _ extended);lia.
 - cbn[quote_typing];eapply Nat.le_trans;[|apply first_slot].
   pose proof(product_floor _ _ _ _ p h M product);lia.
Qed.
Lemma empty_floor:context_floor ε 3.
Proof. intros w;dependent elimination w as [wf_empty];reflexivity. Qed.
Lemma source_context:context_floor ctx 19.
Proof. apply extend_floor;intros a p;exact(product_floor p 3 empty_floor I). Qed.
Theorem every_formation g (p:typ ctx(ctx!!fzero)(𝓤 g)):
 ArithmeticTreeCodes.encode(quote_typing original)<ArithmeticTreeCodes.encode(quote_typing p).
Proof.
 apply separated. change(24<=depth(quote_typing p)).
 pose proof(product_floor p 19 source_context I);lia.
Qed.
Print Assumptions every_formation.
