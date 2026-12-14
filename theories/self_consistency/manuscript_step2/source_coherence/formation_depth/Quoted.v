(** The numerical height of a quotable original derivation is certified by
    an EA row on the very same physical proof, including equality premises. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptFormationDepth Require Import Transform.
From ManuscriptFormationHeight Require Depth DepthView Construct.
From ManuscriptSourceDecoration Require Import SourceCut.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ExplicitRuleCodes ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition measured p h:=forall G V H b,derives G(Depth.model V H)->derives G(Le(Workspace.price b)V)->
 derives G(Le(literal p)b)->derives G(Le(numeral h)b)->derives G(Depth.tree V H(literal p)(numeral h)).
Fixpoint literal_list ps:literal(ExplicitRuleCodes.encode_list ps)=codes(map literal ps):=
 match ps with []=>eq_refl|p::qs=>f_equal(pair_term(literal p))(literal_list qs) end.
Definition subject r:=literal(ExplicitRuleCodes.encode_judgment(ExplicitRuleCodes.conclusion r)).
Definition key r:=literal(ExplicitRuleCodes.encode_instance r).
Lemma physical r ps:literal(ExplicitProofChecker.node r ps)=pair_term(subject r)(pair_term(key r)(codes(map literal ps))).
Proof. unfold ExplicitProofChecker.node;cbn[literal];rewrite literal_list;reflexivity. Qed.
Fixpoint children (ps:list code) h:Type:=match ps with
 |[]=>unit|p::rest=>({k:nat & ((k<h)*measured p k)%type} * children rest h)%type end.
Lemma child ps h (C:children ps h):forall i p,nth_error ps i=Some p->{k:nat & ((k<h)*measured p k)%type}.
Proof. induction ps as [|q qs ih];intros [|i] p e;try discriminate.
 - injection e as e;subst;exact(fst C).
 - exact(ih(snd C)i p e).
Qed.
Theorem graft r ps h (C:children ps h):measured(ExplicitProofChecker.node r ps)h.
Proof.
 intros G V H b M room fits height;rewrite physical in fits|-*.
 eapply(Construct.node _ _ _ _ _ _ _ _ M room height fits).
 intros i p occ;rewrite nth_error_map in occ.
 destruct(nth_error ps i)as [q|]eqn:found;[injection occ as e;subst p|discriminate].
 destruct(child _ _ C i q found)as [k [strict measured0]].
 pose(lt:=ArithmeticTreeDeductions.numeral_order(S k)h strict G).
 eapply(DepthView.put _ _ _ _ _ (numeral k) lt).
 eapply measured0;[exact M|exact room| |eapply transitive;[apply (ArithmeticTreeDeductions.numeral_order k h);lia|exact height]].
 pose proof(Construct.right_bound _ _ _ _ (Construct.right_bound _ _ _ _ fits))as listfit.
 eapply transitive;[|exact listfit].
 pose proof(ManuscriptArithmeticDecoration.RuleStorage.component (map literal ps)i G) as one.
 assert(at_i:nth_error(map literal ps)i=Some(literal q))by(now rewrite nth_error_map,found).
 apply(nth_error_nth _ _ Zero)in at_i;now rewrite at_i in one.
Qed.
Combined Scheme all_certificates from wf_rect', ty_rect', eq_rect'.
Theorem certificate:
 (forall n G(p:@E.wf n G),measured(ExplicitProofChecker.quote_context p)(hw p)) *
 ((forall n G t T(p:@E.typ n G t T),measured(ExplicitProofChecker.quote_typing p)(ht p)) *
 (forall n G t u T(p:@E.equal n G t u T),measured(ExplicitProofChecker.quote_equality p)(he p)))%type.
Proof.
 apply all_certificates;intros;
 cbn[hw ht he ExplicitProofChecker.quote_context ExplicitProofChecker.quote_typing ExplicitProofChecker.quote_equality];
 apply graft;cbn[children];
 repeat first[exact tt|split|lazymatch goal with |-{k:nat & (_ * measured ?p k)%type} =>
  match goal with H:measured p ?k |- _=>exists k;split;[repeat match goal with |-context[Nat.max ?x ?y]=>destruct(Nat.max_spec x y)as [[? ->]|[? ->]] end;lia|exact H] end end].
Qed.
Print Assumptions certificate.
