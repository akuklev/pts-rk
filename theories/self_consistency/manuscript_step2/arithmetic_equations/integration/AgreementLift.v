(** A client of both independently built libraries. The source bound funds
    every conversion row, including rows nested under native abstractions.
    Compile this file with the logical roots of ElaborationPrice.vo and
    AgreementConversion.vo from the same build. Neither library depends
    on the other. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticTreeCodes CertificateSerialization ExplicitSourceSize ExplicitSourceRanks.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation.
From ManuscriptSourceDecoration Require Import SourceCut SourceEquations Regular Coherence Substitution TaggedEquality Elaboration.
From ManuscriptElaborationCost Require Import Weight Operations ElaborationPrice.
From ManuscriptArithmeticEquations Require Import Agreement.
From ManuscriptArithmeticTyping Require Import TypingProgram SixCode AgreementConversion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ExplicitSourceSize.ExplicitSourceSize ExplicitSourceRanks.ExplicitSourceRanks.

Fixpoint binders {n D s T a} (d:@judgment n D s T a) : nat := match d with
 | intro_abs _ _ _ _ _ _ b=>S (binders b)
 | ScopedEvaluation.elim_app _ _ _ _ _ _ _ f u=>Nat.max (binders f) (binders u)
 | convert p _=>binders p | _=>0 end.
Ltac binder_casts := repeat first [
 multimatch goal with |- context C [binders (@eq_rect ?I ?i ?F ?d ?j ?p)] =>
 let h:=constr:(@cost_cast I F (fun x (v:F x)=>binders v) i j d p) in at_measure C h end |
 match goal with |- context [@eq_rect_r _ _ _ _ _ _] => unfold eq_rect_r end].
Lemma lift_binders n G s T (p:@E.typ n G s T) : forall D H g (F:E.typ G T (𝓤 g)),
 binders (lift_typing _ _ _ _ p D H g F)<=source_height p.
Proof.
 induction p;intros D H g F;cbn [source_height];expose_lifting.
 - destruct (inspect _ _ _ _ F) as [V v]. grade_transport;binder_casts;cbn [binders];lia.
 - destruct (H i g F) as [I V]. binder_casts;cbn [binders];lia.
 - destruct (inspect _ _ _ _ F) as [V v]. grade_transport;binder_casts;cbn [binders];lia.
 - destruct (compare _ _ _ _ (E.typ_product G A B a b p1 p2) _ _ F
       (corresponding_self _ G)) as [V v]. grade_transport;binder_casts;cbn [binders];apply le_n_S,IHp3.
 - destruct (regular p1) as [c K]. destruct (inspect _ _ _ _ K) as [a [b [AD [BD [RC V]]]]].
   cbn beta iota zeta;grade_transport. destruct (beta_tags _ _ _ _ _ _ BD p2 _ F) as [C W].
   grade_transport;binder_casts;cbn [binders];binder_casts.
   apply Nat.le_trans with (m:=Nat.max (source_height p1) (source_height p2));[apply Nat.max_le_compat;[apply IHp1|apply IHp2]|lia].
 - grade_transport;binder_casts;cbn [binders]. eapply Nat.le_trans;[apply IHp|lia].
Qed.

Section AllRows.
Variables (J:list formula) (V R m H:term) (K B:nat).
Context (room:derives J (Le (limit K B) V)) (model:derives J (TypingProgram.model V R m H))
 (rows:original_rows J R m (ambient K B) B).
Fixpoint conversions {n D s T a} (d:@judgment n D s T a) : Type := match d with
 | intro_abs _ _ _ _ _ _ b=>conversions b
 | ScopedEvaluation.elim_app _ _ _ _ _ _ _ f u=>(conversions f*conversions u)%type
 | @convert k _ _ A C _ p e=>(conversions p * derives J (ArithmeticCheckerFacts.fact H (Succ V) Tree
    [numeral k;literal (encode_equality (proj1_sig e));erased A;erased C]))%type
 | _=>unit end.
Lemma write_all n D s T a (d:@judgment n D s T a) :
 n+binders d<=K -> conversion_bits d<=B -> conversions d.
Proof.
 induction d;cbn [binders conversion_bits conversions];intros N Bits;try exact tt.
 - apply IHd;lia.
 - split;[apply IHd1|apply IHd2];lia.
 - split;[apply IHd;lia|]. apply (conversion_row J V R m H K B _ _ _ c);try assumption;try lia.
   change (Weight.bits c<=B);lia.
Defined.
End AllRows.

Theorem write_original J V R m H n G s T (p:@E.typ n G s T) D telescope g (F:E.typ G T (𝓤 g)) :
 let K:=n+source_height p in
 let B:=typing_size p*ElaborationPrice.row_limit (typing_literals p) (typing_size p) (source_height p) in
 derives J (Le (limit K B) V) -> derives J (TypingProgram.model V R m H) ->
 original_rows J R m (ambient K B) B ->
 conversions J V H (lift_typing n G s T p D telescope g F).
Proof.
 cbv zeta;intros room model rows. eapply (write_all _ _ _ _ _ _ _ room model rows).
 - apply Nat.add_le_mono_l,lift_binders.
 - apply lift_written_bits.
Defined.
Print Assumptions write_original.
