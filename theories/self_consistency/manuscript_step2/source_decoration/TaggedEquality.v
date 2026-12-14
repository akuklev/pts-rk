(** Every original typed equality supplies a checked equation of the tagged
    erasures. The endpoint typing proofs and their corresponding contexts
    may be independently chosen. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From ManuscriptWeakHead Require Import TaggedSyntax CheckedEquations.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular SourceEquations Coherence Substitution.

Definition corresponding_self n (G : Ctx nat n) : corresponding G G := fun _=>identical _.

Definition extend_comparison n (G D : Ctx nat n) A B (C : corresponding G D) (E : same A B) :
 corresponding (Context.cons G A) (Context.cons D B).
Proof. intro i; dependent elimination i; simpl; apply shifted; [exact E|apply C]. Defined.

Definition move_equation n (G : Ctx nat n) t u A B (p : E.typ G t A) (q : E.typ G u B)
 L R T U (l : E.typ L t T) (r : E.typ R u U) (CL : corresponding G L) (CR : corresponding G R)
 (H : conv (tag p) (tag q)) : conv (tag l) (tag r).
Proof. rewrite <- (snd (compare _ _ _ _ p _ _ l CL)), <- (snd (compare _ _ _ _ q _ _ r CR)); exact H. Defined.

Theorem tagged_equality n (G : Ctx nat n) s t T (e : E.equal G s t T) :
 forall L R X Y (p : E.typ L s X) (q : E.typ R t Y),
 corresponding G L -> corresponding G R -> conv (tag p) (tag q).
Proof.
  induction e; intros L R X Y p q CL CR.
  - exact (move_equation _ _ _ _ _ _ t0 t0 _ _ _ _ p q CL CR (identical _)).
  - exact (reverse (IHe _ _ _ _ q p CR CL)).
  - pose (mid := right (ends e1)).
    exact (compose (IHe1 _ _ _ _ p mid CL (corresponding_self _ G))
                   (IHe2 _ _ _ _ mid q (corresponding_self _ G) CR)).
  - pose (l := E.typ_application G A B _ u (E.typ_lambda _ _ _ _ _ _ t0 t1 t2) t3).
    pose (r := cut_t t3 t2).
    eapply (move_equation _ _ _ _ _ _ l r _ _ _ _ p q CL CR).
    pose proof (snd (beta_tags _ _ _ _ _ _ t2 t3 _ r)) as K.
    unfold l; cbn [tag]; rewrite <-K; unfold conv; cbn [erase]; rewrite erase_single; apply contract.
  - destruct (inspect _ _ _ _ p) as [al [bl [AD [BD [_ P]]]]],
             (inspect _ _ _ _ q) as [ar [br [AC [BC [_ Q]]]]].
    pose (left_ctx := extend_same _ _ _ A CL).
    pose (right_ctx := extend_comparison _ _ _ _ _ CR (original_equation _ _ _ _ _ e1)).
    assert (al=a) by (symmetry; exact (sort_indices _ _ _ (fst (compare _ _ _ _ (left (ends e1)) _ _ AD CL)))).
    assert (ar=a) by (symmetry; exact (sort_indices _ _ _ (fst (compare _ _ _ _ (right (ends e1)) _ _ AC CR)))).
    assert (bl=b) by (symmetry; exact (sort_indices _ _ _ (fst (compare _ _ _ _ (left (ends e2)) _ _ BD left_ctx)))).
    assert (br=b) by (symmetry; exact (sort_indices _ _ _ (fst (compare _ _ _ _ (right (ends e2)) _ _ BC right_ctx)))).
    subst al ar bl br; rewrite P,Q. apply pi_fields.
    + exact (IHe1 _ _ _ _ AD AC CL CR).
    + exact (IHe2 _ _ _ _ BD BC left_ctx right_ctx).
  - destruct (inspect _ _ _ _ p) as [BL [al [bl [AD [BD [SL [_ P]]]]]]],
             (inspect _ _ _ _ q) as [BR [ar [br [AC [BC [SR [_ Q]]]]]]].
    rewrite P,Q; apply lambda_body.
    exact (IHe2 _ _ _ _ SL SR (extend_same _ _ _ _ CL)
        (extend_comparison _ _ _ _ _ CR (original_equation _ _ _ _ _ e1))).
  - destruct (inspect _ _ _ _ p) as [AL [BL [FL [UL [_ P]]]]],
             (inspect _ _ _ _ q) as [AR [BR [FR [UR [_ Q]]]]].
    rewrite P,Q; exact (compose (operator _ (IHe1 _ _ _ _ FL FR CL CR))
                                (operand _ (IHe2 _ _ _ _ UL UR CL CR))).
  - exact (IHe1 _ _ _ _ p q CL CR).
Defined.

Print Assumptions tagged_equality.
