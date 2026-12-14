(** Invert a literal abstraction certificate, retaining its physical typing
    child at the two grade values decoded by the caller. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticNaturalFunctionality ArithmeticTreeDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require LabelViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition key ca cb A b B c:=node CAbstraction[ca;cb;A;b;B;c].
Definition body V H n D E A i c b B g:=typed V H(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E i)c b B g.
Definition view V H n D E A i c b B g F:=And(Eq(lam A b)F)(body V H n D E A i c b B g).
Lemma view_ren V H n D E A i c b B g F f:rename_formula f(view V H n D E A i c b B g F)=
 view(rn f V)(rn f H)(rn f n)(rn f D)(rn f E)(rn f A)(rn f i)(rn f c)(rn f b)(rn f B)(rn f g)(rn f F).
Proof. unfold view,body,typed,lam,TypingProgram.extend;cbn[rename_formula];rewrite fact_rename;cbn[map];
 rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Theorem from_typing G V H W R n D E ca cb A b B c i g F T rank
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (na:derives G(fact R(Succ W)Natural[ca;i]))(nb:derives G(fact R(Succ W)Natural[cb;g]))
 (fn:derives G(typed V H n D E(key ca cb A b B c)F T rank)):
 derives G(view V H n D E A i c b B g F).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family six fn).
 intros k ok;destruct k;cbn in ok;try solve[exfalso;intuition discriminate].
 all: intros J f a m fields sub old;pose proof(fields 3)as kc;
  cbn [head_row typing snd nth]in kc;unfold key in kc;rewrite LabelViews.code_ren in kc;
  try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact kc];discriminate].
 pose(eq:=ArithmeticTreeDeductions.unary_injective _ CAbstraction _ _ kc).
 pose(slot:=fun j=>LabelViews.component _ _ _ j eq eq_refl).
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ na)as ai;pose proof(m _ nb)as bg;rewrite fact_rename in ai,bg.
 pose(ai':=two_equal _ _ _ _ _ _ _ _ (slot 0)(eq_reflexivity _ _)(old 0 _ _ eq_refl)).
 pose(bg':=two_equal _ _ _ _ _ _ _ _ (slot 1)(eq_reflexivity _ _)(old 1 _ _ eq_refl)).
 pose(di:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ src ai' ai).
 pose(dg:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ src bg' bg).
 rewrite view_ren;apply and_intro.
 - eapply transitivity;[|exact(fields 4)].
   apply ArithmeticBinaryConstructors.binary_equal;apply symmetry;first[exact(slot 2)|exact(slot 3)].
 - unfold body,typed; eapply(ArithmeticFactTransport.transport _ _ _ _
   [Succ(a 0);TypingProgram.extend(a 1)(a 5);TypingProgram.extend(a 2)(a 9);a 8;a 6;a 7;a 10]);[|exact(sub 0 _ _ eq_refl)].
   repeat split;first[apply successor;exact(fields 0)|apply ArithmeticBinaryConstructors.binary_equal;
    first[exact(fields 1)|exact(fields 2)|exact(slot 2)|exact di]|exact(slot 5)|exact(slot 3)|exact(slot 4)|exact dg|exact tt].
Qed.
Print Assumptions from_typing.
