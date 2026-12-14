(** True divisibility leaves of the literal finite diagram.  Compile the
    existential introduction once, leaving six ground arithmetic ports. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax DirectRFunctionalTranslation DirectRFunctionalSourceAxioms DirectRProofs.
From Uniform Require Language Certificates GroundLogic FiniteTable Validation.
From Robinson Require FiniteFold.
From ModelData Require Lookup.
From Pi1Limits Require GroundDegree GroundDegreeMarks GroundDegreeContext GroundDegreeArithmetic
 GroundDegreeBoundedSizeLeaves GroundProofArguments GroundProofSequent.
Import DirectRKernel.Core Structural FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Definition ports {n} (x y c b q a u t g:term n) :=
 [equal(addition x y)a; equal(multiplication a a)u; equal(addition u x)t;
  equal(multiplication(successor t)c)g; equal(multiplication q(successor g))b; less_equal q b].
Lemma introduce {n} (x y c b q a u t g:term n):
 derives (ports x y c b q a u t g)(Lookup.row c b x y).
Proof.
 set(G:=ports x y c b q a u t g).
 Ltac port := apply hypothesis;cbn;tauto.
 assert(add:derives G(equal(addition x y)a))by port.
 assert(mul:derives G(equal(multiplication(addition x y)(addition x y))u)).
 { apply(GroundLogic.args _ _ _ a a _ multiplication Language.Times (fun _=>eq_refl));try exact add;port. }
 assert(idx:derives G(equal(addition(multiplication(addition x y)(addition x y))x)t)).
 { eapply(GroundLogic.args _ _ _ u x _ addition Language.Plus (fun _=>eq_refl));[exact mul|apply equality_refl|port]. }
 Ltac succ_eq H :=
  eapply(GroundLogic.args _ _ zero _ zero _ (fun s _=>successor s)(fun e _=>Language.Next e)(fun _=>eq_refl));
  [exact H|apply equality_refl|apply equality_refl].
 unfold Lookup.row,Lookup.template,Certificates.row,Language.witness.
 apply(Language.ex_write _ _ _ _ q),conjunction_intro.
 - port.
 - apply FiniteFold.eq_sym_rule.
   eapply(GroundLogic.args _ _ _ q (successor g) _ multiplication Language.Times (fun _=>eq_refl));
   [apply equality_refl| |port].
   eapply(GroundLogic.args _ _ zero g zero _ (fun s _=>successor s)(fun e _=>Language.Next e)(fun _=>eq_refl));
   [|apply equality_refl|apply equality_refl].
   eapply(GroundLogic.args _ _ _ (successor t) c _ multiplication Language.Times (fun _=>eq_refl));
   [succ_eq idx|apply equality_refl|port].
Defined.

Local Abbreviation vx := (@variable 9 fzero).
Local Abbreviation vy := (@variable 9 (fsucc fzero)).
Local Abbreviation vc := (@variable 9 (fsucc(fsucc fzero))).
Local Abbreviation vb := (@variable 9 (fsucc(fsucc(fsucc fzero)))).
Local Abbreviation vq := (@variable 9 (fsucc(fsucc(fsucc(fsucc fzero))))).
Local Abbreviation va := (@variable 9 (fsucc(fsucc(fsucc(fsucc(fsucc fzero)))))).
Local Abbreviation vu := (@variable 9 (fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero))))))).
Local Abbreviation vt := (@variable 9 (fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero)))))))).
Local Abbreviation vg := (@variable 9 (fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero))))))))).
Definition context := ports vx vy vc vb vq va vu vt vg.
Definition goal := Lookup.row vc vb vx vy.
Definition diagram : derives context goal := introduce vx vy vc vb vq va vu vt vg.
Definition degree := GroundProofSequent.limit 9 context goal diagram.
Definition arguments c b x y q : Fin 9->nat :=
 let a:=x+y in let u:=a*a in let t:=u+x in let g:=S t*c in
 fin_match x(fin_match y(fin_match c(fin_match b(fin_match q(fin_match a
  (fin_match u(fin_match t(fin_match g (fun _=>0))))))))).
Definition leaves c b x y q :=
 let a:=x+y in let u:=a*a in let t:=u+x in let g:=S t*c in
 [Kernel.ground_add_proof x y;Kernel.ground_mul_proof a a;Kernel.ground_add_proof u x;
  Kernel.ground_mul_proof(S t)c;Kernel.ground_mul_proof q (S g);Kernel.ground_order_proof q b].
Definition witness c b x y q :=
 GroundProofSequent.specialize 9 context goal diagram (arguments c b x y q)(leaves c b x y q).
Lemma active t (ok:GroundDegree.bounded ε t 14):GroundDegreeNormal.live ε t degree.
Proof. apply GroundDegreeMarks.inside_live. eapply GroundDegreeContext.relax;[apply Nat.le_max_l|exact(proj2 ok)]. Qed.
Lemma supplied c b x y q (factor:b=q*FiniteTable.divisor c(FiniteTable.address x y))(le:q<=b):
 Forall2(fun P a=>Typed ε a(translate_formula P(GroundProofArguments.digits(arguments c b x y q))) /\
  GroundDegreeNormal.live ε a degree) context (leaves c b x y q).
Proof.
 unfold context,ports,leaves. repeat first [apply Forall2_cons|apply Forall2_nil].
 all:split.
 all:try (apply active; first
  [exact(proj1(proj2(proj2(GroundDegreeArithmetic.ground_families _ _))))
  |exact(proj1(proj2(proj2(proj2(GroundDegreeArithmetic.ground_families _ _)))))
  |exact(proj2(proj2(proj2(proj2(GroundDegreeArithmetic.ground_families _ _)))) le)]).
 all:unfold GroundProofArguments.digits,arguments;cbn [translate_formula translate_term GroundProofArguments.digits arguments fin_match];
    try rewrite !lift_closed_zero.
 - apply Kernel.ground_add_typed.
 - apply Kernel.ground_mul_typed.
 - apply Kernel.ground_add_typed.
 - apply Kernel.ground_mul_typed.
 - rewrite factor;apply Kernel.ground_mul_typed.
 - apply Kernel.ground_order_typed,le.
Qed.

Definition range c b x y :=
 let a:=x+y in let u:=a*a in let t:=u+x in let div:=S(S t*c) in
 3*(1+b+x+y+a+u+t+c+div).
Definition budget c b x y :=
 let N:=range c b x y in
 nodes(GroundProofSequent.operator 9 context goal diagram)+
 9*(3*GroundProofArguments.coefficient*(S N)^2+2)+
 6*S(GroundDegreeBoundedSizeLeaves.products N).

Lemma fits c b x y q (le:q<=b) i : arguments c b x y q i<=range c b x y.
Proof.
 unfold arguments,range;repeat match goal with j:Fin(S _) |- _ =>dependent elimination j end;
 try match goal with j:Fin 0 |- _=>inversion j end;cbn [fin_match eq_rect];lia.
Qed.
Lemma priced c b x y q (factor:b=q*FiniteTable.divisor c(FiniteTable.address x y))(le:q<=b):
 GroundProofSequent.cost(leaves c b x y q)<=6*S(GroundDegreeBoundedSizeLeaves.products(range c b x y)).
Proof.
 set(N:=range c b x y).
 set(a:=x+y);set(u:=a*a);set(t:=u+x);set(g:=S t*c).
 change(b=q*S g)in factor.
 assert(room:N=3*(1+b+x+y+a+u+t+c+S g))by reflexivity.
 pose proof(GroundDegreeBoundedSizeLeaves.sum_bound x y N ltac:(fold a;lia))as one.
 pose proof(GroundDegreeBoundedSizeLeaves.product_bound a a N ltac:(fold u;lia))as two.
 pose proof(GroundDegreeBoundedSizeLeaves.sum_bound u x N ltac:(fold t;lia))as three.
 pose proof(GroundDegreeBoundedSizeLeaves.product_bound (S t)c N ltac:(fold g;lia))as four.
 pose proof(GroundDegreeBoundedSizeLeaves.product_bound q(S g)N ltac:(rewrite <-factor;lia))as five.
 pose proof(GroundDegreeBoundedSizeLeaves.order_bound q b N ltac:(lia)ltac:(lia))as six.
 unfold leaves,GroundProofSequent.cost;cbn [fold_right];fold a u t g.
 set(F:=GroundDegreeBoundedSizeLeaves.frame N)in *.
 set(P:=GroundDegreeBoundedSizeLeaves.products N)in *.
 assert(short:forall i,i<=N -> S i*F<=P).
 { intros i ii;unfold P,GroundDegreeBoundedSizeLeaves.products;fold F.
   apply Nat.mul_le_mono;lia. }
 assert(long:forall i,i<=N -> S i*(F+GroundDegreeBoundedSizeLeaves.sums N)<=P).
 { intros i ii;apply Nat.mul_le_mono_r;lia. }
 apply (Nat.le_trans _ (S(S x*F+S(S a*(F+GroundDegreeBoundedSizeLeaves.sums N)+
   S(S u*F+S(S(S t)*(F+GroundDegreeBoundedSizeLeaves.sums N)+
   S(S q*(F+GroundDegreeBoundedSizeLeaves.sums N)+S(S b*F+0))))))) _).
 - lia.
 - pose proof(short x ltac:(lia));pose proof(long a ltac:(lia));pose proof(short u ltac:(lia)).
   pose proof(long (S t) ltac:(lia));pose proof(long q ltac:(lia));pose proof(short b ltac:(lia));lia.
Qed.
Definition literal c b x y:=sentence_translation (Lookup.row(numeral c)(numeral b)(numeral x)(numeral y)).
Lemma classifier c b x y q :
 literal c b x y = translate_formula goal(GroundProofArguments.digits(arguments c b x y q)).
Proof.
 pose(s:=fun i=> @numeral 0 (arguments c b x y q i)).
 assert(view: fsubst s goal=Lookup.row(numeral c)(numeral b)(numeral x)(numeral y)).
 { unfold goal;rewrite Lookup.row_sub;reflexivity. }
 unfold literal,sentence_translation;rewrite <-view,FunctionalTranslation.formula_source_subst.
 apply FunctionalTranslation.formula_ext;intro i;apply FunctionalSourceAxioms.numeral_translation.
Qed.
Theorem selected c b x y q (factor:b=q*FiniteTable.divisor c(FiniteTable.address x y))(le:q<=b):
 let term:=witness c b x y q in
 Typed ε term(literal c b x y) /\ nodes term<=budget c b x y /\
 exists marks,GroundDegreeMarks.labels ε term marks /\ GroundDegreeMarks.lambda_max marks<=degree.
Proof.
 destruct(GroundProofSequent.compiled 9 context goal diagram (arguments c b x y q)(leaves c b x y q)
  (range c b x y) degree (fits c b x y q le) (Nat.le_refl _) (supplied c b x y q factor le))
 as [typed [size marks]].
 split;[rewrite(classifier c b x y q);exact typed|]. split;[|exact marks].
 unfold witness,budget. eapply Nat.le_trans;[exact size|].
 apply Nat.add_le_mono_l,priced;assumption.
Qed.
Theorem positive c b x y (row:Validation.entry c b x y):
 exists q,q<=b /\ Typed ε(witness c b x y q)(literal c b x y) /\
 nodes(witness c b x y q)<=budget c b x y /\
 exists marks,GroundDegreeMarks.labels ε(witness c b x y q)marks /\ GroundDegreeMarks.lambda_max marks<=degree.
Proof.
 destruct row as [q product]. assert(le:q<=b).
 { unfold FiniteTable.divisor in product;nia. }
 exists q;split;[exact le|apply selected;assumption].
Qed.
Print Assumptions positive.
