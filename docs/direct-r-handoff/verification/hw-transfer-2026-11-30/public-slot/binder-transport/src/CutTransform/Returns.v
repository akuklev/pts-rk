From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From CutTransform Require Import OriginalCut CheckedCut.
Definition U {n}:Term nat n := 𝓤 0.
Definition A {n}:Term nat n := Π U U.
Definition C2 {n}:Term nat n := Π U A.
Definition F {n} (k:bool):Term nat n := Π (if k then C2 else A) U.
Definition arg {n} (k:bool):Term nat n :=
 if k then lam U (lam U (var fzero)) else lam U (var fzero).
Definition operand {n} (k:bool):Term nat n :=
 if k then lam C2 (app (app (var fzero) U) U) else lam A (app (var fzero) U).
Definition s (k:bool):Term nat 1 := app (var fzero) (arg k).
Local Ltac sort0 := apply E.typ_sort;assumption.
Local Ltac domain := unfold A,C2;repeat first [assumption|apply E.typ_sort|
  apply (E.typ_product _ _ _ 0 1)|apply (E.typ_product _ _ _ 0 0)|
  eapply E.wf_extend].
Definition ann {n} (G:Ctx nat n) (w:E.wf G) (k:bool):
 E.typ G (if k then C2 else A) (𝓤 1).
Proof. destruct k.
 - apply (E.typ_product _ _ _ 0 1);[sort0|apply (E.typ_product _ _ _ 0 0)].
   all: repeat first [assumption|apply E.typ_sort|eapply E.wf_extend].
 - apply (E.typ_product _ _ _ 0 0);repeat first [assumption|apply E.typ_sort|eapply E.wf_extend]. Defined.
Definition form k:E.typ ε (F k) (𝓤 2).
Proof. apply (E.typ_product _ _ _ 1 0);[apply ann;constructor|apply E.typ_sort;eapply E.wf_extend;apply ann;constructor]. Defined.
Definition oper k:E.typ ε (operand k) (F k).
Proof.
 destruct k;cbn [operand F];apply (E.typ_lambda _ _ _ _ 1 0);
 first [exact (ann _ E.wf_empty true)|exact (ann _ E.wf_empty false)|
 apply E.typ_sort;eapply E.wf_extend;first [exact (ann _ E.wf_empty true)|exact (ann _ E.wf_empty false)]|idtac].
 - change (E.typ (ε & C2) (app (app (var fzero) U) U) (subst (@U 2) U)).
   apply (E.typ_application _ U);[|apply E.typ_sort;eapply E.wf_extend;exact (ann _ E.wf_empty true)].
   change (E.typ (ε & C2) (app (var fzero) U) (subst (@A 2) U)).
   apply (E.typ_application _ U);[match goal with |- E.typ ?D _ _ => apply (E.typ_variable D fzero) end|apply E.typ_sort];eapply E.wf_extend;exact (ann _ E.wf_empty true).
 - change (E.typ (ε & A) (app (var fzero) U) (subst (@U 2) U)).
   apply (E.typ_application _ U);[match goal with |- E.typ ?D _ _ => apply (E.typ_variable D fzero) end|apply E.typ_sort];eapply E.wf_extend;exact (ann _ E.wf_empty false).
Defined.
Definition src k:E.typ (ε & F k) (s k) U.
Proof.
 pose (w:=E.wf_extend _ _ _ (form k)).
 change (E.typ (ε & F k) (app (var fzero) (arg k)) (subst (@U 2) (arg k))).
 apply (E.typ_application _ (if k then C2 else A));[destruct k;exact (E.typ_variable _ fzero w)|].
 destruct k;cbn [arg];unfold C2,A; [apply (E.typ_lambda _ _ _ _ 0 1)|apply (E.typ_lambda _ _ _ _ 0 0)];
 repeat first [assumption|apply (E.typ_lambda _ _ _ _ 0 0)|
 match goal with |- E.typ ?D _ _ => apply (E.typ_variable D fzero) end|apply E.typ_sort|apply (E.typ_product _ _ _ 0 0)|eapply E.wf_extend].
Defined.
Definition expanded {n} (t:Term nat n) := app (lam U (var fzero)) t.
Definition expand_eq {n} (G:Ctx nat n) t (p:E.typ G t U):E.equal G t (expanded t) U.
Proof.
 apply E.equal_symmetric.
 change (E.equal G (app (lam U (var fzero)) t) (subst (var fzero) t) (subst (@U (S n)) t)).
 apply (E.equal_beta _ _ _ _ _ 0 0);repeat first [exact p|exact (ctx_of p)|match goal with |- E.typ ?D _ _ => apply (E.typ_variable D fzero) end|apply E.typ_sort|eapply E.wf_extend].
Defined.
(* Force a conversion in a binder whose classifier contains the cut variable. *)
Definition body k:
 E.typ (ε & F k) (lam (s k) (var fzero)) (Π (s k) (expanded (shift (s k)))).
Proof.
 pose (p:=src k). pose (w:=E.wf_extend _ _ _ p).
 pose (l:=weaken p (s k) w).
 apply (E.typ_lambda _ _ _ _ 0 0);[exact p| |].
 - change (E.typ (ε & F k & s k) (app (lam U (var fzero)) (shift (s k))) (subst (@U 3) (shift (s k)))).
   apply (E.typ_application _ U);[|exact l].
   apply (E.typ_lambda _ _ _ _ 0 0);repeat first [exact w|match goal with |- E.typ ?D _ _ => apply (E.typ_variable D fzero) end|apply E.typ_sort|eapply E.wf_extend].
 - eapply E.typ_conversion;[exact (E.typ_variable _ fzero w)|exact (expand_eq _ _ l)].
Defined.
Definition family k:=Π (s k) (expanded (shift (s k))).
Definition launch k:=typing _ _ (C.typing_quotation_checked _ _ _ _ (oper k))
 (C.typing_quotation_checked _ _ _ _ (body k)).
Theorem regenerated k:accepts (launch k) (K.TypingJudgment ε
 (subst (lam (s k) (var fzero)) (operand k)) (subst (family k) (operand k))).
Proof. apply typing_checked. Qed.
Print Assumptions regenerated.
