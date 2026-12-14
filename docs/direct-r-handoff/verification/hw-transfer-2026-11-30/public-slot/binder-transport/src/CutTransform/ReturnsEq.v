From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From CutTransform Require Import OriginalCut CheckedCut Returns.
Section Body.
Context {n} {G:Ctx nat n} {X:Term nat n} (p:E.typ G X U).
Local Definition w:=E.wf_extend _ _ _ p.
Local Definition l:=weaken p X w.
Definition sorted : E.typ (G & X) (expanded (shift X)) U.
Proof.
 change (E.typ (G & X) (app (lam U (var fzero)) (shift X)) (subst (@U (S (S n))) (shift X))).
 apply (E.typ_application _ U);[|exact l].
 apply (E.typ_lambda _ _ _ _ 0 0);repeat first [exact w|match goal with |- E.typ ?D (var fzero) _=>apply (E.typ_variable D fzero) end|apply E.typ_sort|eapply E.wf_extend].
Defined.
Definition ident_at : E.typ G (lam X (var fzero)) (Π X (expanded (shift X))).
Proof. apply (E.typ_lambda _ _ _ _ 0 0);[exact p|exact sorted|].
 eapply E.typ_conversion;[exact (E.typ_variable _ fzero w)|exact (expand_eq _ _ l)].
Defined.
End Body.
Definition inner k :=
 let G:=ε & F k in let w:=ctx_of (src k) in
 let p:=E.typ_sort G 0 w in
 let x:=E.typ_variable (G & U) fzero (E.wf_extend _ _ _ p) in
 E.equal_beta G U (Π (var fzero) (expanded (shift (var fzero))))
   (lam (var fzero) (var fzero)) (s k) 0 1 p
   (E.typ_product _ _ _ 0 0 x (sorted x)) (ident_at x) (src k).
Definition accepted_e {n G t v B} (p:@E.equal n G t v B):accepts (C.quote_equality p) (K.EqualityJudgment G t v B).
Proof. destruct (proj2 (proj2 C.quotation_complete) _ _ _ _ _ p) as [claim valid];split;[exact claim|apply valid;reflexivity]. Defined.
Definition launch_e k:=equality _ _ (C.typing_quotation_checked _ _ _ _ (oper k)) (accepted_e (inner k)).
Definition red k := app (lam U (lam (var fzero) (var fzero))) (s k).
Theorem actual_beta k : accepts (launch_e k) (K.EqualityJudgment ε
 (subst (red k) (operand k)) (subst (lam (s k) (var fzero)) (operand k))
 (subst (family k) (operand k))).
Proof. apply equality_checked. Qed.
Print Assumptions actual_beta.
