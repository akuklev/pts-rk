From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From CutTransform Require Import OriginalCut.
Definition accepts c j := (C.claim c = K.encode_judgment j /\ C.check c = true).
Definition read c j (h:accepts c j):R.derivation j :=
 R.recover_claim _ _ (R.recover c (proj2 h)) (proj1 h).
Section Cut.
Context {n} {G:Ctx nat n} {u A:Term nat n} {t B:Term nat (S n)} (q p:code)
 (hq:accepts q (K.TypingJudgment G u A)).
Definition typing (hp:accepts p (K.TypingJudgment (G & A) t B)) :=
 C.quote_typing (cut_t (read _ _ hq) (read _ _ hp)).
Theorem typing_checked hp : accepts (typing hp) (K.TypingJudgment G (subst t u) (subst B u)).
Proof. apply C.typing_quotation_checked. Qed.
Definition equality {v} (hp:accepts p (K.EqualityJudgment (G & A) t v B)) :=
 C.quote_equality (cut_e (read _ _ hq) (read _ _ hp)).
Theorem equality_checked v hp : accepts (@equality v hp) (K.EqualityJudgment G (subst t u) (subst v u) (subst B u)).
Proof.
 destruct (proj2 (proj2 C.quotation_complete) _ _ _ _ _ (cut_e (read _ _ hq) (read _ _ hp))) as [H V].
 split;[exact H|apply V;reflexivity].
Qed.
End Cut.
Print Assumptions typing_checked.
Print Assumptions equality_checked.
