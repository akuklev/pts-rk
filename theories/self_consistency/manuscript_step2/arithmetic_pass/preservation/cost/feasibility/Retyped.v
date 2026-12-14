(** Charge the projected domain edge to the application, including the actual
    CConversion on the processed operand and the eight operator units used
    by Nested.accepted for a subsequent structural substitution. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes CertificateSerialization.
From ManuscriptWeakHead Require Import CheckedEquations.
From ManuscriptProjectionFeasibility Require Import PhysicalDepth Projection.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition retype {n s t}(C A arg:code)(e:@equation n s t):code:=
 Pair(Atom CConversion)(fold_right Pair (Atom GEmpty)
 [C;A;arg;Pair(Atom ESym)(encode_equality(proj1_sig e))]).
Definition field_limit B p k:=64*(1+weight B p)+260+19*k.
Definition allowance B p q k:=3+2*(6+Nat.max(weight B q)(field_limit B p k)).
Lemma operand_surplus prefix p q:1024*(q+1)<=app_key prefix p q+1.
Proof. unfold app_key;rewrite fold_right_app.
 set(a:=pair q(tag_number GEmpty)).
 assert(large:32*(q+1)<=a)by(unfold a,pair;change(tag_number GEmpty)with 26;nia).
 assert(big:1024*(q+1)<=pair p a)by(unfold pair;nia).
 pose proof(suffix prefix(pair p a)).
 pose proof(pair_bounds (tag_number CApplication)(fold_right pair(pair p a)prefix)).
 change(1024*(q+1)<=pair(tag_number CApplication)(fold_right pair(pair p a)prefix)+1);lia.
Qed.
Theorem numbered B p q C A arg n s t(e:@equation n s t) k
 (caller:encode C<=Q(weight B p))(principal:encode A<=Q(weight B p))
 (operand:encode arg<=Q(weight B q))(walk:chain (64*(weight B p+1)+260)n s t e k):
 encode(retype C A arg e)<=Q(allowance B p q k).
Proof.
 pose proof(paid_depth _ _ caller);pose proof(paid_depth _ _ principal);pose proof(paid_depth _ _ operand);
 pose proof(depth_after _ _ _ _ _ _ walk).
 eapply Nat.le_trans;[apply upper|apply Qmono].
 change(3+2*(2+Nat.max(depth C)(1+Nat.max(depth A)(1+Nat.max(depth arg)(1+Nat.max(1+height e)0))))<=allowance B p q k).
 unfold allowance,field_limit;lia.
Qed.
Theorem substitution_headroom B p q prefix k:k<=3*(p+1)->
 allowance B p q k+8*weight B p<=weight B(app_key prefix p q).
Proof.
 intro count;pose proof(Nat.mul_le_mono_l _ _ (B+9)(surplus prefix p q)).
 pose proof(Nat.mul_le_mono_l _ _ (B+9)(operand_surplus prefix p q)).
 unfold allowance,field_limit,weight in *;nia.
Qed.
Corollary after_substitution B p q prefix k output (count:k<=3*(p+1))
 (price:output<=Q(allowance B p q k+8*weight B p)):output<=Q(weight B(app_key prefix p q)).
Proof. eapply Nat.le_trans;[exact price|apply Qmono,substitution_headroom,count]. Qed.
Print Assumptions numbered.
Print Assumptions substitution_headroom.
