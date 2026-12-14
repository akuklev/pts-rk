(** The finite tree whose arithmetic literal is the receiving six-rule key. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization ArithmeticCheckerProgram.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation PassMachine.
From ManuscriptArithmeticTyping Require TypingProgram SixCode.
Import ListNotations.

Definition node t (fields:list code) := Pair (Atom t) (fold_right Pair (Atom GEmpty) fields).
Definition wire {n} (s:expr n) := encode_term (full s).
Fixpoint written {n G s T g} (p:@judgment n G s T g) : code :=
 match p with
 | ax_var _ i => node CVar [encode_nat (fin_number i)]
 | ax_sort _ i => node CSort [encode_nat i]
 | ax_product _ a b A B => node CProduct [encode_nat a;encode_nat b;wire A;wire B]
 | intro_abs _ a b A s B q => node CAbstraction [encode_nat a;encode_nat b;wire A;wire s;wire B;written q]
 | elim_app _ a b A B f u q r => node CApplication [encode_nat a;encode_nat b;wire A;wire B;wire f;wire u;written q;written r]
 | @convert _ _ _ A B _ q e => node CConversion [wire A;wire B;written q;encode_equality (proj1_sig e)]
 end.

Theorem literal_key n G s T g (p:@judgment n G s T g) :
 ArithmeticCheckerProgram.literal (written p) = SixCode.certificate p.
Proof.
 induction p;cbn [written SixCode.certificate node fold_right ArithmeticCheckerProgram.literal
  TypingProgram.node ArithmeticCheckerProgram.codes ArithmeticCheckerProgram.unary];
  rewrite ?IHp,?IHp1,?IHp2;reflexivity.
Qed.
Print Assumptions literal_key.
