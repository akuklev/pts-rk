(** Bounded alternative after inspecting the root of a generated body.
    The grade in the stored body is the caller's original result grade. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptFiringDomain Require Firing.
From ManuscriptPricedDiagnostic Require Rows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation paired:=CertificateLabels.paired.
Definition template:=Rows.rows(fun i=>Var(11+i))Var.
Definition room U:=Add U(Supply.price U).
Definition result U n D E F u marks j op:=locals 11(room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero).
Lemma small U n D E F u marks j op:bounded(result U n D E F u marks j op).
Proof. apply locals_bounded,Rows.small. Qed.
Lemma result_ren U n D E F u marks j op f:rename_formula f(result U n D E F u marks j op)=
 result(rn f U)(rn f n)(rn f D)(rn f E)(rn f F)(rn f u)(rn f marks)(rn f j)(rn f op).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma result_sub U n D E F u marks j op f:subst_formula f(result U n D E F u marks j op)=
 result(subst_term f U)(subst_term f n)(subst_term f D)(subst_term f E)(subst_term f F)
 (subst_term f u)(subst_term f marks)(subst_term f j)(subst_term f op).
Proof. unfold result;rewrite locals_sub;reflexivity. Qed.
Lemma evaluated xs v:RoundLogic.call template(front 11 v++xs)(fun _=>Zero)=
 Rows.rows(fields xs(fun _=>Zero))v.
Proof.
 unfold RoundLogic.call,template;rewrite Rows.rows_sub.
 unfold Rows.rows,Rows.body,Rows.operand;reflexivity.
Qed.
Lemma store G U n D E F u marks j op v
 (s:Rows.view G(Rows.params U n D E F u marks j op)v):derives G(result U n D E F u marks j op).
Proof.
 apply(introduce G 11(room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero)v).
 - intros i hi;pose(b:=ArithmeticDigitBounds.extend_left G U(Supply.price U)).
   destruct i as [|[|[|i]]].
   + exact(transitive _ _ _ _ (Rows.raw_bound _ _ _ s)b).
   + exact(transitive _ _ _ _ (Rows.six_bound _ _ _ s)b).
   + exact(transitive _ _ _ _ (Rows.label_bound _ _ _ s)b).
   + exact(transitive _ _ _ _ (Rows.fits _ _ _ s (S(S(S i))) ltac:(lia) hi)(ArithmeticAdditionCancellation.extend_right G U(Supply.price U))).
 - rewrite evaluated;exact(Rows.pack _ _ _ s).
Qed.
Theorem put G U n D E F u marks j op R H K A b hb B i j0 k q tail c
 (worlds:Receiver.worlds G U R H K)(rp:le G R(Supply.price U))(hp:le G H(Supply.price U))(kp:le G K(Supply.price U))
 (head:derives G(Eq F(TypingProgram.lam A b)))
 (body:derives G(paired U K U H(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E i)k b hb B j0))
 (operand:derives G(paired U K U H n D E q u marks A i))
 (grade:derives G(Eq j j0))(short:le G(Succ k)op)(node:derives G(Eq k(unary(Rows.opcode_of c)tail))):
 derives G(result U n D E F u marks j op).
Proof.
 pose(key_bound:=Workspace.field _ _ _ _ _ 3(and_left _ _ _ body)).
 assert(tail_fit:le G tail U).
 { eapply transitive with(t:=unary(Rows.opcode_of c)tail);[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   exact(left_equality _ _ _ _ node key_bound). }
 apply(store G U n D E F u marks j op(Rows.witnesses R H K A b hb B i k q tail));constructor;
 first[exact worlds|exact rp|exact hp|exact kp|exact head|exact operand|exact short|exact tail_fit|exact(Rows.tag _ _ _ _ node)|
 exact(Firing.grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticEquality.symmetry _ _ _ grade)body)].
Qed.
Theorem read G U n D E F u marks j op Z (packet:derives G(result U n D E F u marks j op))
 (use:forall J f,TypingViews.moves G J f->forall v,
 Rows.view J(Rows.params(rn f U)(rn f n)(rn f D)(rn f E)(rn f F)(rn f u)(rn f marks)(rn f j)(rn f op))v->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 apply(eliminate G 11(room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero)Z packet).
 intros J f m v bounds got;rewrite evaluated in got;exact(use _ _ m v(Rows.unpack _ _ _ got)).
Qed.
Print Assumptions put.
Print Assumptions read.
Print Assumptions small.
Print Assumptions result_ren.
Print Assumptions result_sub.
