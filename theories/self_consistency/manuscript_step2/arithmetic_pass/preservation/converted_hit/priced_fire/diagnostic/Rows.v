(** The body key and tail describe the physical certificate accepted by the
    six checker. Body and operand labels are checked on their own keys. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticPairDeductions ArithmeticCallBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptRoundPropagation Require Supply.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition params U n D E F u marks j op:env:=fields[U;n;D;E;F;u;marks;j;op](fun _=>Zero).
Definition witnesses R H K A b hb B i k q tail:env:=fields[R;H;K;A;b;hb;B;i;k;q;tail](fun _=>Zero).
Inductive kind:=abstraction|application|conversion.
Definition opcode_of c:=match c with abstraction=>CAbstraction|application=>CApplication|conversion=>CConversion end.
Definition shape k tail:=Or(Eq k(unary CAbstraction tail))(Or(Eq k(unary CApplication tail))(Eq k(unary CConversion tail))).
Lemma tag G c k tail (s:derives G(Eq k(unary(opcode_of c)tail))):derives G(shape k tail).
Proof. destruct c;[apply or_left|apply or_right,or_left|apply or_right,or_right];exact s. Qed.
Definition body(p v:env):=CertificateLabels.paired(p 0)(v 2)(p 0)(v 1)(Succ(p 1))
 (TypingProgram.extend(p 2)(v 3))(TypingProgram.extend(p 3)(v 7))(v 8)(v 4)(v 5)(v 6)(p 7).
Definition operand(p v:env):=CertificateLabels.paired(p 0)(v 2)(p 0)(v 1)(p 1)(p 2)(p 3)(v 9)(p 5)(p 6)(v 3)(v 7).
Definition rows(p v:env):=fold_right And(Eq Zero Zero)
 [model(p 0)(v 0)(Succ(p 0));TypingProgram.model(p 0)(v 0)(Succ(p 0))(v 1);CertificateLabels.model(p 0)(v 2);
 Le(v 0)(Supply.price(p 0));Le(v 1)(Supply.price(p 0));Le(v 2)(Supply.price(p 0));
 Eq(p 4)(TypingProgram.lam(v 3)(v 4));body p v;operand p v;Le(Succ(v 8))(p 8);Le(v 10)(p 0);shape(v 8)(v 10)].
Record view G (p v:env):Type:={
 worlds:Receiver.worlds G(p 0)(v 0)(v 1)(v 2);
 raw_bound:le G(v 0)(Supply.price(p 0));six_bound:le G(v 1)(Supply.price(p 0));label_bound:le G(v 2)(Supply.price(p 0));
 head:derives G(Eq(p 4)(TypingProgram.lam(v 3)(v 4)));
 body_pair:derives G(body p v);operand_pair:derives G(operand p v);
 smaller:le G(Succ(v 8))(p 8);tail_bound:le G(v 10)(p 0);physical:derives G(shape(v 8)(v 10))
}.
Lemma pack G p v (s:view G p v):derives G(rows p v).
Proof. destruct s as [tables r h k fn b u short cap node];destruct tables.
 unfold rows;cbn [fold_right];repeat (apply and_intro;[assumption|]);apply eq_reflexivity. Qed.
Lemma unpack G p v (r:derives G(rows p v)):view G p v.
Proof. unfold rows in r;cbn [fold_right]in r.
 repeat match type of r with derives _ (And _ _) => let first:=fresh "row" in pose proof(and_left _ _ _ r)as first;apply and_right in r end.
 constructor;[constructor|..];assumption.
Qed.
Lemma fits G p v (s:view G p v):forall i,3<=i->i<11->le G(v i)(p 0).
Proof.
 pose(bt:=and_left _ _ _(body_pair _ _ _ s));pose(bl:=and_right _ _ _(body_pair _ _ _ s)).
 pose(ut:=and_left _ _ _(operand_pair _ _ _ s)).
 intros [|[|[|[|[|[|[|[|[|[|[|idx]]]]]]]]]]] a b;try lia;
 first[exact(Workspace.field _ _ _ _ _ 5 ut)|exact(Workspace.field _ _ _ _ _ 4 bt)|
 exact(Workspace.field _ _ _ _ _ 1 bl)|exact(Workspace.field _ _ _ _ _ 5 bt)|
 exact(Workspace.field _ _ _ _ _ 6 ut)|exact(Workspace.field _ _ _ _ _ 3 bt)|
 exact(Workspace.field _ _ _ _ _ 3 ut)|exact(tail_bound _ _ _ s)].
Qed.
Lemma rows_sub p v s:subst_formula s(rows p v)=rows(mapped(st s)p)(mapped(st s)v).
Proof.
 unfold rows,body,operand,shape,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row,
 TypingProgram.lam,TypingProgram.extend,TypingProgram.model,CertificateLabels.model.
 cbn [fold_right subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,!fact_subst;cbn[map].
 rewrite !ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst;reflexivity.
Qed.
Lemma small p v:bounded(rows p v).
Proof. unfold rows,body,operand,shape,CertificateLabels.paired;cbn [fold_right].
 apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 do 2(apply bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|]).
 do 3(apply bounded_and;[apply bounded_le|]).
 apply bounded_and;[apply bounded_eq|].
 do 2(apply bounded_and;[apply bounded_and;apply fact_bounded|]).
 do 2(apply bounded_and;[apply bounded_le|]).
 apply bounded_and;[apply bounded_or;[apply bounded_eq|apply bounded_or;apply bounded_eq]|apply bounded_eq].
Qed.
Print Assumptions fits.
