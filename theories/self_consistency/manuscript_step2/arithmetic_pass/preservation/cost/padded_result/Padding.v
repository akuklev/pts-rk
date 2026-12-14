(** Arbitrarily many signed symmetry steps on the very same erased classifier.
    The six-rule conversion and the payload leaf use the identical new key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptPassCertificateCost Require Rewrite Composition.
From ManuscriptHitPrice Require TraceAllowance.
From ManuscriptRoundPropagation Require Room.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Import ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation le G n m := (derives G(Le n m)).
Fixpoint proof k t := match k with 0=>unary ERefl t|S j=>unary ESym(proof j t)end.
Fixpoint price k n t := match k with 0=>SignedRows.price[n;t]|S j=>Add(price j n t)(SignedRows.price[n;proof j t;t;t])end.
Definition key k T c t:=CertificateJoin.conversion_code T T c (proof k t).
Lemma issue G V H W R n t (joint:derives G(TypingProgram.model V R(Succ W)H))(scope:derives G(fact R(Succ W)Scope[n;t])):
 forall k,le G(price k n t)V->derives G(SignedRows.row V H n(proof k t)t t).
Proof.
 induction k;intro fee;[apply(SignedRows.diagonal _ _ _ _ _ _ _ joint scope fee)|].
 apply(SignedRows.reverse _ _ _ _ _ _ _ _ _ joint).
 - apply IHk;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact fee].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact fee].
Qed.
Lemma length_lower G k t : le G(numeral k)(proof k t).
Proof. induction k;[apply zero|]. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,IHk|apply ArithmeticPairDeductions.right_bound]. Qed.
Lemma key_lower G k T c t:le G(Succ(numeral k))(key k T c t).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,length_lower|
 exact(GradeInduction.child_code G CConversion [T;T;c;proof k t] 3 ltac:(cbn;lia))]. Qed.
Definition val t:=term_value(fun _=>0)t.
Lemma quote G t:derives G(Eq(subst_term(fun _=>Zero)t)(numeral(val t))).
Proof.
 induction t; cbn [subst_term val term_value];try apply eq_reflexivity.
 - apply successor,IHt.
 - eapply transitivity;[apply addition;[exact IHt1|exact IHt2]|apply ArithmeticNumeralDeductions.add].
 - eapply transitivity;[apply multiplication;[exact IHt1|exact IHt2]|apply ArithmeticNumeralDeductions.multiply].
 - eapply transitivity;[apply exponential,IHt|apply ArithmeticNumeralExponent.power].
Qed.
Definition depth B old:=val(TraceAllowance.allowance B old).
Lemma too_large G B old T c t (closed:subst_term(fun _=>Zero)(TraceAllowance.allowance B old)=TraceAllowance.allowance B old):
 derives G(Not(Composition.ticket B old(key(depth B old)T c t))).
Proof.
 pose proof(quote G(TraceAllowance.allowance B old))as cost;rewrite closed in cost.
 pose(low:=key_lower G(depth B old)T c t).
 apply imp_intro;apply(imp_elim _ _ _ (ArithmeticDiscreteOrder.successor_impossible _ (numeral(depth B old)))).
 eapply transitive;[apply under,low|]. eapply right_equality;[apply under,cost|apply here].
Qed.
Theorem accepted G B old W R V H L K mid M op body n D E c s h T g t
 (closed:subst_term(fun _=>Zero)(TraceAllowance.allowance B old)=TraceAllowance.allowance B old)
 (six:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model L K))
 (inc:le G V L)(trace:derives G(Rewrite.table(Room.six mid)M))
 (paired:derives G(CertificateLabels.paired L K V H n D E c s h T g))
 (code:derives G(fact H(Succ V)Code[n;T;t]))(sc:derives G(fact R(Succ W)Scope[n;t]))
 (signed_room:le G(price(depth B old)n t)V)
 (type_room:le G(CertificateJoin.type_address n D E (key(depth B old)T c t)s T g)V)
 (label_room:le G(CertificateJoin.label_address(key(depth B old)T c t)h)L)
 (small_op:le G op(TraceAllowance.payload mid))(small_body:le G body(TraceAllowance.payload mid))
 (small_key:le G(key(depth B old)T c t)(TraceAllowance.payload mid)):
 let q:=key(depth B old)T c t in derives G(And(CertificateLabels.paired L K V H n D E q s h T g)
 (And(Rewrite.row(Room.six mid)M(TraceAllowance.payload mid)op body q)(Not(Composition.ticket B old q)))).
Proof.
 apply and_intro;[exact(CertificateJoin.conversion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ six labels inc paired code code
 (issue _ _ _ _ _ _ _ six sc _ signed_room)type_room label_room)|].
 apply and_intro;[exact(TraceAllowance.leaf _ _ _ _ _ _ trace small_op small_body small_key)|apply too_large,closed].
Qed.
Print Assumptions accepted.
