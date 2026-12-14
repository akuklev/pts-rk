(** Original rule 5 has no Maximum premise. Compute its degree by EA
    comparison and install whichever of the two literal rows is selected. *)
From Stdlib Require Import List Arith.PeanoNat.
From ManuscriptSourceTyping Require Import FormationSites PhysicalWrites.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Import Workspace GradeDispatch.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptPassLabels Require CertificateLabels.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma move_ready G J W H c x h (m:GradeDispatch.widen G J)(r:RuleStorage.ready G W H c x h):RuleStorage.ready J W H c x h.
Proof. destruct r;constructor;apply m;assumption. Qed.
Lemma degree_register G z D E A t B proof g base
 (old:Workspace.small G(lambda_regs z D E A t B proof Zero)base)(bound:derives G(Le g base)):
 Workspace.small G(lambda_regs z D E A t B proof g)base.
Proof.
 intro i;destruct (Nat.eq_dec i 11) as [->|different];[exact bound|].
 assert (same:lambda_regs z D E A t B proof g i=lambda_regs z D E A t B proof Zero i).
 { destruct i as [|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]];try reflexivity;contradiction. }
 rewrite same;apply old.
Qed.
Definition conclusion Q tags z pd pf pb A ha t ht B proof V H L K D E g:=
 linked Q tags SubjectTags.lambda_case(lambda_source z pd pf pb A ha t ht)V H L K(z 2)D E
 (node CAbstraction[z 7;z 8;A;t;B;proof])(prod(z 7)(z 8)A B)g.
Theorem construct G z pd pf pb A ha t ht B proof base Q tags W R V H L K D E
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (source_bound:derives G(Le(SubjectTags.node SubjectTags.lambda_case(lambda_source z pd pf pb A ha t ht))Q))
 (sources:RuleStorage.previous G Q tags SubjectTags.lambda_case(lambda_source z pd pf pb A ha t ht))
 (raw:derives G(model W R(Succ W)))(rfit:derives G(Le(Workspace.price base)W))
 (six:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model L K))
 (vfit:derives G(Le(width base)V))(lfit:derives G(Le(width base)L))
 (regs:Workspace.small G(lambda_regs z D E A t B proof Zero)base)(hfit:derives G(Le ht base))
 (succ_bound:derives G(Le(Succ(z 9))base))
 (facts:derives G(premises W R rule_lambda z))
 (body:derives G(CertificateLabels.paired L K V H(Succ(z 2))(TypingProgram.extend D A)(TypingProgram.extend E(z 9))
  proof t ht B (z 10))):
 derives G(Or(conclusion Q tags z pd pf pb A ha t ht B proof V H L K D E (z 10))
             (conclusion Q tags z pd pf pb A ha t ht B proof V H L K D E (Succ(z 9)))).
Proof.
 pose (other:=regs 10 : derives G(Le(z 10)base)).
 assert (emit:forall J g,GradeDispatch.widen G J -> derives J(Le g base)->
   derives J(fact R(Succ W)Maximum[Succ(z 9);z 10;g])->derives J(conclusion Q tags z pd pf pb A ha t ht B proof V H L K D E g)).
 { intros J g m bound mx. eapply abstraction;[exact(m _ tagger)|exact(m _ source_bound)| |exact(m _ six)|exact(m _ labels)|
   exact(m _ vfit)|exact(m _ lfit)| |exact(m _ hfit)|exact(m _ facts)|exact mx|exact(m _ body)].
   - destruct sources as [dom tm];split;apply(move_ready G J _ _ _ _ _ m);assumption.
   - apply degree_register;[intros i;exact(m _ (regs i))|exact bound]. }
 eapply GradeDispatch.either;[apply(ArithmeticDiscreteOrder.compare G(Succ(z 9))(z 10))| |].
 - intros J m le;apply or_left, (emit J (z 10) m (m _ other)).
   exact(GradeDispatch.upper_max J W R base (Succ(z 9))(z 10) true (m _ raw)(m _ rfit)(m _ succ_bound)(m _ other)le).
 - intros J m lt;apply or_right, (emit J (Succ(z 9)) m (m _ succ_bound)).
   exact(GradeDispatch.upper_max J W R base (Succ(z 9))(z 10) false (m _ raw)(m _ rfit)(m _ succ_bound)(m _ other)
     (ArithmeticCallBounds.forget_successor _ _ _ lt)).
Qed.
Print Assumptions construct.
