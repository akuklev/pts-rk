From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticPolynomialTermEnvelope ArithmeticAffineIterationEnvelope ArithmeticCallSyntax ArithmeticPairEnvelope
 ArithmeticSerializationSyntax ArithmeticArgumentPruning ArithmeticBoundedDigits ArithmeticFiniteSetActions.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require GradeInduction HeadFacts.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs.
From Pi1Limits Require Export FixedDegreeEmitCircuit FixedDegreeEmitLoop.
Local Abbreviation rows:=FixedDegreeEmitNode.rows.
Local Abbreviation call:=RoundLogic.call. Local Abbreviation st:=subst_term.
Local Abbreviation rn:=rename_term.
Definition bank (e:env) j:=e(8+j).
Definition Aterm (A:expr 0):=SixCode.wire A.
Lemma lit_sub c s:st s (literal c)=literal c.
Proof. induction c;cbn [literal];[apply ArithmeticCallSyntax.numeral_subst|rewrite ArithmeticCallSyntax.pair_subst,IHc1,IHc2;reflexivity]. Qed.
Lemma A_sub A s:st s (Aterm A)=Aterm A.
Proof. apply lit_sub. Qed.
Lemma loc_sub b d x m q A g s:subst_formula s(rows b d x m q A g)=
 rows(mapped(st s)b)(st s d)(st s x)(st s m)(st s q)(st s A)(st s g).
Proof. unfold rows,RawViews.sc,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row,DegreeCaps.cap;
 cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma ex_sub b x s:subst_formula s(extra b x)=extra(mapped(st s)b)(st s x).
Proof. unfold extra,rawrow;cbn [subst_formula];rewrite ArithmeticSerializationSyntax.certificate_subst,fact_subst;reflexivity. Qed.
Lemma lev_sub b i x s:subst_formula s(level b i x)=level(st s b)(st s i)(st s x).
Proof. unfold level,FixedDegreeEmitGrowth.fits,ArithmeticPairEnvelope.envelope,logsize;
 cbn [subst_formula subst_term];rewrite ArithmeticAffineIterationEnvelope.value_subst;
 unfold rate,ArithmeticPolynomialTermEnvelope.affine_rate;rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.

Definition live A (e:env) i x m q :=
 And(level(e 7)i x)(And(level(e 7)i m)(And(level(e 7)i q)
 (And(rows(bank e)(e 6)x m q(Aterm A)(numeral 3))(extra(bank e)x)))).
Definition body A:=live A (tailvars 4)(Var 2)(Var 3)(Var 0)(Var 1).
Definition carries A (e:env) i x:=RoundLogic.locals 2 (e 1)(body A)[i;x]e.
Definition label A:=carries A (tailvars 2)(Var 0)(Var 1).
Definition edge:=Eq(Var 2)(TypingProgram.ap (Var 6)(Var 1)).
Lemma edge_exact e i x y:call edge[i;x;y]e=Eq y(TypingProgram.ap (e 3)x).
Proof. reflexivity. Qed.
Lemma live_exact A e i x m q:call(body A)[m;q;i;x]e=live A e i x m q.
Proof. unfold call,body,live;cbn [subst_formula];rewrite !lev_sub,loc_sub,ex_sub,A_sub;reflexivity. Qed.
Lemma label_exact A e i x:call(label A)[i;x]e=carries A e i x.
Proof. unfold call,label,carries;rewrite locals_sub;reflexivity. Qed.
Lemma small_body A:bounded(body A).
Proof. unfold body,live,rows,extra,RawViews.sc,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row,DegreeCaps.cap,rawrow;
 repeat first [apply fact_bounded|apply ArithmeticSerializationSyntax.certificate_bounded|apply bounded_and|solve [constructor]]. Qed.
Lemma small_label A:bounded(label A).
Proof. apply locals_bounded,small_body. Qed.
Lemma put G A e i x m q (mb:derives G(Le m(e 1)))(qb:derives G(Le q(e 1)))(row:derives G(live A e i x m q)):
 derives G(call(label A)[i;x]e).
Proof. rewrite label_exact;eapply(introduce _ _ _ _ _ _ (RoundLogic.fields[m;q]Var)).
 - intros [|[|j]] h;try lia;assumption.
 - change (derives G(call(body A)[m;q;i;x]e));rewrite live_exact;exact row.
Qed.
Definition read G A e i x Z (h:derives G(call(label A)[i;x]e))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall m q,
 derives J(live A(mapped(rn f)e)(rn f i)(rn f x)m q)->derives J(rename_formula f Z)):derives G Z.
Proof. rewrite label_exact in h;eapply(eliminate _ _ _ _ _ _ _ h);intros J f move v _ rr.
 change (derives J(call(body A)[v 0;v 1;rn f i;rn f x](mapped(rn f)e)))in rr;rewrite live_exact in rr;eapply go;eassumption. Defined.
