From PTSrk.SelfConsistency Require Import ArithmeticSerializationSyntax ArithmeticAffineIterationEnvelope ArithmeticCallSyntax ArithmeticPairEnvelope
 ArithmeticPolynomialTermEnvelope ArithmeticSerializationBounds ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticFiniteSetActions.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs AgreementScope.
From Pi1Limits Require Export FixedDegreeEmitSyntax.
Local Abbreviation fee:=FixedDegreeEmitCut.fee.
Local Abbreviation rows:=FixedDegreeEmitNode.rows.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=FixedDegreeQuoteRoom.rawrow.
Local Abbreviation cap:=ArithmeticSerializationBounds.limit.
Local Abbreviation env0:=ArithmeticPairEnvelope.envelope.
Definition arrow A:=TypingProgram.prod(nc 3)(nc 3)(Aterm A)(Aterm A).
Lemma room_ren {n}(t:Term nat n) u f:rn f(fee t u)=fee t(rn f u).
Proof. induction t;cbn [fee rename_term];unfold FixedDegreeEmitCut.ask;rewrite ArithmeticCallSyntax.invoke_rename;unfold AgreementNames.quoted_term;
 cbn [map rename_term];rewrite ?IHt1,?IHt2,?ArithmeticCallSyntax.numeral_rename,!AgreementOriginalInputs.literal_ren;
 try reflexivity;apply f_equal;apply ArithmeticCallSyntax.numeral_rename. Qed.
Lemma ceil_ren b i f:rn f(ceil b i)=ceil(rn f b)(rn f i).
Proof. unfold ceil,FixedDegreeEmitGrowth.size,logsize;cbn [rename_term];rewrite ArithmeticAffineIterationEnvelope.value_rename;
 unfold rate,ArithmeticPolynomialTermEnvelope.affine_rate;rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma rows_ren b d x m q A g f:rename_formula f(rows b d x m q A g)=
 rows(mapped(rn f)b)(rn f d)(rn f x)(rn f m)(rn f q)(rn f A)(rn f g).
Proof. unfold rows,RawViews.sc,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row,DegreeCaps.cap;
 cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma extra_ren b x f:rename_formula f(extra b x)=extra(mapped(rn f)b)(rn f x).
Proof. unfold extra,raw;cbn [rename_formula];rewrite ArithmeticSerializationSyntax.certificate_rename,fact_rename;reflexivity. Qed.
Lemma arrow_ren A f:rn f(arrow A)=arrow A.
Proof. unfold arrow;change (TypingProgram.prod(nc 3)(nc 3)(rn f(Aterm A))(rn f(Aterm A))=
 TypingProgram.prod(nc 3)(nc 3)(Aterm A)(Aterm A));unfold Aterm,SixCode.wire;rewrite AgreementOriginalInputs.literal_ren;reflexivity. Qed.
Record ready A G (e:env):Type:=Ready {
 models:derives G(Bank.models(bank e));
 func:derives G(rows(bank e)(e 6)(e 3)(e 4)(e 5)(arrow A)(numeral 4));
 cert:derives G(extra(bank e)(e 3));
 numrow:derives G(raw Natural[nc 3;numeral 3](bank e));
 maxrow:derives G(raw Maximum[numeral 4;numeral 3;numeral 4](bank e));
 small:small_base G(e 7);
 fixed_inputs:forall j,derives G(env0(e 7)(nth j [Aterm A;e 3;e 4;e 5;e 6] (Aterm A)));
 top:derives G(Le(ceil(e 7)(e 0))(e 1));
 writer:widths G(bank e)(node_room(e 1));
 coder:derives G(Le(cap(e 1))(bank e 0));
 cutter:derives G(Le(fee(PassMachine.full A)(e 1))(bank e 0))
}.
Arguments models {_ _ _} _. Arguments func {_ _ _} _. Arguments cert {_ _ _} _.
Arguments numrow {_ _ _} _. Arguments maxrow {_ _ _} _. Arguments small {_ _ _} _.
Arguments fixed_inputs {_ _ _} _ _. Arguments top {_ _ _} _. Arguments writer {_ _ _} _ _ _.
Arguments coder {_ _ _} _. Arguments cutter {_ _ _} _.
Lemma move A : FixedDegreeEmitLoop.carry (ready A).
Proof. intros G J f mv e r;constructor.
 - pose proof(mv _ (models r))as h;rewrite Actions.models_ren in h;exact h.
 - pose proof(mv _ (func r))as h;rewrite rows_ren,arrow_ren in h;exact h.
 - pose proof(mv _ (cert r))as h;rewrite extra_ren in h;exact h.
 - pose proof(mv _ (numrow r))as h;unfold raw in h;rewrite fact_rename in h;exact h.
 - pose proof(mv _ (maxrow r))as h;unfold raw in h;rewrite fact_rename in h;exact h.
 - exact(mv _ (small r)).
 - intro j;pose proof(mv _ (fixed_inputs r j)) as h;destruct j as [|[|[|[|[|[|j]]]]]];cbn [nth] in *;try exact h;
   unfold env0 in h;cbn [rename_formula rename_term] in h;unfold Aterm,SixCode.wire in h;
   rewrite AgreementOriginalInputs.literal_ren in h;exact h.
 - pose proof(mv _ (top r))as h;cbn [rename_formula] in h;rewrite ceil_ren in h;exact h.
 - intros j hj;pose proof(mv _ (writer r j hj))as h;cbn [rename_formula] in h;unfold node_room in h;
   rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(mv _ (coder r))as h;cbn [rename_formula] in h;rewrite ArithmeticSerializationBounds.limit_rename in h;exact h.
 - pose proof(mv _ (cutter r))as h;cbn [rename_formula] in h;rewrite room_ren in h;exact h.
Defined.
