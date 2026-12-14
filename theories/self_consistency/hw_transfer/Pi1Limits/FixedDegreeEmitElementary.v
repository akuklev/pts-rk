(** Extract an ordinary EA growth bound. Its iterate count is the height
    of a fixed term determined before the object index N is introduced. *)
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAffineIterationEnvelope
 ArithmeticPolynomialTermEnvelope ArithmeticSerializationBounds ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticTypedVariable.
From ManuscriptHigherApplication Require BudgetShift.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTerminal Require ObserverRows.
From Pi1Limits Require Export FixedDegreeEmitGround.
Local Abbreviation st:=subst_term.
Lemma stationary t (stable:shift_term t=t):forall f,st f t=t.
Proof. unfold shift_term in stable;induction t;intro f;cbn [rename_term subst_term] in *;try injection stable;intros;
 try reflexivity;try congruence;try(exfalso;lia);f_equal;auto. Qed.
Lemma cap_sub n sigma:st sigma(RawServices.price(RawServices.natural n))=RawServices.price(RawServices.natural n).
Proof. apply ArithmeticCallSyntax.numeral_subst. Qed.
Lemma max_sub a b sigma:st sigma(RawServices.price(RawServices.maximum a b))=RawServices.price(RawServices.maximum a b).
Proof. change(st sigma(Workspace.price(numeral(Nat.max a b)))=Workspace.price(numeral(Nat.max a b))).
 unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_subst,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma shift_sub {n}(t:Term nat n) f:st f(RawServices.shift_fee t)=RawServices.shift_fee t.
Proof. induction t;cbn [RawServices.shift_fee subst_term];unfold RawServices.address,AgreementNames.quoted_term;
 rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite !ArithmeticCallSyntax.numeral_subst,!lit_sub,?cap_sub,?IHt1,?IHt2;reflexivity. Qed.
Lemma cut_sub {n}(t:Term nat n) u f:st f(FixedDegreeEmitCut.fee t u)=FixedDegreeEmitCut.fee t(st f u).
Proof. induction t;cbn [FixedDegreeEmitCut.fee subst_term];unfold FixedDegreeEmitCut.ask,AgreementNames.quoted_term;
 rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite !ArithmeticCallSyntax.numeral_subst,!lit_sub,?cap_sub,?IHt1,?IHt2;reflexivity. Qed.
Lemma base_sub S0 d f:st f(At.base S0 d)=At.base S0 d.
Proof. unfold At.base,padded,ObserverRows.sum,At.initial_fields;cbn [fold_right subst_term];
 unfold Aterm,SixCode.wire,Quotation.labelled;rewrite !lit_sub,!ArithmeticCallSyntax.numeral_subst;
 rewrite !(stationary _ (BudgetShift.certificate _ _ _ _ _ _) f);reflexivity. Qed.
Lemma v_sub S0 d N f:st f(At.top_at S0 d N)=At.top_at S0 d(st f N).
Proof. unfold At.top_at,ceil,FixedDegreeEmitGrowth.size,logsize;cbn [subst_term];
 rewrite ArithmeticAffineIterationEnvelope.value_subst,base_sub;unfold rate,ArithmeticPolynomialTermEnvelope.affine_rate;
 rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma sum_sub xs f:st f(ObserverRows.sum xs)=ObserverRows.sum(map(st f)xs).
Proof. induction xs;cbn [ObserverRows.sum fold_right map subst_term] in *;congruence. Qed.
Lemma node_sub V f:st f(node_room V)=node_room(st f V).
Proof. apply ArithmeticTermTowerBounds.iterate_subst. Qed.
Local Opaque node_room RawServices.shift_fee FixedDegreeEmitCut.fee ArithmeticSerializationBounds.limit At.top_at
 At.zero_job At.succ_job ArithmeticTermTowerBounds.iterate RawServices.price AgreementNames.quoted_term numeral.
Lemma number_sub S0 d lo hi N f:st f(At.room S0 d lo hi N)=At.room S0 d lo hi(st f N).
Proof. unfold At.room;rewrite sum_sub;apply f_equal;unfold At.prices;cbn [map];
 unfold SixCode.wire;
 rewrite !ArithmeticCallSyntax.numeral_subst,!ArithmeticSerializationBounds.limit_subst,!lit_sub,!shift_sub,cap_sub,max_sub,node_sub,cut_sub,!v_sub;reflexivity. Qed.
Lemma image_sub {n}(t:Term nat n) k u f:st f(image t k u)=image t k(st f u).
Proof. revert k;induction t;intro k;cbn [image];try match goal with |-context[Nat.eqb ?a ?b]=>destruct(Nat.eqb a b)end;
 try (rewrite ArithmeticTypedVariable.unary_subst;unfold nc;rewrite lit_sub);
 try (unfold binary;rewrite ArithmeticTypedVariable.unary_subst,ArithmeticCallSyntax.pair_subst,IHt1,IHt2);
 reflexivity. Qed.
Local Transparent AgreementNames.quoted_term.
Lemma open_sub {n}(t:Term nat n) k u f:st f(FixedDegreeEmitOpen.room t k u)=FixedDegreeEmitOpen.room t k(st f u).
Proof. revert k;induction t;intro k;cbn [FixedDegreeEmitOpen.room subst_term];unfold FixedDegreeEmitOpen.address,AgreementNames.quoted_term;
 rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite !ArithmeticCallSyntax.numeral_subst,!lit_sub,image_sub,?cap_sub,?IHt1,?IHt2;reflexivity. Qed.
Lemma cell_sub F B (p:FixedDegreeEmitPort.port F B) V f:st f(cells p V)=cells p(st f V).
Proof. unfold cells;cbn [subst_term];rewrite(stationary _ (static_ren p S)),image_sub;reflexivity. Qed.
Lemma operator_sub F B (p:FixedDegreeEmitPort.port F B) N f:
 st f(FixedDegreeEmitUnary.room p N)=FixedDegreeEmitUnary.room p(st f N).
Proof. unfold FixedDegreeEmitUnary.room;rewrite sum_sub;apply f_equal;unfold FixedDegreeEmitUnary.prices;cbn [map];unfold SixCode.wire;
 rewrite number_sub,!ArithmeticCallSyntax.numeral_subst,!ArithmeticSerializationBounds.limit_subst,lit_sub,shift_sub,!cap_sub,max_sub,
 ArithmeticTermTowerBounds.iterate_subst,cell_sub,open_sub,!v_sub;reflexivity. Qed.
Definition tower(P:term->term):=ArithmeticTermTowerBounds.height(P(Var 0)).
Lemma bound G P N (uniform:forall t f,st f(P t)=P(st f t)):
 derives G(Le(P N)(ArithmeticTermTowerBounds.iterate(tower P)N)).
Proof. pose proof(ArithmeticTermTowerBounds.expression_bound (P(Var 0)) G (fun _=>N) N (fun _=>reflexive _ _)) as h;
 rewrite uniform in h;exact h. Qed.
Definition numeral_bound G N:=bound G (FixedDegreeEmitNumeral.room constants) N
 (number_sub _ _ _ _).
Definition operator_bound F B (p:FixedDegreeEmitPort.port F B) G N:=
 bound G (FixedDegreeEmitUnary.room p) N (operator_sub _ _ p).
Print Assumptions numeral_bound.
Print Assumptions operator_bound.
