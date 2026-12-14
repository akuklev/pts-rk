From PTSrk.SelfConsistency Require Import ArithmeticPolynomialTermEnvelope ArithmeticBoundedWorkerLogarithm
 ArithmeticAffineIterationEnvelope ArithmeticPairEnvelope ArithmeticReplacementCodeBudget ArithmeticCallEnvelope.
From Pi1Limits Require Export FixedDegreeAdmitStep.
Local Abbreviation fields:=RoundLogic.fields.
Local Abbreviation a:=TypingProgram.ap.
Local Abbreviation node i j A B f p x q:= (TypingProgram.node CApplication[i;j;A;B;f;x;p;q]).
Local Abbreviation D:=ArithmeticPolynomialTermEnvelope.depth.
Local Abbreviation poly:=ArithmeticBoundedWorkerLogarithm.degree.
Definition code (s:env):=
 let x:=s 0 in let xm:=s 1 in let xk:=s 2 in let u:=s 3 in
 let sx:=a(s 6)x in let hx:=a(s 9)x in
 let kn:=node(s 15)(s 15)(s 12)(s 12)(s 6)(s 8)x xk in
 let kh:=node(s 15)(s 17)(s 12)(s 13)(s 9)(s 11)x xk in
 [sx;a(s 7)xm;kn;a hx u;a(a(s 10)xm)(s 4);node(s 16)(s 16)(a(s 14)x)(a(s 14)sx)hx kh u(s 5)].
Definition static (p:FixedDegreeAdmitStock.stock):=
 let z:=FixedDegreeAdmitStock.number p in let h:=FixedDegreeAdmitStock.action p in
 [SixCode.wire(s z);Quotation.labelled(succ_row z);SixCode.certificate(succ_row z);
 SixCode.wire(FixedDegreeAdmitStock.step p);Quotation.labelled h;SixCode.certificate h;
 SixCode.wire(dom z);SixCode.wire(outer(FixedDegreeAdmitStock.pred p)(s z));SixCode.wire(FixedDegreeAdmitStock.pred p);
 nc 3;nc 12;nc 13].
Fixpoint depth xs:=match xs with []=>0 | t::ts=>Nat.max(D t)(depth ts) end.
Definition stages:=depth(code Var).
Lemma height xs j: D(nth j xs Zero)<=depth xs.
Proof. revert j;induction xs;intros [|j];cbn[nth depth];try apply PeanoNat.Nat.le_refl;try apply PeanoNat.Nat.le_max_l;
 eapply PeanoNat.Nat.le_trans;[apply IHxs|apply PeanoNat.Nat.le_max_r]. Qed.
Fixpoint polynomial t:=match t with
 | Var _ | Zero=>true |Succ t=>polynomial t |Add a b|Mul a b=>andb(polynomial a)(polynomial b)|Exp _=>false end.
Lemma witness t: polynomial t=true->{k:nat|poly t=Some k}.
Proof. induction t;cbn [polynomial poly];intro e;try discriminate;try (eexists;reflexivity);try (apply IHt,e).
 all:apply Bool.andb_true_iff in e as [a b];destruct(IHt1 a)as [i hi],(IHt2 b)as [j hj];rewrite hi,hj;eexists;reflexivity.
Qed.
Lemma cert j: {k:nat|poly(nth j(code Var)Zero)=Some k}.
Proof. apply witness;destruct j as [|[|[|[|[|[|j]]]]]];try destruct j;vm_compute;try destruct j;reflexivity. Qed.
Local Abbreviation fits:= (FixedDegreeEmitGrowth.fits stages).
Definition assign p (v:env):=fields[v 0;v 1;v 2;v 3;v 4;v 5](fun j=>nth j(static p)Zero).
Lemma exact_step p v j:subst_term(assign p v)(nth j(code Var)Zero)=FixedDegreeAdmitStep.advance p v j.
Proof. destruct j as [|[|[|[|[|[|j]]]]]];try destruct j;reflexivity. Qed.
Lemma update G p base i v (small:small_base G base)
 (c:forall j,derives G(ArithmeticPairEnvelope.envelope base(nth j(static p)Zero)))
 (w:forall j,j<6->derives G(fits base i(v j))):forall j,derives G(fits base(Succ i)(FixedDegreeAdmitStep.advance p v j)).
Proof.
 intro j;rewrite <- exact_step;destruct(cert j)as [q eq].
 apply(next_cell _ _ _ _ _ _ q eq(height _ _)small).
 intros [|[|[|[|[|[|j0]]]]]];try (apply w;lia).
 apply ArithmeticCallEnvelope.enlarge with base;[apply ArithmeticReplacementCodeBudget.input_lower|apply c].
Qed.
Print Assumptions update.
