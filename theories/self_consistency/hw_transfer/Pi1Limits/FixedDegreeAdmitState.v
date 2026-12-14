From PTSrk.SelfConsistency Require Import ArithmeticSerializationSyntax ArithmeticAffineIterationEnvelope ArithmeticPolynomialTermEnvelope
 ArithmeticPairEnvelope ArithmeticCallSyntax ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From Pi1Limits Require Export FixedDegreeAdmitBudget FixedDegreeAdmitGrowth FixedDegreeAdmitSeed.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Local Opaque stages.
Local Abbreviation fits:=(FixedDegreeEmitGrowth.fits stages).
Local Abbreviation fields:=RoundLogic.fields. Local Abbreviation call:=RoundLogic.call.
Definition regs x a b c d e:=fields[x;a;b;c;d;e](fun _=>x).
Definition banks(e:env)i:=e(5+i).
Definition pack6 (f:nat->formula):=And(f 0)(And(f 1)(And(f 2)(And(f 3)(And(f 4)(f 5))))).
Lemma pack G f (h:forall j,j<6->derives G(f j)):derives G(pack6 f).
Proof. unfold pack6;repeat first[apply h;lia|apply and_intro]. Qed.
Lemma slot G f j(h:derives G(pack6 f))(k:j<6):derives G(f j).
Proof. destruct j as [|[|[|[|[|[|j]]]]]];try lia;
 first[exact h|apply(and_left _ _ _ h)|apply(and_left _ _ _(and_right _ _ _ h))|
 repeat match type of h with derives _ (And _ _) => apply and_right in h end;exact h|
 unfold pack6 in h;repeat first [exact h|exact(and_left _ _ _ h)|apply and_right in h] ]. Qed.
Definition level_sub b i x s:subst_formula s(fits b i x)=fits(st s b)(st s i)(st s x).
Proof. generalize stages;intros k;unfold FixedDegreeEmitGrowth.fits,ArithmeticPairEnvelope.envelope,logsize;
 cbn [subst_formula subst_term];rewrite ArithmeticAffineIterationEnvelope.value_subst;
 unfold rate,ArithmeticPolynomialTermEnvelope.affine_rate;rewrite !ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Section Fixed.
Variable p:FixedDegreeAdmitStock.stock.
Variable padding:nat.
Local Abbreviation d:=(numeral(FixedDegreeAdmitSeed.degree p padding)).
Definition live (e:env)i v:=And(pack6(fun j=>fits(e 4)i(v j)))(joint p(banks e)d v).
Definition body:=live(tailvars 7)(Var 5)(regs(Var 6)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)).
Definition label:=RoundLogic.locals 5 (Var 3)body[Var 0;Var 1](tailvars 2).
Lemma body_exact e i x a b c l k:call body[a;b;c;l;k;i;x]e=live e i(regs x a b c l k).
Proof.
 unfold body,live,call,pack6,joint;cbn [subst_formula].
 rewrite !level_sub,!loc_sub,!ex_sub. unfold guard;rewrite ?FixedDegreeAdmitBudget.ap_sub.
 unfold SixCode.wire;repeat rewrite lit_sub;rewrite !ArithmeticCallSyntax.numeral_subst;reflexivity.
Qed.
Lemma label_exact e i x:call label[i;x]e=RoundLogic.locals 5(e 1)body[i;x]e.
Proof. unfold call,label;rewrite locals_sub;reflexivity. Qed.
Lemma small:ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.bounded label.
Proof. apply locals_bounded;unfold body,live,pack6,joint,FixedDegreeEmitNode.rows,extra,RawViews.sc,CertificateLabels.paired,
 GradeInduction.typed,CertificateLabels.row,DegreeCaps.cap,rawrow;
 repeat first [apply fact_bounded|apply ArithmeticSerializationSyntax.certificate_bounded|apply bounded_and|solve[constructor]]. Qed.
Definition context_edge:=FixedDegreeEmitSyntax.edge.
Lemma put G e i v (visible:forall j,j<6->derives G(Le(v j)(e 1)))(ok:derives G(live e i v)):
 derives G(call label[i;v 0]e).
Proof. rewrite label_exact;eapply(introduce _ _ _ _ _ _ (fun j=>v(S j))).
 - intros j h;apply visible;lia.
 - change(derives G(call body[v 1;v 2;v 3;v 4;v 5;i;v 0]e));rewrite body_exact;exact ok.
Qed.
Definition read G e i x Z (ok:derives G(call label[i;x]e))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a b c l k,
 derives J(live(mapped(rn f)e)(rn f i)(regs(rn f x)a b c l k))->derives J(rename_formula f Z)):derives G Z.
Proof. rewrite label_exact in ok;eapply(eliminate _ _ _ _ _ _ _ ok);intros J f m v _ z.
 change(derives J(call body[v 0;v 1;v 2;v 3;v 4;rn f i;rn f x](mapped(rn f)e)))in z;rewrite body_exact in z;
 eapply use;eassumption. Defined.
End Fixed.
