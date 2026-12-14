From Stdlib Require Import Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticProductComparison ArithmeticSuccessorDeductions ArithmeticPolynomialTermEnvelope ArithmeticBoundedWorkerLogarithm
 ArithmeticAffineIterationEnvelope ArithmeticReplacementCodeBudget ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallSyntax ArithmeticTermTowerBounds
 ArithmeticSerializationBounds ArithmeticArgumentPruning ArithmeticAdditionOrder ArithmeticNumeralDeductions.
From ManuscriptArithmeticTerminal Require ObserverRows.
From Pi1Limits Require Export FixedDegreeEmitGrowth FixedDegreeEmitNode.
Local Abbreviation fields:=RoundLogic.fields.
Local Abbreviation depth:=ArithmeticPolynomialTermEnvelope.depth.
Local Abbreviation poly:=ArithmeticBoundedWorkerLogarithm.degree.
Local Abbreviation st:=subst_term.
Definition kt:=key (Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Definition at0:=full (Var 0)(Var 1).
Definition k:=Nat.max(depth kt)(depth at0).
Lemma polyk:{d:nat | poly kt=Some d}.
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma polya:{d:nat | poly at0=Some d}.
Proof. eexists;vm_compute;reflexivity. Qed.
Definition level b i:=FixedDegreeEmitGrowth.fits k b i.
Definition ceil b i:=FixedDegreeEmitGrowth.size k b i.
Lemma on_key G b i A fn kf x q (small:small_base G b)
 (all:forall j,derives G(level b i(fields[A;fn;kf;x;q](fun _=>x)j))):
 derives G(level b (Succ i)(key A fn kf x q)).
Proof. destruct polyk as [d pd];exact(next_cell kt k b i G _ d pd (Nat.le_max_l _ _) small all). Qed.
Lemma on_app G b i f x (small:small_base G b) (ff:derives G(level b i f))(xx:derives G(level b i x)):
 derives G(level b(Succ i)(full f x)).
Proof. destruct polya as [d pd];eapply(next_cell at0 k b i G (fields[f;x](fun _=>x)) d pd (Nat.le_max_r _ _) small).
 intros [|[|j]];assumption. Qed.
Definition padded xs:=Add(ObserverRows.sum xs)(numeral 16).
Lemma initial G xs i : derives G(ArithmeticPairEnvelope.envelope(padded xs)(nth i xs Zero)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,ObserverRows.at_sum|
 apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. Qed.
Lemma five G xs:small_base G(padded xs).
Proof. eapply transitive;[apply (ArithmeticNumeralDeductions.order 16 5);lia|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma static G b x i (p:derives G(ArithmeticPairEnvelope.envelope b x)):derives G(level b i x).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|exact p]. Qed.
Definition bt:=bill (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7).
Definition node_room V:=ArithmeticTermTowerBounds.iterate (ArithmeticTermTowerBounds.height bt) V.
Definition cut_room {n}(t:Term nat n) V:=fee t V.
Lemma pay_node G V d A f m kf x y q
 (bounds:forall j,derives G(Le(fields[d;A;f;m;kf;x;y;q](fun _=>x)j)V)):
 derives G(Le(bill d A f m kf x y q)(node_room V)).
Proof. exact(ArithmeticTermTowerBounds.expression_bound bt G (fields[d;A;f;m;kf;x;y;q](fun _=>x)) V bounds). Qed.
Lemma term_mono t G (a b:env)(le:forall j,derives G(Le(a j)(b j))):derives G(Le(st a t)(st b t)).
Proof. induction t;cbn [subst_term];first [apply le|apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone;assumption|
 apply ArithmeticAdditionOrder.monotone;assumption|apply ArithmeticProductComparison.monotone;assumption|apply ArithmeticExponentLaws.monotone;assumption]. Defined.
Lemma cut_mono {n}(t:Term nat n) G u V (pay:derives G(Le u V)):derives G(Le(fee t u)(fee t V)).
Proof.
 induction t;cbn [fee];apply ArithmeticAdditionOrder.monotone;
 try apply reflexive;try (apply ArithmeticAdditionOrder.monotone;assumption);
 unfold ask;
 match goal with |-derives _ (Le(invoke Substitute[?n;u;?t;_])_) =>
 apply(term_mono (invoke Substitute[Var 0;Var 1;Var 2;Var 2]) G
 (fields[n;u;t](fun _=>u))(fields[n;V;t](fun _=>V)));
 intros [|[|[|j]]];first[apply reflexive|exact pay] end.
Defined.
Print Assumptions on_key.
Print Assumptions pay_node.
