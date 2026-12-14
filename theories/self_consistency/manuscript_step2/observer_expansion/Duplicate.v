(** Demand-sensitive inverse substitution in the duplicating application.
    The head demand and the complete argument domain come from the one
    checked contractum. No bank or observation on the body is an input. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export OriginalApp Payments.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCheckerFacts ArithmeticCallBounds
 ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticFormulaActions
 ArithmeticStrongInduction ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation row V H := (fact H(Succ V)).
Local Abbreviation var:=(unary TVar).
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation cv:=(atom CVar).
Local Abbreviation absw:=(unary CAbstraction).
Definition middle B:=iterate 500 B.
Definition allowance B:=middle (BankSyntax.limit (middle B)).
Definition size B:=middle (allowance B).
Definition slots (z:nat->term) B V R m H := fun i:nat=>match i with
 |0=>middle B|1=>V|2=>H|3=>z 0|4=>cell(z 1)(pair_term(pair_term(z 6)(z 5))(z 6))
 |5=>var(z 3)|6=>R|_=>m end.
Local Abbreviation demand z := (pair_term (z 6)(z 5)).
Local Abbreviation bankcode z := (pair_term(demand z)(z 6)).
Local Abbreviation prooflist z := (pair_term(z 7)(z 8)).
Local Abbreviation env z := (cell(z 1)(bankcode z)).
Local Abbreviation x z := (var(z 3)).
Local Abbreviation body z := (app(x z)(x z)).
Definition caps G B (z:nat->term):=forall i,derives G(Le(z i)B).
Local Ltac expr G B z f template :=
 eapply transitive;[exact(expression_bound template G z B f)|apply (height_monotone _ 500);vm_compute;lia].
Local Ltac raw_expr G B z f :=
 first[expr G B z f (env Var)|expr G B z f (bankcode Var)|expr G B z f (prooflist Var)|
 expr G B z f (demand Var)|expr G B z f (x Var)|expr G B z f (body Var)|
 expr G B z f (lam (Var 2)(body Var))|expr G B z f (atom CVar)|
 eapply transitive;[apply f|apply (increasing 500)]].
Lemma source_ready G B V R m H z (fit:caps G B z)(md:derives G(ObservationProgram.model V R m H))
 (space:derives G(Le(size B)V)):derives G(valid(slots z B V R m H)).
Proof. unfold valid,slots, bound;apply and_intro;[exact md|].
 apply and_intro;[eapply transitive;[apply (increasing 500)|exact space]|].
 repeat (apply and_intro;[raw_expr G B z fit|]);raw_expr G B z fit.
Qed.
Lemma variable_from_member G B V R m H z q (fit:caps G B z)(md:derives G(ObservationProgram.model V R m H))
 (space:derives G(Le(size B)V))(idx:derives G(fact R m Natural[z 3;Zero]))
 (qfit:derives G(Le q(middle B)))(hereq:derives G(row V H Maximum[bankcode z;q])):
 derives G(observes V H (z 0)(env z)(x z)q cv).
Proof.
 assert (width:room G V (middle B)).
 { eapply transitive;[apply monotone;apply raw_fit,reflexive|eapply transitive;[apply (increasing 500)|exact space]]. }
 assert(lookup:derives G(row V H Lookup[env z;Zero;q])).
 { eapply Rows.lookup_at_zero;[exact md|exact width| |exact hereq]. cbn[fits];repeat split;first[exact qfit|raw_expr G B z fit|exact tt]. }
 eapply Rows.variable;[exact md|exact width| |exact lookup|exact idx].
 cbn[fits];repeat split;first[exact qfit|apply zero|raw_expr G B z fit|exact tt].
Qed.
Lemma pay_tail G B V R m H z (fit:caps G B z)(md:derives G(ObservationProgram.model V R m H))
 (space:derives G(Le(size B)V))(idx:derives G(fact R m Natural[z 3;Zero])):
 derives G(payable(slots z B V R m H)(z 6)).
Proof. apply make_pay;intros J f t mv tf hit.
 pose proof(mv _ md) as m1;rewrite ArgumentSelection.model_rename in m1.
 pose proof(mv _ space) as w;cbn [rename_formula] in w.
 pose proof(mv _ idx) as ix;rewrite fact_rename in ix;cbn[map rename_term] in ix.
 pose(v:=act f z). assert(h:caps J (rn f B) v) by (intro i;exact(mv _ (fit i))).
 assert(w1:derives J(Le(size(rn f B))(rn f V))).
 { unfold size,allowance,middle in *;rewrite !iterate_rename,lim_ren,iterate_rename in w;exact w. }
 assert(base:derives J(Le t(middle(rn f B)))).
 { change (derives J(Le t(rn f (iterate 500 B)))) in tf;rewrite iterate_rename in tf;exact tf. }
 eapply (variable_from_member J (rn f B) _ _ _ _ v t h m1 w1 ix base).
 eapply (Rows.tail_member _ _ _ _ _ (middle(rn f B)));[exact m1| | |exact hit].
 - eapply transitive;[apply monotone;apply raw_fit,reflexive|eapply transitive;[apply (increasing 500)|exact w1]].
 - cbn[fits];repeat split;first[exact base|raw_expr J (rn f B) v h|exact tt].
Qed.
Lemma size_ren B f: rn f(size B)=size(rn f B).
Proof. unfold size,allowance,middle;rewrite !iterate_rename,lim_ren,iterate_rename;reflexivity. Qed.
Lemma final_rows G B V R m H z ds (fit:caps G B z)(md:derives G(ObservationProgram.model V R m H))
 (space:derives G(Le(size B)V))(small:derives G(Le ds(BankSyntax.limit(middle B))))
 (domain:derives G(row V H Context[z 6]))(dom1:derives G(row V H Context[bankcode z]))
 (children:derives G(row V H Children[z 0;z 1;z 4;bankcode z;prooflist z]))
 (fn:derives G(observes V H(z 0)(env z)(x z)(demand z)cv))
 (argv:derives G(row V H Children[z 0;env z;x z;z 6;ds])):
 derives G(expanded V H(z 0)(z 1)(z 2)(body z)(z 4)(z 5)).
Proof.
 assert(lift0:forall t,derives G(Le t(middle B))->derives G(Le t(allowance B))).
 { intros t ht;eapply transitive;[apply raw_fit;exact ht|apply (increasing 500)]. }
 assert(hds:derives G(Le ds(allowance B))) by (eapply transitive;[exact small|apply (increasing 500)]).
 assert(obs0:derives G(observes V H(z 0)(env z)(body z)(z 5)(pair_term(z 6)(pair_term cv ds)))).
 { apply (Rows.application _ _ _ _ _ (allowance B) md space);[|exact domain|exact fn|exact argv].
   cbn[fits];repeat split;first[exact hds|apply lift0;raw_expr G B z fit|exact tt]. }
 assert(f2:fits G (BankSyntax.limit(middle B))[z 6;ds]).
 { cbn[fits];repeat split;first[exact small|apply raw_fit;raw_expr G B z fit|exact tt]. }
 eapply (Redex.graft _ _ _ _ _ (allowance B) _ _ _ _ _ _ (bankcode z)(pair_term(z 6)(pair_term cv ds))(prooflist z) md space);
 [|exact dom1|exact children|exact obs0].
 cbn[fits];repeat split;first[apply lift0;raw_expr G B z fit|
 Rows.charge G (BankSyntax.limit(middle B)) [z 6;ds] f2 (pair_term(Var 0)(pair_term (atom CVar)(Var 1)))|
 Rows.charge G (BankSyntax.limit(middle B)) [z 6;ds] f2 (absw(pair_term(Var 0)(pair_term (atom CVar)(Var 1))))|exact tt].
Qed.
Lemma rebuilt G B V R m H z (fit:caps G B z)(md:derives G(ObservationProgram.model V R m H))
 (space:derives G(Le(size B)V))(idx:derives G(fact R m Natural[z 3;Zero]))
 (token0:derives G(row V H Scope[z 5]))(domain:derives G(row V H Context[z 6]))
 (operand:derives G(observes V H(z 0)(z 1)(z 4)(demand z)(z 7)))
 (tail:derives G(row V H Children[z 0;z 1;z 4;z 6;z 8])):
 derives G(expanded V H(z 0)(z 1)(z 2)(body z)(z 4)(z 5)).
Proof.
 assert(width:room G V(middle B)).
 { eapply transitive;[apply monotone;apply raw_fit,reflexive|eapply transitive;[apply (increasing 500)|exact space]]. }
 assert(tok:derives G(row V H Scope[demand z])).
 { apply (OriginalApp.arrow _ _ _ _ _ _ _ md token0 domain).
   eapply transitive;[expr G B z fit (invoke Scope [demand Var])|eapply transitive;[apply (increasing 500)|exact width]]. }
 assert(dom1:derives G(row V H Context[bankcode z])).
 { apply (Rows.cons_domain _ _ _ _ _ (middle B) md width);[|exact tok|exact domain].
   cbn[fits];repeat split;first[raw_expr G B z fit|exact tt]. }
 assert(children:derives G(row V H Children[z 0;z 1;z 4;bankcode z;prooflist z])).
 { apply (Rows.cons_args _ _ _ _ _ (middle B) md width);[|exact operand|exact tail].
   cbn[fits];repeat split;first[raw_expr G B z fit|exact tt]. }
 assert(fn:derives G(observes V H(z 0)(env z)(x z)(demand z)cv)).
 { apply(variable_from_member _ _ _ _ _ _ z _ fit md space idx);[raw_expr G B z fit|].
   apply(Rows.head_member _ _ _ _ _ (middle B) md width);cbn[fits];repeat split;first[raw_expr G B z fit|exact tt]. }
 pose(setup:=source_ready _ _ _ _ _ _ z fit md space).
 eapply ex_elim;[eapply (Payments.construct _ (slots z B V R m H)(z 6) setup);
 [change (derives G(Le(z 6)(middle B)));raw_expr G B z fit|exact domain|exact(pay_tail _ _ _ _ _ _ z fit md space idx)]|].
 unfold shift_formula;rewrite expanded_ren.
 match goal with |-derives (?P::map _ ?C) _=>pose(mv:=under_binder C P);pose(h:=here (map shift_formula C) P) end.
 pose(v:=act S z). match type of h with derives ?J _=>assert(f:caps J (rn S B) v) by (intro i;exact(mv _ (fit i))) end.
 pose proof(mv _ space) as w;cbn[rename_formula] in w;rewrite size_ren in w.
 pose proof(mv _ md) as m1;rewrite ArgumentSelection.model_rename in m1.
 eapply (final_rows _ _ _ _ _ _ v (Var 0) f m1 w).
 - pose proof(and_left _ _ _ h) as cap;match type of cap with derives ?J _=>change (derives J (Le(Var 0)(BankSyntax.limit(rn S(middle B))))) in cap end.
   unfold middle in cap;rewrite iterate_rename in cap;exact cap.
 - pose proof(mv _ domain) as p;rewrite fact_rename in p;exact p.
 - pose proof(mv _ dom1) as p;rewrite fact_rename in p;exact p.
 - pose proof(mv _ children) as p;rewrite fact_rename in p;exact p.
 - pose proof(mv _ fn) as p;unfold observes in p;rewrite fact_rename in p;exact p.
 - exact(and_right _ _ _ (and_right _ _ _ h)).
Qed.
Definition inputs (a E A j u q xs df ds:term) i:= match i:nat with
 |0=>a|1=>E|2=>A|3=>j|4=>u|5=>q|6=>xs|7=>df|_=>ds end.
Lemma grow G B:derives G(Le B(size B)).
Proof. eapply transitive;[apply(increasing 500)|].
 eapply transitive;[apply raw_fit,reflexive|].
 eapply transitive;[apply(increasing 500)|apply(increasing 500)]. Qed.
Theorem from_contractum G W R V H T K B a E A j u y q d
 (raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (incoming:derives G(ObservationProgram.model V R(Succ W)H))
 (outgoing:derives G(ObservationProgram.model T R(Succ W)K))
 (fit:derives G(Le V B))(ann:derives G(Le A B))(index:derives G(Le j B))
 (price:derives G(Le(size B)T))(idx:derives G(row W R Natural[j;Zero]))
 (cut:derives G(row W R Substitute[Zero;u;app(var j)(var j);y]))
 (typed:derives G(row V H Scope[q]))(checked:derives G(observes V H a E y q d)):
 derives G(expanded T K a E A (app(var j)(var j))u q).
Proof.
 assert(checked':derives G(observes V H a E(app u u)q d)).
 { apply(ArithmeticFactTransport.transport _ _ _ _ [a;E;y;q;d]);[|exact checked].
   repeat split;first[apply eq_reflexivity|apply symmetry;exact(contractum _ _ _ _ _ _ raw idx cut)|exact(contractum _ _ _ _ _ _ raw idx cut)|exact tt]. }
 pose(le:=transitive _ _ _ _ fit (transitive _ _ _ _ (grow G B) price)).
 eapply (application_parts _ _ _ _ _ _ _ _ _ _ _ _ incoming checked').
 intros J f xs df ds mv dom0 fun0 args0;rewrite expanded_ren.
 pose proof(mv _ incoming) as m0;rewrite ArgumentSelection.model_rename in m0.
 pose proof(mv _ outgoing) as m1;rewrite ArgumentSelection.model_rename in m1.
 pose proof(mv _ idx) as ix;rewrite fact_rename in ix;cbn [map rename_term] in ix.
 pose proof(mv _ typed) as token0;rewrite fact_rename in token0;cbn [map] in token0.
 pose proof(mv _ price) as space;cbn[rename_formula] in space;rewrite size_ren in space.
 pose (z:=inputs (rn f a)(rn f E)(rn f A)(rn f j)(rn f u)(rn f q) xs df ds).
 assert(h:caps J (rn f B) z).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]];unfold z,inputs;first[exact(mv _ ann)|exact(mv _ index)|
   eapply transitive;[first[exact(within _ _ _ _ _ 0 args0)|exact(within _ _ _ _ _ 1 args0)|exact(within _ _ _ _ _ 2 args0)|
   exact(within _ _ _ _ _ 0 token0)|exact(within _ _ _ _ _ 0 dom0)|exact(within _ _ _ _ _ 4 fun0)|exact(within _ _ _ _ _ 4 args0)]|exact(mv _ fit)]]. }
 apply(rebuilt _ _ _ _ _ _ z h m1 space ix);eapply(Rows.copy _ _ _ _ _ _ _ _ _ (mv _ le) m0 m1);assumption.
Qed.
Print Assumptions from_contractum.
