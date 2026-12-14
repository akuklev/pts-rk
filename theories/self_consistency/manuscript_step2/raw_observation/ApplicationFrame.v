(** Lift a bounded pointwise observation map through either child of a raw
    application. On the operand side every entry in the selected domain is
    paid for by the argument-list induction. *)
From Stdlib Require Import List.
From ObserverExpansion Require Import BankBounds OriginalApp.
From ManuscriptRawObservation Require ArgumentMap.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticDigitSubstitution ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation row V H:=(fact H(Succ V)).
Local Abbreviation app:=(binary TApp).
Definition price B:=pair_term(limit B)(pair_term(limit B)(limit B)).
Definition produced z t q:=BEx (price(bound z))(observes (sh(z 1))(sh(z 2))(sh(z 3))(sh(z 4))(sh t)(sh q)(Var 0)).
Lemma produced_ren z t q f:rename_formula f(produced z t q)=produced(act f z)(rn f t)(rn f q).
Proof.
 unfold produced,BEx,observes;cbn [rename_formula];rewrite fact_rename;cbn [map rn];unfold act,bound;
 repeat rewrite ArithmeticFormulaActions.rename_shift;unfold price;rewrite !ArithmeticCallSyntax.pair_rename,!ArgumentMap.limit_ren;reflexivity.
Qed.
Lemma room_for_copy G z (M:derives G(ArgumentMap.setup z)):derives G(Le(z 8)(z 1)).
Proof.
 pose proof(and_left _ _ _ M) as v.
 eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))|].
 eapply transitive;[apply raw_fit,reflexive|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact(and_left _ _ _ (and_right _ _ _ v))]].
Qed.
Lemma copy G z op xs (M:derives G(ArgumentMap.setup z))(r:derives G(row (z 8)(z 9) op xs)):
 derives G(row (z 1)(z 2) op xs).
Proof. eapply Rows.copy;[exact(room_for_copy _ _ M)|exact(and_left _ _ _ (and_right _ _ _ M))|
 exact(and_left _ _ _ (and_left _ _ _ M))|exact r]. Qed.
Lemma join G z f u q xs df ds (v:derives G(valid z)) (fits0:fits G (limit(bound z))[z 3;z 4;f;u;q;xs;df;ds])
 (domain:derives G(row(z 1)(z 2) Context[xs]))(head:derives G(observes(z 1)(z 2)(z 3)(z 4) f (pair_term xs q) df))
 (tail:derives G(row(z 1)(z 2) Children[z 3;z 4;u;xs;ds])):derives G(produced z (app f u) q).
Proof.
 apply(ex_intro _ _ (pair_term xs(pair_term df ds)));unfold inst,observes;cbn [subst_formula];rewrite fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term. apply and_intro.
 - unfold price;apply ArithmeticStructuralCallBounds.pair_monotone;[exact(field_at _ _ _ 5 fits0)|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact(field_at _ _ _ 6 fits0)|exact(field_at _ _ _ 7 fits0)].
 - eapply Rows.application;[exact(and_left _ _ _ v)|exact(and_left _ _ _ (and_right _ _ _ v))|exact fits0|exact domain|exact head|exact tail].
Qed.
Local Ltac from_old n r w:=eapply transitive;[exact(within _ _ _ _ _ n r)|exact w].
Local Ltac move_row h p:=pose proof(h _ p) as p';unfold observes in p';rewrite fact_rename in p';cbn [map] in p';exact p'.
Theorem operand G z f q d (M:derives G(ArgumentMap.setup z))(o:derives G(observes(z 8)(z 9)(z 3)(z 4)(app f (z 10))q d)):
 derives G(produced z (app f(z 5)) q).
Proof.
 pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as w.
 assert(Q:derives G(Le q(bound z))) by from_old 3 o w.
 eapply OriginalApp.application_parts;[exact(and_left _ _ _ (and_right _ _ _ M))|exact o|].
 intros J h xs df ds mv dom fn args;rewrite produced_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ M) as m;rewrite ArgumentMap.setup_ren in m.
 pose proof(copy J (act h z) _ _ m dom) as dom'.
 pose proof(ArgumentMap.map_arguments J (act h z) xs ds m dom' args) as mapped.
 pose proof(copy J (act h z) _ _ m fn) as fn'.
 pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ m))) as width.
 assert (F:derives J(Le(rn h f)(bound(act h z)))) by from_old 2 fn width.
 assert (X:derives J(Le xs(bound(act h z)))) by from_old 0 dom width.
 assert (D:derives J(Le df(bound(act h z)))) by from_old 4 fn width.
 eapply ArgumentMap.open_result;[exact mapped|]. intros L g k mv' kfit paid last.
 rewrite produced_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv' _ (and_left _ _ _ m)) as v;rewrite valid_ren in v.
 eapply (join _ _ _ _ _ (rn g xs)(rn g df) k);[exact v| |move_row mv' dom'| |exact last].
 - cbn [fits];repeat split;first [exact tt|exact kfit|apply raw_fit;first
 [exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ v)))|
  exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ v))))|
  exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ v))))|
  exact(mv' _ F)|exact(mv' _ (mv _ Q))|exact(mv' _ X)|exact(mv' _ D)]].
 - pose proof(mv' _ fn') as p;rewrite fact_rename in p;cbn [map] in p;rewrite ArithmeticCallSyntax.pair_rename in p;exact p.
Qed.
Print Assumptions operand.
Lemma arrow G z xs q (M:derives G(valid z))(dom0:derives G(dom z xs))(Q:derives G(token z q))
 (xf:derives G(Le xs(bound z)))(qf:derives G(Le q(bound z))):derives G(token z(pair_term xs q)).
Proof.
 assert(F:fits G (limit(bound z)) [xs;q]) by (cbn[fits];repeat split;first[apply raw_fit;assumption|exact tt]).
 eapply OriginalApp.arrow;[exact(and_left _ _ _ M)|exact Q|exact dom0|].
 eapply transitive;[Rows.charge G (limit(bound z)) [xs;q] F (invoke Scope[pair_term(Var 0)(Var 1)])|exact(and_left _ _ _ (and_right _ _ _ M))].
Qed.
Theorem operator G z u q d (M:derives G(ArgumentMap.setup z))(Q:derives G(token z q))
 (o:derives G(observes(z 8)(z 9)(z 3)(z 4)(app(z 10)u)q d)):derives G(produced z (app(z 5)u) q).
Proof.
 pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as w.
 assert(qf:derives G(Le q(bound z))) by from_old 3 o w.
 eapply OriginalApp.application_parts;[exact(and_left _ _ _ (and_right _ _ _ M))|exact o|].
 intros J h xs df ds mv domain fn args;rewrite produced_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ M) as m;rewrite ArgumentMap.setup_ren in m.
 pose proof(mv _ Q) as form;unfold token in form;rewrite fact_rename in form.
 pose proof(copy J (act h z) _ _ m domain) as dom'.
 pose proof(copy J (act h z) _ _ m args) as tail'.
 pose proof(and_right _ _ _ (and_right _ _ _ m)) as caps. pose proof(and_left _ _ _ caps) as width.
 assert (U:derives J(Le(rn h u)(bound(act h z)))) by from_old 2 args width.
 assert (X:derives J(Le xs(bound(act h z)))) by from_old 0 domain width.
 assert (D:derives J(Le ds(bound(act h z)))) by from_old 4 args width.
 pose proof(arrow _ (act h z) xs (rn h q) (and_left _ _ _ m) dom' form X (mv _ qf)) as shape.
 pose proof(ArgumentMap.get_offer _ (act h z) _ df (and_right _ _ _ caps) shape fn width) as next.
 eapply ArgumentMap.open_offer;[exact next|]. intros L g k move kfit hd.
 rewrite produced_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(move _ (and_left _ _ _ m)) as v;rewrite valid_ren in v.
 eapply (join _ _ _ _ _ (rn g xs) k (rn g ds));[exact v| |move_row move dom'| |move_row move tail'].
 - cbn [fits];repeat split;first [exact tt|apply raw_fit;first
 [exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ v)))|
  exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ v))))|
  exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ v))))|
  exact(move _ U)|exact(move _ (mv _ qf))|exact(move _ X)|exact kfit|exact(move _ D)]].
 - unfold obs in hd;rewrite ArithmeticCallSyntax.pair_rename in hd;exact hd.
Qed.
Print Assumptions operator.
