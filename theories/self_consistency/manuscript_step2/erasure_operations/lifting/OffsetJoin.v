(** Adjacent offsets give both original one-step shifts. Reidentify the
    compact erased output with the actual next erased offset. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticCallArguments ArithmeticShiftFunctionality
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftZero ArithmeticEquality ArithmeticAdditionOrder ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticFormulaActions ArithmeticSuccessorDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureLifting Require Export OffsetBank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition out(e:env)d u v:=active(e 7)(e 9)(Add(e 10)d)u v.
Lemma out_ren e d u v f:rename_formula f(out e d u v)=out(mapped(rn f)e)(rn f d)(rn f u)(rn f v).
Proof. unfold out;rewrite paired_ren;reflexivity. Qed.
Local Ltac component n h:=lazymatch n with O=>exact(and_left _ _ _ h)|S ?j=>let r:=constr:(and_right _ _ _ h)in component j r end.
Lemma zero G e u v (B:derives G(basis e))(a:derives G(off true e Zero u))(b:derives G(off false e Zero v)):
 derives G(out e Zero u v).
Proof.
 pose(c:=and_left _ _ _ B).
 apply(known _ _ _ (e 10)_ (e 12)_ (e 13));[apply symmetry,arithmetic,addition_zero|
 apply symmetry;exact(ArithmeticOffsetShiftZero.zero_identity _ (params e) _ _ _ c a)|
 apply symmetry;exact(ArithmeticOffsetShiftZero.zero_identity _ (params e) _ _ _ c b)|frame_field B].
Qed.
Lemma next G e d t y u v (B:derives G(basis e))(lim:derives G(Le(Succ d)(e 5)))
 (x:derives G(off true e d t))(a:derives G(off true e(Succ d)u))
 (z:derives G(off false e d y))(b:derives G(off false e(Succ d)v))(old:derives G(out e d t y)):
 derives G(out e(Succ d)u v).
Proof.
 pose(raw:=ArithmeticOffsetShiftCoherenceSetup.completion_model G(params e)(and_left _ _ _ B)).
 assert(dst:derives G(model(e 7)(e 8)(Succ(e 7))))by(component 6 B).
 assert(six:derives G(TypingProgram.model(e 7)(e 8)(Succ(e 7))(e 9)))by(component 7 B).
 assert(fee:derives G(Le(width(cap e))(e 7)))by(component 8 B).
 assert(k:derives G(Le(e 11)(e 10)))by(component 5 B).
 pose(kn:=transitive _ _ _ _ k(ArithmeticAdditionCancellation.extend_right _ (e 10)d)).
 pose(before:=budget _ e d t(ArithmeticCallBounds.forget_successor _ _ _ lim)(field _ _ true _ _ x)).
 pose(after0:=budget _ e (Succ d)u lim(field _ _ true _ _ a)).
 pose(depth:=arithmetic G _(addition_successor(e 10)d)).
 pose(after:=left_equality _ _ _ _ (addition_left _ _ _ u depth)after0).
 pose(full:=adjacent _ _ true _ _ _ B x a).
 pose(erased:=adjacent _ _ false _ _ _ B z b).
 assert(root:derives G(Le(e 0)(cap e)))by apply ArithmeticDigitBounds.extend_left.
 pose(kb:=transitive _ _ _ _ kn(transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ (Add(e 10)d)t)before)).
 pose(edge:=Rebase.shift _ _ _ _ _ _ _ _ _ raw dst fee(input_bound _ _ _ kb)
 (input_bound _ _ _(transitive _ _ _ _ (field _ _ false _ _ z)root))
 (input_bound _ _ _(transitive _ _ _ _ (field _ _ false _ _ b)root))erased).
 pose(s:=Donor.enter _ _ _ _ _ _ _ _ _ _ _ _ dst six fee raw before after kn old full).
 eapply ex_elim;[exact s|].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(h:=and_right _ _ _(here J A))end.
 unfold shift_formula;rewrite out_ren.
 pose proof(m _ dst)as D;rewrite model_rename in D.
 pose proof(m _ edge)as l;match type of l with derives ?C _=>change(derives C(rename_formula S(graph(e 7)(e 8)(e 11)y v)))in l end;rewrite graph_ren in l.
 exact(known _ _ _ _ _ _ _ _ _ (symmetry _ _ _ (m _ depth))(eq_reflexivity _ _)
 (ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ D(and_left _ _ _ h)l)(and_right _ _ _ h)).
Qed.
Print Assumptions next.
