From SubstitutionBinders Require Import Ops.
From ParallelDigit Require Spine Raw.
From LocalLookup Require RuleWidth LogWidth.
From SubLower Require Actual Spend Slot Bridge.
From SubUpper Require Price.
From PTSrk.SelfConsistency Require Import ArithmeticContextSerialization ArithmeticSerializationBounds ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation wide:=LogWidth.wide.
Theorem context_code G b i B R n t W T (m:derives G(model B R(Succ B)))(mt:derives G(model W T(Succ W)))(sc:derives G(fact R(Succ B)Context[n;t]))(ft:derives G(Le t(wide b i)))(cap:derives G(Le(wide b(Succ i))W)):derives G(fact T(Succ W)Code[t]).
Proof.
 pose(Z:=ArithmeticSerializationBounds.limit B).
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G Z(Succ Z))|].
 match goal with |-derives (?H::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G H);pose(big:=and_right _ _ _(here J H))end.
 pose proof(mv _ m)as m1;pose proof(mv _ mt)as m2;rewrite model_rename in m1,m2.
 pose proof(mv _ sc)as ss;rewrite fact_rename in ss.
 pose proof(mv _ ft)as ff;pose proof(mv _ cap)as cc.
 unfold shift_formula;rewrite fact_rename;cbn[map rename_term] in ss,m1,m2|-*.
 eapply(Raw.code _ (shift_term b)(shift_term i));[exact big|exact m2| | |].
 - eapply ArithmeticContextSerialization.context_code;[exact m1|exact big| |exact ss].
   unfold Z,shift_term;rewrite ArithmeticSerializationBounds.limit_rename;apply reflexive.
 - cbn[rename_formula]in ff;rewrite Spine.wide_ren in ff;exact ff.
 - cbn[rename_formula]in cc;rewrite Spine.wide_ren in cc;exact cc.
Qed.
Print Assumptions context_code.
