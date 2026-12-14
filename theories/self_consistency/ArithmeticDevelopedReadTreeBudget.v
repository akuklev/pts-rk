(** Bound raw children, readback scripts and normal values by the original
    syntax tree. Each binder has room for the atomic-to-normal wrapper
    as well as the two constructor layers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticNumeralDeductions ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope
 ArithmeticShiftNodeEnvelopes ArithmeticTermTowerBounds ArithmeticDevelopedReadFieldBounds
 ArithmeticDevelopedCompactPackage ArithmeticHereditaryNormalSetup.
Module ArithmeticDevelopedReadTreeBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation expn:=ArithmeticHeadReadbackEnvelope.exponent.
Local Abbreviation limit:=ArithmeticHeadReadbackEnvelope.limit.
Local Abbreviation env:=ArithmeticPairEnvelope.envelope.
Local Abbreviation add_right:=ArithmeticAdditionCancellation.extend_right.
Local Abbreviation add_left:=ArithmeticDigitBounds.extend_left.
Definition base v:=it 794 v.
Definition fits v t x:=env(expn(base v)t)x.
Lemma fits_ren v t x f:rename_formula f(fits v t x)=fits(rename_term f v)(rename_term f t)(rename_term f x).
Proof. unfold fits,base;rewrite ArithmeticCallEnvelope.envelope_rename,ArithmeticHeadReadbackEnvelope.exponent_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma leaf G v t x (small:derives G(Le x(base v))):derives G(fits v t x).
Proof. exact(ArithmeticHeadReadbackEnvelope.input _ _ _ _ small). Qed.
Local Lemma widen G v a b x (sub:derives G(Le a b))(size:derives G(fits v a x)):derives G(fits v b x).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticHeadReadbackEnvelope.monotone;exact sub|exact size]. Qed.
Lemma child_pair G v a b x y tag (left:derives G(fits v a x))(right:derives G(fits v b y)):
 derives G(fits v(Succ(Add a b))(binary tag x y)).
Proof.
 apply ArithmeticNeutralReadbackEnvelope.binary_step;[eapply widen;[apply add_right|exact left]|eapply widen;[apply add_left|exact right]].
Qed.
Lemma node G v ttag otag a b x y (left:derives G(fits v a x))(right:derives G(fits v b y)):
 derives G(fits v(binary ttag a b)(binary otag x y)).
Proof. eapply widen;[apply ArithmeticCallBounds.forget_successor,ArithmeticShiftNodeEnvelopes.node_sum|apply child_pair;assumption]. Qed.
Lemma promoted G v ttag otag a b x y (left:derives G(fits v a x))(right:derives G(fits v b y)):
 derives G(fits v(binary ttag a b)(unary CVar(binary otag x y))).
Proof. eapply widen;[apply ArithmeticShiftNodeEnvelopes.node_sum|].
 apply ArithmeticNeutralReadbackEnvelope.unary_step,child_pair;assumption. Qed.
Local Lemma limit_depth:ArithmeticDevelopedReadFieldBounds.depth(limit(Var 0))=29.
Proof. vm_compute;reflexivity. Qed.
Theorem ceiling G v:derives G(Le(limit(base v))(it 823 v)).
Proof.
 pose(s:=fun _:nat=>base v).
 pose proof(ArithmeticDevelopedReadFieldBounds.expression (limit(Var 0)) G s(it 792 v)(fun i=>reflexive G(s i)))as cap.
 rewrite ArithmeticHeadReadbackEnvelope.limit_subst,limit_depth in cap;exact cap.
Qed.
Theorem query G v t op n raw script value (size:derives G(Le t(base v)))
 (dep:derives G(fits v t n))(src:derives G(fits v t raw))(cert:derives G(fits v t script))(out:derives G(fits v t value)):
 derives G(Le(invoke op[n;raw;script;value])(it 850 v)).
Proof.
 eapply transitive with(t:=limit(base v));[|eapply transitive;[apply ceiling|apply ArithmeticTermTowerBounds.height_monotone;lia]].
 apply ArithmeticCallEnvelope.call_bound.
 - eapply transitive;[|apply ArithmeticHeadReadbackEnvelope.small]. exact(ArithmeticNumeralDeductions.order 6 5 ltac:(lia) _).
 - split;[|split;[|split;[|split;[|exact tt]]]].
   all:eapply widen;[exact size|assumption].
Qed.
End ArithmeticDevelopedReadTreeBudget.
Print Assumptions ArithmeticDevelopedReadTreeBudget.promoted.
Print Assumptions ArithmeticDevelopedReadTreeBudget.query.
