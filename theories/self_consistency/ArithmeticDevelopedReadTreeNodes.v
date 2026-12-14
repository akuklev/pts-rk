(** Construct original substitution and readback witnesses at a binder or
    neutral application. The source children pay for both assembled terms
    and for the exact readback script in the existing compact checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors
 ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionConstructors ArithmeticReadbackConstructors ArithmeticReadbackNodeCases
 ArithmeticFusedResidentScriptBounds ArithmeticCapturedBinderRows ArithmeticDevelopedCompactPackage
 ArithmeticDevelopedReadTreeBudget ArithmeticTermTowerBounds ArithmeticReadbackFunctionSyntax ArithmeticTypedSourcePackets.
Module ArithmeticDevelopedReadTreeNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fits:=ArithmeticDevelopedReadTreeBudget.fits.
Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation read:=ArithmeticFusedResidentScriptBounds.read.
Local Abbreviation sub K k u t raw:=(ArithmeticCheckerFacts.fact(syntax_table K)(Succ(syntax_bound K)) Substitute[k;u;t;raw]).
Local Abbreviation next:=ArithmeticBinaryConstructors.next. Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Local Abbreviation ct:=ArithmeticReadbackNodeCases.certificate_tag. Local Abbreviation mode:=ArithmeticReadbackNodeCases.normal.
Local Abbreviation first:=ArithmeticReadbackNodeCases.first_normal. Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op.
Definition record b K v n k u t raw d y:=And(sub K k u t raw)(And(read b K n raw d y)(And(fits v t raw)(And(fits v t d)(fits v t y)))).
Lemma compact G K v n k u t raw d y (rec:derives G(record true K v n k u t raw d y)):
 derives G(ArithmeticCapturedBinderRows.row K n k u t raw d y).
Proof. exact(and_intro _ _ _ (and_left _ _ _ rec)(and_left _ _ _ (and_right _ _ _ rec))). Qed.
Section Constructor.
Context G q K v n k u lifted a b ar br da db x y
 (source:=binary(tag q)a b)(raw:=binary(tag q)ar br)(script:=binary(ct q)da db)(value:=binary(tag q)x y)
 (mk:derives G(conditions K))(cash:derives G(paid v K))
 (size:derives G(Le source(base v)))(depth:derives G(Le n(base v)))(cut:derives G(Le k(base v)))(replacement:derives G(Le u(base v)))
 (shift:derives G(ArithmeticSubstitutionBinaryConstructors.link q(syntax_table K)(Succ(syntax_bound K))u lifted))
 (left:derives G(record(first q)K v n k u a ar da x))(right:derives G(record true K v(next q n)(next q k)lifted b br db y)).
Local Ltac child h:=first[exact(and_left _ _ _ h)|exact h|let r:=constr:(and_right _ _ _ h)in child r].
Local Lemma raw_size:derives G(fits v source raw).
Proof. eapply ArithmeticDevelopedReadTreeBudget.node;[child left|child right]. Qed.
Local Lemma value_size:derives G(fits v source value).
Proof. eapply ArithmeticDevelopedReadTreeBudget.node;[child left|child right]. Qed.
Local Lemma script_size:derives G(fits v source script).
Proof. eapply ArithmeticDevelopedReadTreeBudget.node;[child left|child right]. Qed.
Local Lemma substitution:derives G(sub K k u source raw).
Proof.
 eapply(ArithmeticSubstitutionConstructors.node G q _ _ k u lifted a b ar br(original_model _ _ mk)shift (and_left _ _ _ left)(and_left _ _ _ right)).
 eapply transitive;[|exact(and_left _ _ _ cash)];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| | | |exact raw_size].
 all:apply ArithmeticDevelopedReadTreeBudget.leaf;assumption.
Qed.
Local Lemma reading:derives G(read(mode q)K n raw script value).
Proof.
 eapply(ArithmeticReadbackConstructors.node G q _ _ _ _ n ar br da db x y(normal_model _ _ mk)(and_left _ _ _ (and_right _ _ _ left))(and_left _ _ _ (and_right _ _ _ right))).
 eapply transitive;[|exact(and_right _ _ _ cash)];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| |exact raw_size|exact script_size|exact value_size].
 apply ArithmeticDevelopedReadTreeBudget.leaf;exact depth.
Qed.
Theorem assembled:derives G(record(mode q)K v n k u source raw script value).
Proof. apply and_intro;[exact substitution|apply and_intro;[exact reading|apply and_intro;[exact raw_size|apply and_intro;[exact script_size|exact value_size]]]]. Qed.
Definition full_script:=if mode q then script else unary CVar script.
Theorem completed:derives G(record true K v n k u source raw full_script value).
Proof.
 unfold full_script;destruct (mode q)eqn:kind.
 - pose proof assembled as h;rewrite kind in h;exact h.
 - assert(prom:derives G(fits v source(unary CVar script)))by(eapply ArithmeticDevelopedReadTreeBudget.promoted;[child left|child right]).
   apply and_intro;[exact substitution|apply and_intro;[|apply and_intro;[exact raw_size|apply and_intro;[exact prom|exact value_size]]]].
   pose proof reading as h;rewrite kind in h.
   eapply(ArithmeticReadbackConstructors.atomic G _ _ _ _ n raw script value(normal_model _ _ mk)h).
   eapply transitive;[|exact(and_right _ _ _ cash)];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| |exact raw_size|exact prom|exact value_size].
   apply ArithmeticDevelopedReadTreeBudget.leaf;exact depth.
Qed.
End Constructor.
End ArithmeticDevelopedReadTreeNodes.
Print Assumptions ArithmeticDevelopedReadTreeNodes.assembled.
Print Assumptions ArithmeticDevelopedReadTreeNodes.completed.
