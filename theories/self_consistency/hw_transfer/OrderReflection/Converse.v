(** On the order fragment a single annotated inhabitant, at any axiom stage
    and any margin, gives proofs on both cuts. The only use of metatheoretic
    DNE below is the previously established general forward compiler. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics
 HFiniteMarginSemantics RelationalInterpretation FullNATInterpretation HSetSemantics.
From EqualityPatterns Require Standard Equivalence.
From CutTransfer Require Ground Transfer.
From FiniteArithmetic Require UniversalOrder.
From OrderReflection Require Import Matrix Derivation.
Unset Implicit Arguments.

Lemma on_ea domain p : translate(ea_arithmetic_interpretation domain)(code p)=code p.
Proof. induction p;cbn [code];try reflexivity;rewrite ?translate_imp,?translate_not;congruence. Qed.

Theorem guarded n p (sc:scope n p)(yes:test n p=true) dom
 (wf:formula_wf TEA dom=true):
 Provable TEA(translate (ea_arithmetic_interpretation dom)(sentence n p)).
Proof.
 apply UniversalOrder.close;[exact wf|]. rewrite on_ea;exact(@proof_from_test n p sc yes).
Qed.

Lemma from_ea n p (proved:Provable TEA(ea_superexp_translation(sentence n p)) \/
                        Provable TEA(ea_double_superexp_translation(sentence n p))):
 test n p=true.
Proof.
 apply forallb_forall;intros xs inside;apply standard.
 apply(Equivalence.open_ea n (code p) (fun i=>Ground.assignment xs (n+i)) (Ground.assignment xs));[reflexivity|].
 destruct proved as [one|two].
 - apply ea_superexp_translation_standard,Standard.sound,one.
 - apply ea_double_superexp_translation_standard,Standard.sound,two.
Qed.

Theorem reflect_stage n p (sc:scope n p) m b
 (value:Transfer.closed_at(Transfer.classifier(sentence n p)m b)):
 Provable TEA(ea_superexp_translation(sentence n p)) /\
 Provable TEA(ea_double_superexp_translation(sentence n p)).
Proof.
 pose proof(@at_stage n p m b sc value)as passed.
 split;apply guarded;[exact sc|exact passed|reflexivity|exact sc|exact passed|reflexivity].
Qed.

Definition stages n p m := exists b,inhabited(Transfer.closed_at(Transfer.classifier(sentence n p)m b)).
Theorem characterization (classic:h_classical) n p (sc:scope n p):
 (Provable TEA(ea_superexp_translation(sentence n p)) <-> test n p=true) /\
 (Provable TEA(ea_double_superexp_translation(sentence n p)) <-> test n p=true) /\
 (stages n p 0 <-> test n p=true).
Proof.
 split;[split;[intro one;apply from_ea;now left|intro yes;apply guarded;auto]|].
 split;split.
 - intro two;apply from_ea;now right.
 - intro yes;apply guarded;auto.
 - intros [b [value]];exact(@at_stage n p 0 b sc value).
 - intro yes. assert(h:Provable TEA(ea_double_superexp_translation(sentence n p)))
     by (apply guarded;auto).
   destruct(@Transfer.double_cut classic _ (@syntax n p sc) h)as [first later].
   exists first;constructor;apply later;lia.
Qed.
Print Assumptions reflect_stage.
Print Assumptions characterization.
