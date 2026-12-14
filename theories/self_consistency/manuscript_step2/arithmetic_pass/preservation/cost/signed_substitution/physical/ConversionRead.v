(** Read the signed proof at the physical fourth field of a processed
    conversion. Both erasures may have been independently selected. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticCallArguments ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunction ErasureFunctionViews.
From ManuscriptPassLabels Require LabelViews.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticTreeCodes.
From ManuscriptPassCertificateCost Require Conversion.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Theorem signed G W R V H n D E A B child d tm grade s t
 (M:derives G(TypingProgram.model V R(Succ W)H))(raw:derives G(model W R(Succ W)))
 (parent:derives G(fact H(Succ V)Rule[n;D;E;Conversion.cert A B child d;tm;B;grade]))
 (lhs:derives G(erases V H n A s))(rhs:derives G(erases V H n B t)):
 derives G(fact H(Succ V)Tree[n;d;s;t]).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ TypingViews.types _ _ _ TypingViews.type_group TypingViews.type_family M parent).
 intros k eligible;destruct k;cbn in eligible;try solve[exfalso;intuition discriminate].
 all:intros J f a mv F C O;rewrite fact_rename.
 1-5:apply false_elim;pose(different:=F 3);
 first[eapply(ArithmeticTreeDeductions.unary_distinct _ CSort CConversion);[discriminate|exact different]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ CVar CConversion);[discriminate|exact different]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ CProduct CConversion);[discriminate|exact different]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ CAbstraction CConversion);[discriminate|exact different]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ CApplication CConversion);[discriminate|exact different]].
 assert(fields:derives J(Eq(codes[a 3;a 4;a 5;a 6])
  (codes[rename_term f A;rename_term f B;rename_term f child;rename_term f d])))
 by(apply(ArithmeticTreeDeductions.unary_injective _ CConversion);exact(F 3)).
 pose(at_field:=fun i=>LabelViews.component _ _ _ i fields eq_refl).
 pose proof(mv _ M)as m;rewrite model_ren in m. pose proof(mv _ raw)as orig;rewrite model_rename in orig.
 pose proof(mv _ lhs)as l;pose proof(mv _ rhs)as h;rewrite erases_ren in l,h.
 pose(lrow:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (F 0)(at_field 0)(eq_reflexivity _ _)(C 1 _ _ eq_refl)).
 pose(rrow:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (F 0)(at_field 1)(eq_reflexivity _ _)(C 2 _ _ eq_refl)).
 eapply ArithmeticCallArguments.four_equal;[exact(F 0)|exact(at_field 3)| | |exact(C 3 _ _ eq_refl)].
 - exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ m orig lrow l).
 - exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ m orig rrow h).
Qed.
Print Assumptions signed.
