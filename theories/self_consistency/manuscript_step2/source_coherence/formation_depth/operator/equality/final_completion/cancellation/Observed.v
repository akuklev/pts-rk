(** Compare the chosen output of the measured cut to the independent right
    typing. The shift and the full substitution may use unrelated raw tables. *)
From Stdlib Require Import List.
From BinderConstruction Require Index Adjacent.
From ManuscriptFinalBeta Require Right.
From ManuscriptSignedShift Require Allocated.
From ManuscriptFullCutRoot Require Answer.
From ManuscriptMeasuredBetaCut Require Live.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFullCutObserver Require Schema.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticModelCarrier ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R:=(fact R(Succ W)).
Theorem align G t tags e y T n cap old raised out arg code W R
 (world:Agreement.trace G t tags)(raw:derives G(model(e 5)(e 6)(Succ(e 5))))
 (height:derives G(Depth.model(e 3)(e 4)))(ws:le G(e 5)(t 0))(vs:le G(e 3)(t 18))(clock:le G cap(t 8))
 (dn:derives G(row(t 0)(t 1)Natural[e 12;n]))
 (result:derives G(Answer.result e(Live.after e y T)cap arg raised))
 (chosen:Agreement.occurrence G t tags(e 12)(e 13)y out)
 (observer:derives G(model(e 25)(e 26)(Succ(e 25))))(donor:derives G(model W R(Succ W)))
 (sh:derives G(row W R Shift[Succ Zero;old;raised]))
 (fresh:derives G(Eq arg(unary TVar code)))(zero_code:derives G(row W R Natural[code;Zero])):
 derives G(Eq out old).
Proof.
 pose(cut:=Right.align _ _ _ _ _ _ _ _ _ _ _ world raw height ws vs clock dn result chosen).
 eapply(Allocated.raw_table G(Add W(e 25)));intros J f m S _ common.
 pose proof(m _ observer)as src;pose proof(m _ donor)as original;rewrite model_rename in src,original.
 pose(copyL:=fun op xs=>ArithmeticModelCarrier.original_fact J(rn f W)(Add(rn f W)(rn f(e 25)))
    (rn f R)S op xs(ArithmeticAdditionCancellation.extend_right _ _ _)original common).
 pose(copyR:=fun op xs=>ArithmeticModelCarrier.original_fact J(rn f(e 25))(Add(rn f W)(rn f(e 25)))
    (rn f(e 26))S op xs(ArithmeticDigitBounds.extend_left _ _ _)src common).
 pose proof(m _ sh)as shift;pose proof(m _ zero_code)as num;rewrite fact_rename in shift,num.
 pose proof(m _ cut)as edge;unfold Schema.cut in edge;rewrite fact_rename in edge.
 pose proof(m _ fresh)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 exact(Adjacent.cancel _ _ _ Zero(rn f arg)(rn f old)(rn f raised)(rn f out)common
   (Index.put _ _ _ _ _ _ key(copyL _ _ num))(copyL _ _ shift)(copyR _ _ edge)).
Qed.
Print Assumptions align.
