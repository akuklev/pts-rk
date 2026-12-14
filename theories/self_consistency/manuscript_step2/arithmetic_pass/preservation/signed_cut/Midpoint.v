(** Produce the substitution of a hidden transitivity midpoint. The source
    is an arbitrary symbolic signed child, so its midpoint has no supplied
    typing, erasure or scope certificate. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax
 ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticModelCarrier.
From ManuscriptPassSignedCut Require EndpointScopes.
From ManuscriptProbeDepth Require ScopeNodes.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptErasureSubstitute Require AnswerViews RawWrites.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R (Succ W)).
Local Abbreviation sc W R n t:=(fact R (Succ W) Scope [n;t]).
Local Abbreviation sub:=RawWrites.sub.

Theorem construct G (e:RoundLogic.env) W R U P n k u s t d Z
 (frame:derives G (EndpointScopes.resources e))
 (left:derives G (fact (e 1) (Succ (e 0)) Tree [Succ n;d;s;t]))
 (operand:derives G (sc (e 4) (e 5) n u)) (cut:derives G (Le k n))
 (dest:derives G (raw W R)) (scope_table:derives G (raw U P))
 (trans_room:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target (e 4)) W))
 (basis_fits:derives G (Le (e 4) W)) (scope_room:derives G (Le (ArithmeticScopeCarrier.scope_limit W) U))
 (use:forall J f v,TypingViews.moves G J f -> derives J (Le v (rn f W)) ->
   derives J (sub (rn f W) (rn f R) (rn f k) (rn f u) (rn f t) v) ->
   derives J (sc (rn f U) (rn f P) (rn f n) v) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
  pose (scopes:=EndpointScopes.endpoints G e true (Succ n) d s t frame left).
  pose (base:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ frame)))).
  pose (mid:=and_right _ _ _ scopes).
  pose (origin:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ basis_fits base dest mid).
  pose (op:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ basis_fits base dest operand).
  pose (fresh:=ArithmeticExistingRawSubstitution.construct G (e 4) (e 5) W R n k u t base dest trans_room operand mid cut).
  eapply ex_elim;[exact fresh|].
  match goal with |-derives (?F::?I) _=>pose (mv:=ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.under_binder G F);
    pose (subbed:=and_right _ _ _ (here I F));pose (fit:=and_left _ _ _ (here I F)) end.
  pose proof (mv _ dest) as raw1;pose proof (mv _ scope_table) as raw2;rewrite model_rename in raw1,raw2.
  pose proof (mv _ origin) as st;pose proof (mv _ op) as sa;rewrite fact_rename in st,sa.
  pose proof (mv _ scope_room) as cost;cbn [rename_formula] in cost;rewrite ArithmeticScopeCarrier.scope_limit_rename in cost.
  apply (use _ S (Var 0) mv fit subbed).
  eapply ArithmeticSubstitutionScope.scope_substitute;[exact cost|exact raw1|exact raw2|exact (mv _ cut)|exact st|
    exact (ArithmeticScopeCarrier.lift_fact _ _ _ _ _ _ _ cost raw1 raw2 sa)|exact subbed].
Qed.
Print Assumptions construct.
