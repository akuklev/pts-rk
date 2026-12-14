(** Scope of the two outputs in the dependent substitution square, in
    one syntax model containing the shift and both substitutions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftOutputScope ArithmeticSubstitutionScope
 ArithmeticFusedPathDeclarationSquare ArithmeticFusedZeroSelection ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedCallerScopes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation room:=ArithmeticScopeCarrier.scope_limit. Local Abbreviation shift:=ArithmeticShiftEnvelopes.limit.
Local Abbreviation diagram:=ArithmeticFusedPathDeclarationSquare.diagram.
Definition supply G n arg body:=forall target,(forall J f,mv G J f->sc J(rn f n)(rn f arg)->sc J(Succ(rn f n))(rn f body)->derives J(rename_formula f target))->derives G target.
Theorem at_copies G W R n k u a B s ar br ur total (data:derives G(diagram W R n k u a B s ar br ur total)):supply G n ar br.
Proof.
 intros target go;pose(cap:=ArithmeticFusedZeroSelection.sum[W;room W;shift W]).
 eapply(ArithmeticProjectedRawInput.fresh G cap target);intros J f T ext mt.
 pose(L:=rn f W);pose(U:=rn f cap);pose(S:=rn f R).
 pose proof(ext _ data)as d;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in d.
 assert(sz:derives J(Le L U))by(apply(ext(Le W cap));unfold cap;ArithmeticFusedZeroSelection.pick).
 assert(c1:derives J(Le(room L)U))by(unfold L;rewrite <-ArithmeticScopeCarrier.scope_limit_rename;apply(ext(Le(room W)cap));unfold cap;ArithmeticFusedZeroSelection.pick).
 assert(c2:derives J(Le(shift L)U))by(unfold L;rewrite <-ArithmeticShiftEnvelopes.limit_rename;apply(ext(Le(shift W)cap));unfold cap;ArithmeticFusedZeroSelection.pick).
 assert(src:derives J(model L S(Succ L)))by(field d).
 pose(inc:=ArithmeticModelCarrier.original_fact J L U S T).
 assert(su:derives J(fact T(Succ U)Scope[rn f n;rn f u]))by(exact(inc Scope [rn f n;rn f u] sz src mt ltac:(field d))).
 assert(sh:derives J(fact T(Succ U)Shift[Zero;rn f u;rn f ur]))by(exact(inc Shift [Zero;rn f u;rn f ur] sz src mt ltac:(field d))).
 pose(lifted:=ArithmeticShiftOutputScope.output_scope J L S U T(rn f n)Zero(rn f u)(rn f ur)src mt c2(zero _ _)ltac:(field d)sh).
 eapply(go J f ext);exists U,T;split;[exact mt| |exact mt|].
 - eapply(ArithmeticSubstitutionScope.scope_substitute J L U S T(rn f n)(rn f k)(rn f u)(rn f a)(rn f ar));[exact c1|exact src|exact mt|field d|field d|exact su|field d].
 - eapply(ArithmeticSubstitutionScope.scope_substitute J L U S T(Succ(rn f n))(Succ(rn f k))(rn f ur)(rn f B)(rn f br));[exact c1|exact src|exact mt|apply ArithmeticSuccessorDeductions.successor_monotone;field d|field d|exact lifted|field d].
Qed.
End ArithmeticDevelopedCallerScopes.
Print Assumptions ArithmeticDevelopedCallerScopes.at_copies.
