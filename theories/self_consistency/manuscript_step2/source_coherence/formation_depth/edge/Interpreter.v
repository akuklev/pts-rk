(** A funded source site may consume the generated classifier equality at
    the height paid by its physical parent. *)
From Stdlib Require Import List.
From ManuscriptFormationEdge Require Site Physical Packet.
From ManuscriptHeightEquality Require Endpoint Resources.
From ManuscriptUntaggedEquality Require Occurrence OccurrenceRows.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBoundedDigits
 ArithmeticTypedSourceApplicationRules ArithmeticDomainSyntax ArithmeticModelCarrier ArithmeticTermTowerBounds
 ArithmeticSourceTreeInduction ArithmeticTreeCodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition receiver G e h n x y Z:=forall J f z,mv G J f->derives J(Le z(rn f(e 12)))->
 derives J(digit(rn f(e 14))(rn f(e 13))(Occurrence.position(act f e)(rn f h))z)->
 derives J(OccurrenceRows.packet(act f e)z(rn f n)(rn f x)(rn f y))->derives J(rename_formula f Z).
Theorem read G e d D x y h n Z (env:derives G(Resources.data e))(fit:derives G(Le h(e 8)))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (edge:derives G(Packet.pack(e 0)(e 1)(e 18)(e 19)d D x y h))(use:receiver G e h n x y Z):
 derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact edge].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |- derives (?F::?C) _ =>
  pose(move:=ArithmeticSourceModelWitnesses.under_block 2 G(e 0)F);pose(q:=here C F)
 end.
 pose(f:=fun i=>2+i).
 pose proof(move _ env)as data;rewrite Resources.data_ren in data.
 pose proof(move _ num)as number;rewrite fact_rename in number.
 eapply(Endpoint.at_height _ (act f e)(Var 0)(rn f h)(rn f d)(rn f D)(rn f x)(rn f y)
 (unary TSort(Var 1))(rn f n) _ data (and_left _ _ _ q)(and_right _ _ _ q)(move _ fit)number).
 intros J g z more cap receipt pair;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use J (fun i=>g(f i)) z).
 - intros F v;pose proof(more _ (move _ v))as a;rewrite ArithmeticDomainSyntax.rename_formula_comp in a;exact a.
 - unfold act in cap;rewrite !ArithmeticEquality.rename_term_comp in cap;exact cap.
 - unfold Occurrence.position,act in receipt;rewrite !ArithmeticEquality.rename_term_comp in receipt;exact receipt.
 - unfold OccurrenceRows.packet,Occurrence.sites,act in pair;rewrite !ArithmeticEquality.rename_term_comp in pair;exact pair.
Qed.
Theorem lambda_conversion G e W R z cs c j r Z (env:derives G(Resources.data e))
 (raw:derives G(model W R(Succ W)))
 (rw:derives G(Le(Physical.raw_space W)(e 0)))(dw:derives G(Le(Physical.depth_space W)(e 18)))
 (gd:CostProgram.facts G W R(Site.inputs z))(ls:derives G(fact R(Succ W)Children[cs;codes(Site.goals13 z)]))
 (root:derives G(Eq(pair_term j(pair_term r cs))c))(charged:derives G(Le c(e 8)))
 (use:receiver G e(Physical.height cs)(z 2)(pi(z 5)(z 6))(pi(z 4)(z 6))Z):derives G Z.
Proof.
 pose(dst:=Resources.original _ _ env).
 pose(edge:=Physical.from_children _ _ _ _ _ _ _ _ _ raw dst(Resources.depth _ _ env) rw dw gd ls).
 eapply(read G e (z 0)(z 1) _ _ _ _ _ env);[| |exact edge|exact use].
 - eapply transitive;[|exact charged]. eapply right_equality;[exact root|apply Site.sponsor].
 - eapply ArithmeticModelCarrier.original_fact;[|exact raw|exact dst|exact(fst gd)].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 768 G W)|exact rw].
Qed.
Print Assumptions read.
Print Assumptions lambda_conversion.
