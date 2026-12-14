(** Price both model codes at a fixed elementary width independent of lookup depth. *)
From ManuscriptVariableFormation Require Origin Endpoint Board.
From ManuscriptFormationOperator Require Packet Staged.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptCutScope Require Banks.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph.
From ManuscriptFundedWeakLookup Require Import Funds.
From ManuscriptArithmeticPass Require PassFunding.
From PTSrk.SelfConsistency Require Import ArithmeticIteratedEnvironmentBounds ArithmeticFiniteSetActions ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticModelCarrier ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R:=(fact R(Succ W)). Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cap B:=(ArithmeticFiniteSetActions.capacity(Succ B)).
Definition depth:=it 768.
Definition digit W:=cap(Endpoint.width W).
Lemma digit_ren W f:rn f(digit W)=digit(rn f W).
Proof. unfold digit,Endpoint.width,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma price G W:derives G(Le(digit W)(it 1552 W)).
Proof. pose(B:=Endpoint.width W).
 pose(h:=ArithmeticTermTowerBounds.expression_bound (cap(Var 0)) G (fun _=>B)B(fun _=>reflexive _ _)).
 eapply transitive;[exact h|];unfold B,Endpoint.width;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Theorem open_tables G W Z
 (use:forall J f,mv G J f->forall S H,derives J(raw(Endpoint.width(rn f W))S)->derives J(Depth.model(depth(rn f W))H)->
 derives J(Le S(digit(rn f W)))->derives J(Le H(digit(rn f W)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(PassFunding.open_original G(Endpoint.width W));intros J f mf S0 src limit.
 eapply ex_elim;[exact(Depth.build J(depth(rn f W)))|].
 match goal with |-derives (?B::?K) _=>pose(mg:=ArithmeticSourceModelWitnesses.under_binder J B);
  pose(dim:=and_right _ _ _(here K B));pose(bound:=and_left _ _ _(here K B))end.
 match goal with |-derives ?K _=>set (ambient:=K) in * end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use _ _ (Banks.compose _ _ _ _ _ mf mg)(shift_term S0)(Var 0)).
 - change(derives J(raw(rn f(Endpoint.width W))S0))in src;pose proof(mg _ src)as r;rewrite model_rename in r;cbn [rename_term]in r;rewrite ArithmeticEquality.rename_term_comp in r;unfold Endpoint.width in r;rewrite ArithmeticTermTowerBounds.iterate_rename in r;exact r.
 - unfold shift_term,depth in dim;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp in dim;exact dim.
 - pose proof(mg _ limit)as paid;change(derives ambient(Le(shift_term S0)(shift_term(cap(rn f(Endpoint.width W))))))in paid.
   unfold shift_term,ArithmeticFiniteSetActions.capacity,Endpoint.width in paid;cbn [rename_term]in paid;
   rewrite ArithmeticEquality.rename_term_comp,ArithmeticTermTowerBounds.iterate_rename in paid;exact paid.
 - eapply transitive;[exact bound|];apply ArithmeticIteratedEnvironmentBounds.capacity_monotone.
   unfold shift_term,depth;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp.
   apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Theorem publish G W S H d D A g c q h (src:derives G(raw(Endpoint.width W)S))(dim:derives G(Depth.model(depth W)H))
 (rs:derives G(Le S(digit W)))(hs:derives G(Le H(digit W)))(gr:derives G(Le g(Endpoint.width W)))
 (tree:derives G(row(Endpoint.width W)S Tree[q;tj d D A(unary TSort g)]))
 (height:derives G(Depth.tree(depth W)H q h))(paid:derives G(Le h c)):derives G(Packet.typed(digit W)d D A c).
Proof.
 pose(floor:=Staged.store_floor G(Endpoint.width W));pose(vw:=ArithmeticTermTowerBounds.height_monotone 768 1536 ltac:(lia) G W).
 pose(v:=fun i=>nth i[Endpoint.width W;S;depth W;H;g]Zero).
 eapply(Packet.put _ _ _ _ _ _ v).
 - intros [|[|[|[|[|i]]]]] ok;try lia;first[exact floor|exact rs|exact hs|exact(transitive _ _ _ _ vw floor)|exact(transitive _ _ _ _ gr floor)].
 - exact(and_intro _ _ _ src(and_intro _ _ _ dim(MeasuredRow.put _ _ _ _ _ _ _ q h tree height paid))).
Qed.
Print Assumptions open_tables.
Print Assumptions price.
