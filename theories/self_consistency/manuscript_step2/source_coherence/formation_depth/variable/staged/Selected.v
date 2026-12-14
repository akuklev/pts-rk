(** Measured origin, literal shift and original-context weakening map for every
    variable. The query opens all tables at a width independent of the index. *)
From ManuscriptVariablePacket Require Receiver.
From ManuscriptVariableFormation Require Origin Board Endpoint.
From ManuscriptFormationOperator Require Packet.
From ManuscriptFormationGraph Require RuleGraph CutWalk.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptFundedWeakLookup Require Import Funds.
From ManuscriptCutScope Require Banks.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation row W R:=(fact R(Succ W)). Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation Q:=Endpoint.width. Local Abbreviation V:=Receiver.depth.
Definition physical d C index X b:=MeasuredGraft.digit(tj d C(unary TVar index)X)
 (ArithmeticTreeCodes.pair_term(nc 3)(codes[d;C;index]))[b].
Lemma parent_fields a b:Endpoint.parent a b=physical(a 0)(a 1)(a 4)(a 6)b.
Proof. reflexivity. Qed.
Record evidence G W R S H v o b m C i X c:Type:=Evidence {
 bank:derives G(ManuscriptVariableFormation.Board.ready(Endpoint.params W R(Q W)S v));
 selected:derives G(Origin.data(Endpoint.params W R(Q W)S v)o b m C i X);
 depth_model:derives G(Depth.model(V W)H);
 declaration_height:derives G(Depth.tree(V W)H(o 0)(o 0));
 context_height:derives G(Depth.tree(V W)H b b);
 room:derives G(Le(Add b(o 0))c);
 packet:derives G(Packet.typed(Receiver.digit W)(o 1)(o 2)(o 3)(o 0));
 raw_price:derives G(Le S(Receiver.digit W));
 depth_price:derives G(Le H(Receiver.digit W))
}.
Lemma construct G W R S H v o a b
 (h:derives G(ManuscriptVariableFormation.Board.ready(Endpoint.params W R(Q W)S v)))(dim:derives G(Depth.model(V W)H))
 (rs:derives G(Le S(Receiver.digit W)))(hs:derives G(Le H(Receiver.digit W)))
 (wf:derives G(row W R Tree[b;cj(a 0)(a 1)]))
 (data:derives G(Origin.data(Endpoint.params W R(Q W)S v)o b(a 2)(a 1)(a 5)(a 6)))
 (paid:derives G(Le(Add b(o 0))(Endpoint.parent a b))):evidence G W R S H v o b(a 2)(a 1)(a 5)(a 6)(Endpoint.parent a b).
Proof.
 pose(src:=ManuscriptVariableFormation.Board.src _ _ h);pose(dst:=ManuscriptVariableFormation.Board.dst _ _ h);pose(inc:=ManuscriptVariableFormation.Board.wide _ _ h).
 pose(tr:=ltac:(Origin.field data 5):derives G(row W R Tree[o 0;tj(o 1)(o 2)(o 3)(unary TSort(o 4))])).
 pose(gr:=ltac:(Origin.field data 4):derives G(row W R Natural[o 4;o 6])).
 assert(fee:derives G(Le(Workspace.price W)(V W)))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 pose(measured:=Original.from_tree _ _ _ _ _ _ _ src dim fee tr).
 constructor;try assumption;[exact(Original.from_tree _ _ _ _ _ _ _ src dim fee wf)|].
 eapply(Receiver.publish G W S H _ _ _ (o 4)(o 0)(o 0)(o 0)dst dim rs hs);
 [exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 gr)inc)|
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ Tree _ inc src dst tr)|exact measured|apply reflexive].
Qed.
Theorem at_variable G W R a b Z (src:derives G(raw W R))(gd:derives G(RuleGraph.guard W R RuleGraph.variable a))
 (wf:derives G(row W R Tree[b;cj(a 0)(a 1)]))
 (use:forall J f,mv G J f->forall S H v o,
 evidence J(rn f W)(rn f R)S H v o(rn f b)(rn f(a 2))(rn f(a 1))(rn f(a 5))(rn f(a 6))(Endpoint.parent(act f a)(rn f b))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Receiver.open_tables G W Z);intros J f mf S0 H dest dim rs hs.
 pose proof(mf _ src)as old;rewrite model_rename in old.
 pose proof(mf _ gd)as guard;unfold RuleGraph.guard in guard;rewrite CutWalk.values_ren in guard.
 pose proof(mf _ wf)as tree;rewrite fact_rename in tree.
 eapply(Endpoint.in_receiver J(rn f W)(rn f R)(Q(rn f W))S0(act f a)(rn f b)_ old dest(reflexive _ _)guard tree).
 intros K g mg v o p bank at_origin payment;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 let mv:=constr:(Banks.compose G J K f g mf mg)in apply(use _ _ mv (rn g S0)(rn g H)v o).
 pose proof(mg _ dim)as D;rewrite Depth.model_ren in D;unfold V in D;rewrite ArithmeticTermTowerBounds.iterate_rename in D.
 pose proof(mg _ rs)as rr;pose proof(mg _ hs)as hh;cbn [rename_formula]in rr,hh;rewrite Receiver.digit_ren in rr,hh.
 pose proof(mg _ tree)as wt;rewrite fact_rename in wt.
 unfold p,Endpoint.width in bank,at_origin;rewrite ArithmeticTermTowerBounds.iterate_rename in bank,at_origin.
 pose(E:=act g(act f a)).
 pose(witness:=construct K(rn g(rn f W))(rn g(rn f R))(rn g S0)(rn g H)v o E(rn g(rn f b))bank D rr hh wt at_origin payment).
 rewrite !parent_fields in witness|-*;unfold E,act,mapped in witness|-*.
 rewrite !ArithmeticEquality.rename_term_comp in witness;exact witness.
Qed.
Print Assumptions at_variable.
