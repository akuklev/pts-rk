(** Compare an arbitrary independent typing at the literal shifted subject.
    The original replay provides the second proof in the extended context. *)
From Stdlib Require Import Lists.List.
From ManuscriptShiftComparison Require Recorded Same Replay.
From ManuscriptStandaloneWeak Require Input Site Lookup Receipt.
From ManuscriptFundedBoard Require Board.
From ManuscriptLookupPublish Require Cost.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticBinaryConstructors
 ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation sort := (unary TSort).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation le G x y := (derives G(Le x y)).

Lemma read G e tags Q V cap d C s T Z (tr:Agreement.trace G e tags)
 (raw_space:le G Q(e 0))(depth_space:le G V(e 18))(height_space:le G cap(e 8))
 (received:derives G(Receipt.result Q V(tj d C s T)cap))
 (use:forall J f,mv G J f->Recorded.measured J(act f e)(rn f d)(rn f C)(rn f s)(rn f T)->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Receipt.read _ _ _ _ _ _ received);intros J f mf P H dst dims pack.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ pack);intros K g p h mg tree dep paid.
 set(fg:=fun i=>g(f i)).
 assert(m:mv G K fg)by(intros A proof;unfold fg;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mg _ (mf _ proof))).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K fg m).
 pose(tr':=Recorded.trace_move _ _ _ _ _ m tr);pose(env:=Recorded.resources _ _ _ tr').
 pose proof(mg _ dst)as src;rewrite model_rename in src.
 pose proof(mg _ dims)as md;rewrite Depth.model_ren in md.
 rewrite !ArithmeticEquality.rename_term_comp in tree,dep,paid,src,md.
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename in tree;rewrite !ArithmeticEquality.rename_term_comp in tree. cbn [rename_term] in src;rewrite ArithmeticEquality.rename_term_comp in src.
 exact(Recorded.ProofRow _ _ _ _ _ _ p h
   (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ raw_space)src(Resources.original _ _ env)tree)
   (Carriers.height _ _ _ _ _ _ _ md(Resources.depth _ _ env)(m _ depth_space)dep)
   (transitive _ _ _ _ paid(m _ height_space))).
Qed.

Record room G (e:env) W V a := Room {
 raw_space:le G (Board.Q(Cost.donor W V)(Site.height a))(e 0);
 depth_space:le G (Board.V(Cost.donor W V)(Site.height a))(e 18);
 height_space:le G (Site.height a)(e 8)
}.
Arguments raw_space {_ _ _ _ _} _.
Arguments depth_space {_ _ _ _ _} _.
Arguments height_space {_ _ _ _ _} _.

Theorem classifiers G e tags W R V H a s T U
 (tr:Agreement.trace G e tags)(old_raw:derives G(raw W R))(old_depth:derives G(Depth.model V H))
 (old:Input.source G W R V H a)(fund:room G e W V a)(grow:le G W(e 0))
 (subject:derives G(row W R Shift[Zero;a 9;s]))(classifier:derives G(row W R Shift[Zero;a 10;T]))
 (independent:Recorded.measured G e(a 3)(ext(a 1)(a 4))s U):
 derives G(Same.family e (Succ(a 2)) T U).
Proof.
 pose(env:=Recorded.resources _ _ _ tr).
 pose(num:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow old_raw(Resources.original _ _ env)(Input.successor old)).
 eapply(read _ _ _ _ _ _ _ _ _ _ _ tr(raw_space fund)(depth_space fund)(height_space fund)
   (Replay.typed _ _ _ _ _ _ _ _ old_raw old_depth old subject classifier)).
 intros J f m chosen;rewrite Same.family_ren.
 pose proof(m _ num)as dn;rewrite fact_rename in dn.
 exact(Same.classifiers _ _ _ _ _ _ _ _ _ (Recorded.trace_move _ _ _ _ _ m tr)dn chosen
   (Recorded.move _ _ _ _ _ _ _ _ m independent)).
Qed.

Theorem ranks G e tags W R V H a X ac Y bc g j (b:=Lookup.at_sort a X ac)
 (tr:Agreement.trace G e tags)(old_raw:derives G(raw W R))(old_depth:derives G(Depth.model V H))
 (old:Input.source G W R V H b)(fund:room G e W V a)(grow:le G W(e 0))
 (subject:derives G(row W R Shift[Zero;X;Y]))
 (independent:Recorded.measured G e(a 3)(ext(a 1)(a 4))Y(sort bc))
 (first:derives G(row(e 0)(e 1)Natural[ac;g]))(second:derives G(row(e 0)(e 1)Natural[bc;j])):
 derives G(And(Eq ac bc)(Eq g j)).
Proof.
 pose(env:=Recorded.resources _ _ _ tr).
 pose(num:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow old_raw(Resources.original _ _ env)(Input.successor old)).
 eapply(read _ _ _ _ _ _ _ _ _ _ _ tr(raw_space fund)(depth_space fund)(height_space fund)
   (Replay.formation _ _ _ _ _ a X ac Y old_raw old_depth old subject)).
 intros J f m chosen.
 pose proof(m _ num)as dn;pose proof(m _ first)as n1;pose proof(m _ second)as n2;rewrite fact_rename in dn,n1,n2.
 exact(Same.ranks _ _ _ _ _ _ _ _ _ _ _ (Recorded.trace_move _ _ _ _ _ m tr)dn chosen
   (Recorded.move _ _ _ _ _ _ _ _ m independent)n1 n2).
Qed.
Print Assumptions classifiers.
Print Assumptions ranks.
