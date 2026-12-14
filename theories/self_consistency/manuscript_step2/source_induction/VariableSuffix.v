(** Track a declaration through the exact original lookup at a fixed tuple of
    checker tables.  The lookup depth only changes the amount of the offset. *)
From PublicLookupStep Require SuffixFrame.
From SuffixOrigin Require Origin Suffix.
From SubstitutionBinders Require Import Ops.
From OperandFrameWork Require External Fixed Internal Tables Resources.
From OperandOffset Require Original Caller OffsetFacts.
From CompletedOffset Require Table.
From CutConversion Require FrameOps.
From CutLocal Require CutProjection.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticContextSuccessorView ArithmeticOffsetShiftBridge ArithmeticRawSubstitutionCarrier
 ArithmeticOffsetShiftTotality ArithmeticOffsetShiftCoherenceSetup ArithmeticRawSubstitutionSetup ArithmeticShiftFunctionality
 ArithmeticOffsetLookupSyntax ArithmeticFusedSymbolicVectorClock ArithmeticParallelPassObservation ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticEquality.ArithmeticEquality ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation U := (unary TSort).
Local Abbreviation cx := (binary GExtend).
Definition anchor (e:nat->term) n A j := match j with 18=>n|19=>A|_=>e j end.
Lemma ready G e n A (w:derives G (World.ready e)) (sc:derives G (old e Scope [n;A])):
 derives G (World.ready (anchor e n A)).
Proof.
 pose (cfg:=and_left _ _ _ w). apply and_intro;[|exact (and_right _ _ _ w)].
 unfold ArithmeticRawSubstitutionSetup.conditions.
 apply and_intro;[slot 0 cfg|].
 apply and_intro;[slot 1 cfg|].
 apply and_intro;[slot 2 cfg|].
 apply and_intro;[slot 3 cfg|].
 apply and_intro;[slot 4 cfg|].
 apply and_intro;[slot 5 cfg|].
 apply and_intro;[slot 6 cfg|].
 apply and_intro;[slot 7 cfg|].
 apply and_intro;[slot 8 cfg|].
 apply and_intro;[exact sc|apply eq_reflexivity].
Qed.
Definition base (e v:nat->term) := formulas [
 old e Natural[v 0;v 1]; old e Context[v 1;v 2];old e Scope[v 1;v 3];
 old e Natural[v 4;v 5];old e Tree[v 6;tj(v 0)(v 2)(v 3)(U(v 4))]].
Definition track (e v:nat->term) i m C X := And (base e v)
 (And (Eq m (SuffixFrame.total (v 1) i))
 (And (SuffixFrame.mapping e (v 2) C (Succ i))
      (fact (e 13)(Succ (e 11)) Shift [Zero;Succ i;v 3;X]))).
Definition after (e:nat->term) i m C X := ArithmeticBoundedQuantifierBlocks.exists_block 7 (e 0)
 (track (acted (fun j=>7+j) e) Var (ArithmeticClauseFormula.up 7 i)(ArithmeticClauseFormula.up 7 m)
  (ArithmeticClauseFormula.up 7 C)(ArithmeticClauseFormula.up 7 X)).
Local Abbreviation sub := subst_term.
Local Abbreviation action s e := (fun i=>sub s (e i)).
Lemma base_sub e v s : subst_formula s (base e v)=base (action s e)(action s v).
Proof. unfold base;cbn [formulas subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma track_sub e v i m C X s:subst_formula s (track e v i m C X)=track (action s e)(action s v)
 (sub s i)(sub s m)(sub s C)(sub s X).
Proof. unfold track,SuffixFrame.mapping;cbn [subst_formula];rewrite base_sub,ArithmeticOffsetLookupSyntax.mapped_subst,
 Fixed.p_sub,fact_subst;reflexivity. Qed.
Lemma after_sub e i m C X s:subst_formula s (after e i m C X)=after (action s e)(sub s i)(sub s m)(sub s C)(sub s X).
Proof.
 unfold after;rewrite ArithmeticGroundHornSyntax.block_subst,track_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold track,base,SuffixFrame.mapping,SuffixFrame.total;cbn [formulas];unfold acted.
 unfold Tables.P,SquareWorld.instance,Tables.aux;cbn beta iota zeta.
 assert (slide:forall x,sub (ArithmeticGroundHornSyntax.lifts 7 s) (rn (fun j=>7+j) x)=rn (fun j=>7+j) (sub s x))
   by (intro;apply ArithmeticGroundHornSyntax.lifted_up).
 repeat rewrite slide;reflexivity.
Qed.
Lemma track_ext e E v V i m C X (ee:forall j,e j=E j) (vv:forall j,j<7->v j=V j):
 track e v i m C X=track E V i m C X.
Proof.
 unfold track,base,SuffixFrame.mapping,SuffixFrame.total,Tables.P,SquareWorld.instance,Tables.aux;cbn [formulas].
 repeat rewrite ee. repeat rewrite vv by lia. reflexivity.
Qed.
Lemma after_ext e E i m C X (eq:forall j,e j=E j):after e i m C X=after E i m C X.
Proof. unfold after;rewrite eq;f_equal;apply track_ext;[intro j;unfold acted;rewrite eq;reflexivity|reflexivity]. Qed.
Lemma track_ren e v i m C X f:rename_formula f (track e v i m C X)=track (acted f e)(acted f v)(rn f i)(rn f m)(rn f C)(rn f X).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,track_sub,!ArithmeticSubstitutionComposition.term_variables.
 apply track_ext;intros;apply ArithmeticSubstitutionComposition.term_variables. Qed.
Lemma after_ren e i m C X f:rename_formula f (after e i m C X)=after (acted f e)(rn f i)(rn f m)(rn f C)(rn f X).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,after_sub,!ArithmeticSubstitutionComposition.term_variables.
 apply after_ext;intro;apply ArithmeticSubstitutionComposition.term_variables. Qed.
Lemma small e i m C X:bounded (after e i m C X).
Proof. unfold after;apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold track,base,SuffixFrame.mapping;
 cbn [formulas];repeat first [apply fact_bounded|apply ArithmeticOffsetLookupSyntax.mapped_bounded|
   apply bounded_and|apply bounded_eq]. Qed.
Lemma pack G e v i m C X (row:derives G(track e v i m C X)):derives G(after e i m C X).
Proof.
 pose(b:=and_left _ _ _ row).
 eapply (ArithmeticWitnessAssignments.witnesses _ 7 _ _ v).
 - intros [|[|[|[|[|[|[|j]]]]]]] h;try lia;
 apply ArithmeticDiscreteOrder.reflects;
 first [exact (field_bound _ _ _ _ _ 0 ltac:(slot 0 b))|exact (field_bound _ _ _ _ _ 1 ltac:(slot 0 b))|
 exact (field_bound _ _ _ _ _ 1 ltac:(slot 1 b))|exact (field_bound _ _ _ _ _ 1 ltac:(slot 2 b))|
 exact (field_bound _ _ _ _ _ 0 ltac:(slot 3 b))|exact (field_bound _ _ _ _ _ 1 ltac:(slot 3 b))|
 exact (field_bound _ _ _ _ _ 0 ltac:(slot 4 b))].
 - rewrite track_sub,!ArithmeticLocalAssignments.assign_up.
   erewrite track_ext;[exact row|intro;apply ArithmeticLocalAssignments.assign_up|
      intros j hj;apply ArithmeticLocalAssignments.assign_before;exact hj].
Qed.
Lemma unpack G e i m C X Z (h:derives G(after e i m C X))
 (use:forall J f v,extends G J f->derives J(track (acted f e) v (rn f i)(rn f m)(rn f C)(rn f X))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply (ArithmeticBoundedQuantifierBlocks.eliminate 7);[|exact h].
 apply (use _ _ Var (under_block 7 G (e 0) _));apply here. Qed.

Lemma snoc G e v i m C X A Y (w:derives G(World.ready e))
 (tables:derives G(Tables.rows(e 6)(Tables.aux e)))
 (row:derives G(track e v i m C X)) (context:derives G(old e Context[Succ m;cx C A]))
 (hk:derives G(Le(Succ(Succ i))(e 0))) (sh:derives G(old e Shift[Zero;X;Y])):
 derives G(track e v (Succ i)(Succ m)(cx C A) Y).
Proof.
 pose(b:=and_left _ _ _ row). pose(z:=and_right _ _ _ row).
 pose(depth:=and_left _ _ _ z). pose(maps:=and_right _ _ _ z).
 pose(a:=anchor e (v 1)(v 3)). pose(sc:=ltac:(slot 2 b):derives G(old e Scope[v 1;v 3])).
 pose(ww:=ready _ e _ _ w sc). apply and_intro;[exact b|];apply and_intro.
 - unfold SuffixFrame.total. eapply transitivity;[apply successor;exact depth|apply symmetry,arithmetic,addition_successor].
 - apply and_intro.
   + exact (SuffixFrame.snoc G a (v 2) C A m (Succ i) ww tables ltac:(slot 1 b) hk context (and_left _ _ _ maps)).
   + exact (Origin.advance G (OffsetFacts.wide e)(e 0)(e 1)(e 2)(e 3)(v 1)(Succ i)(v 3) X Y
       (OffsetFacts.wider _ _ w)(SuffixFrame.old_model _ _ w) ltac:(slot 2 w)
       (ArithmeticRawSubstitutionSetup.offset_capacity _ _ (and_left _ _ _ w)) (reflexive _ _)
       hk sc (and_right _ _ _ maps) (External.old_at _ _ _ _ w sh)).
Qed.
Print Assumptions snoc.

Lemma first G e v X (w:derives G(World.ready e)) (tables:derives G(Tables.rows(e 6)(Tables.aux e)))
 (b:derives G(base e v)) (ctx:derives G(old e Context[Succ(v 1);cx(v 2)(v 3)]))
 (look:derives G(old e Lookup[cx(v 2)(v 3);Zero;X])):
 derives G(track e v Zero (Succ(v 1))(cx(v 2)(v 3)) X).
Proof.
 pose(sc:=ltac:(slot 2 b):derives G(old e Scope[v 1;v 3])).
 pose (a:=anchor e (v 1)(v 3)). pose (ww:=ready _ e _ _ w sc).
 pose (room:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G (v 1)))
    (SuffixFrame.bound_field _ e _ _ 0 ctx)).
 apply and_intro;[exact b|apply and_intro;[apply symmetry,arithmetic,addition_zero|apply and_intro]].
 - exact (SuffixFrame.snoc _ a (v 2)(v 2)(v 3)(v 1) Zero ww tables ltac:(slot 1 b) room ctx
      (SuffixFrame.initial _ a (v 2) ww tables)).
 - pose (p:=fun j=>nth j [e 11;e 2;e 12;e 13;e 3;e 0;e 1;e 2;e 3;v 1;v 3;v 3] Zero).
   assert (fund:derives G(Suffix.setup p)).
   { apply and_intro;[exact(OffsetFacts.wider _ _ w)|apply and_intro;[exact(SuffixFrame.old_model _ _ w)|]].
     apply and_intro;[slot 2 w|apply and_intro;[exact(ArithmeticRawSubstitutionSetup.offset_capacity _ _ (and_left _ _ _ w))|]].
     apply and_intro;[apply reflexive|apply and_intro;exact sc]. }
   pose (obs:=External.old_at _ _ _ _ w look).
   exact (and_left _ _ _ (imp_elim _ _ _ (Suffix.hit_root _ p (v 2)(v 2) X X fund obs obs) room)).
Qed.

Lemma consume G e v ds C m i X b (w:derives G(World.ready e)) (tables:derives G(Tables.rows(e 6)(Tables.aux e)))
 (row:derives G(track e v i m C X)) (dn:derives G(old e Natural[ds;m])) (ct:derives G(old e Context[m;C]))
 (wf:derives G(old e Tree[b;cj ds C])):
 derives G(Projected.member(e 4)(Succ(e 2))(tj ds C X(U(v 4)))).
Proof.
 pose (bs:=and_left _ _ _ row). pose (p:=and_right _ _ _ row). pose (len:=and_left _ _ _ p).
 pose (mapoff:=and_right _ _ _ p). pose (a:=anchor e (v 1)(v 3)).
 pose (ww:=ready _ e _ _ w ltac:(slot 2 bs):derives G(World.ready a)).
 pose (depth:=two_equal _ _ _ Natural _ _ _ _ (eq_reflexivity _ _) len dn).
 pose (context:=two_equal _ _ _ Context _ _ _ _ len (eq_reflexivity _ _) ct).
 pose (pr:=CutProjection.project _ (e 2)(e 3)(e 4)b _ ltac:(slot 2 w) ltac:(slot 3 w)
      (External.old_at _ _ _ _ w wf)).
 pose (block:=SuffixFrame.finish _ a (v 0)(v 2) i ds C ww tables ltac:(slot 0 bs) ltac:(slot 1 bs)
     depth context pr (and_left _ _ _ mapoff)).
 pose (s:=Caller.address (v 0)(v 2) ds C (Succ i)).
 pose (ff:=and_left _ _ _ block:derives G(fr Fixed.template s a)).
 pose (src:=ltac:(slot 4 bs):derives G(source a (v 6)(tj (v 0)(v 2)(v 3)(U(v 4))))).
 pose (hk:=SuffixFrame.amount_bound _ a (v 1) i ds depth).
 assert (paid:forall j,j<6->derives G(Le(s j)(a 5))).
 { intros [|[|[|[|[|[|j]]]]]] h;try lia;first [exact(Internal.idx _ a _ _ 0 ww ltac:(slot 0 bs))|
   exact(Internal.idx _ a _ _ 1 ww ltac:(slot 1 bs))|exact(Internal.idx _ a _ _ 0 ww depth)|
   exact(Internal.idx _ a _ _ 1 ww context)|apply zero|exact(transitive _ _ _ _ hk (Resources.raw_small _ _ ww))]. }
 assert (ug:derives G(Le (U(v 4))(a 0))).
 { pose (h:=SuffixFrame.bound_field _ a _ _ 1 src). eapply transitive;[|exact h].
   do 3 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
   apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 pose (g:=OffsetFacts.fixed_sort _ a s (v 1)(v 4)(v 5) ww
   (Fixed.classification _ a s (v 1) ww ff ltac:(slot 0 bs)) ltac:(slot 3 bs)
   (SuffixFrame.bound_field _ a _ _ 1 ltac:(slot 0 bs)) ug).
 exact (Original.operand _ Fixed.template a (v 6) s (v 3)(U(v 4)) X (U(v 4)) Fixed.small
    Fixed.destination Fixed.classification Table.fixed_rules ww src ff paid (and_right _ _ _ mapoff) g).
Qed.
Print Assumptions first.
Print Assumptions consume.
