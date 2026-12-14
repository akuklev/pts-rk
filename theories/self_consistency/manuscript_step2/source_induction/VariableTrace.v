(** Bounded lookup induction in the original context proof. The seven
    witnesses always belong to the original checker, even at positive index. *)
From SourceInduction Require VariableContext VariableSuffix.
From SuffixOrigin Require Views.
From PublicLookupStep Require SuffixFrame.
From OriginalContext Require Declaration Descent Subtree.
From ProjectedWF Require Labels.
From SubstitutionBinders Require Import Ops.
From OperandFrameWork Require Tables.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticContextSuccessorView ArithmeticFactTransport
 ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality ArithmeticParallelPassObservation ArithmeticCallCongruence
 ArithmeticCallArguments ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticEquality.ArithmeticEquality ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn:=rename_term.
Local Abbreviation cx:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Module VC:=ArithmeticFusedSymbolicVectorClock.ArithmeticFusedSymbolicVectorClock.
Local Abbreviation after:=VariableSuffix.after.
Definition vals (xs:list term) j:=nth j xs Zero.
Definition answer := after (fun j=>Var(4+j))(Var 0)(Var 1)(Var 2)(Var 3).
Lemma value e s:VC.value 4 answer e s=after e (s 0)(s 1)(s 2)(s 3).
Proof. unfold VC.value,answer;rewrite VariableSuffix.after_sub;apply VariableSuffix.after_ext;intro j;
 unfold VC.assignment;cbn [subst_term];replace (4+j-4) with j by lia;reflexivity. Qed.
Lemma agree G e i m C D n X (cm:derives G(Eq m n))(cd:derives G(Eq C D))(src:derives G(after e i m C X)):
 derives G(after e i n D X).
Proof.
 pose (s:=vals [i;m;C;X]). pose (t:=vals [i;n;D;X]).
 change (derives G(after e (t 0)(t 1)(t 2)(t 3))).
 rewrite <-value. apply (ArithmeticFusedSymbolicVectorEquality.transport _ 4 _ _ s).
 - intros [|[|[|[|j]]]] h;try lia;first [exact cm|exact cd|apply eq_reflexivity].
 - rewrite value;exact src.
Qed.

Lemma parts G e ds C m i X b Z (sm:derives G(model(e 0)(e 1)(Succ(e 0))))
 (dn:derives G(old e Natural[ds;m]))(ct:derives G(old e Context[m;C]))(lk:derives G(old e Lookup[C;i;X]))
 (wf:derives G(old e Tree[b;cj ds C]))
 (use:forall J f d n D A,extends G J f->let E:=acted f e in
 derives J(Eq(Succ n)(rn f m))->derives J(Eq(cx D A)(rn f C))->
 derives J(old E Natural[d;n])->derives J(old E Natural[rn f ds;Succ n])->
 derives J(old E Context[Succ n;cx D A])->derives J(old E Lookup[cx D A;rn f i;rn f X])->
 derives J(old E Tree[rn f b;cj(rn f ds)(cx D A)])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (VariableContext.at_lookup _ _ _ _ _ _ _ _ _ sm wf lk);intros J f d n D A mf site.
 pose (cd:=and_left _ _ _ site). pose (len:=and_right _ _ _ site).
 pose (sn:=and_right _ _ _ len). pose proof(mf _ sm) as mm;rewrite model_rename in mm.
 pose proof(mf _ dn) as dd;rewrite fact_rename in dd.
 pose (mn:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ mm dd sn).
 eapply(use J f d n D A mf);[apply symmetry;exact mn|apply symmetry;exact cd|exact(and_left _ _ _ len)|exact sn| | |].
 - eapply two_equal;[exact mn|exact cd|pose proof(mf _ ct)as s;rewrite fact_rename in s;exact s].
 - eapply ArithmeticCallArguments.three_equal;[exact cd|apply eq_reflexivity|apply eq_reflexivity|pose proof(mf _ lk)as s;rewrite fact_rename in s;exact s].
 - eapply two_equal;[apply eq_reflexivity| |pose proof(mf _ wf)as s;rewrite fact_rename in s;exact s].
   do 2 (apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|]);exact cd.
Qed.
Definition goal (e s:nat->term):=Imp(old e Natural[s 2;s 1])(Imp(old e Context[s 1;s 3])
 (Imp(old e Lookup[s 3;s 0;s 4])(Imp(Le(Succ(s 0))(s 1))(Imp(old e Tree[s 5;cj(s 2)(s 3)])(after e (s 0)(s 1)(s 3)(s 4)))))).
Definition template:=goal (fun j=>Var(6+j)) Var.
Lemma goal_value e s:VC.value 6 template e s=goal e s.
Proof. unfold VC.value,template,goal;cbn [subst_formula];rewrite !fact_subst,VariableSuffix.after_sub.
 do 5 f_equal. Qed.
Lemma small:bounded template.
Proof. unfold template,goal;do 5(apply bounded_imp;[first [apply fact_bounded|apply bounded_le]|]);apply VariableSuffix.small. Qed.

Definition entry G e i := forall m ds C X b, derives G(old e Natural[ds;m])->derives G(old e Context[m;C])->
 derives G(old e Lookup[C;i;X])->derives G(Le(Succ i)m)->derives G(old e Tree[b;cj ds C])->derives G(after e i m C X).
Definition read G e i (row:derives G(VC.row 5(e 0)template e i)):entry G e i.
Proof.
 intros m ds C X b dn ct lk fits wf. pose(s:=vals[i;m;ds;C;X;b]).
 assert (fit:forall j,j<6->derives G(Le(s j)(e 0))).
 { intros [|[|[|[|[|[|j]]]]]] h;try lia;first[exact(SuffixFrame.bound_field _ e _ _ 1 lk)|
   exact(SuffixFrame.bound_field _ e _ _ 1 dn)|exact(SuffixFrame.bound_field _ e _ _ 0 dn)|
   exact(SuffixFrame.bound_field _ e _ _ 1 ct)|exact(SuffixFrame.bound_field _ e _ _ 2 lk)|exact(SuffixFrame.bound_field _ e _ _ 0 wf)]. }
 pose proof(VC.use _ 5 _ _ e i s row (eq_reflexivity _ _) fit) as q;rewrite goal_value in q.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ q dn)ct)lk)fits)wf).
Qed.
Lemma make_row G e i (go:forall J f,extends G J f->entry J (acted f e)(rn f i)):
 derives G(VC.row 5(e 0)template e i).
Proof.
 apply VC.intro;intros J f s mf _ eq.
 pose (v:=vals[rn f i;s 1;s 2;s 3;s 4;s 5]).
 apply (ArithmeticFusedSymbolicVectorEquality.transport _ 6 _ _ v).
 - intros [|[|[|[|[|[|j]]]]]] h;try lia;first [apply symmetry;exact eq|apply eq_reflexivity].
 - rewrite goal_value. unfold goal;do 5 apply imp_intro.
   assert (mz:extends G _ f) by (intros F h;do 5 apply under;apply mf;exact h).
   apply(go _ f mz (s 1)(s 2)(s 3)(s 4)(s 5));[do 4 apply under;apply here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Qed.

Local Ltac carry m h name := pose proof(m _ h) as name;rewrite ?fact_rename,?model_rename,?World.ready_ren,
 ?SuffixFrame.tables_ren,?VC.row_ren,?VariableSuffix.after_ren in name.
Lemma initial G e (w:derives G(World.ready e))(tabs:derives G(Tables.rows(e 6)(Tables.aux e))):entry G e Zero.
Proof.
 intros m ds C X b dn ct lk _ wf. pose(sm:=SuffixFrame.old_model _ _ w).
 eapply(parts G e ds C m Zero X b _ sm dn ct lk wf).
 intros J f d n D A mf E mn cd pred next ctx obs tree. rewrite VariableSuffix.after_ren.
 eapply (agree _ E _ (Succ n)(cx D A));[exact mn|exact cd|].
 carry mf sm mm. pose (found:=Declaration.from_wf J (E 0)(E 1)(rn f b) d n (rn f ds) D A mm pred next tree).
 eapply(Descent.open_found _ _ _ _ _ _ _ _ found).
 intros K h x g gv mh _ tr grade;rewrite VariableSuffix.after_ren,ArithmeticBinaryConstructors.binary_rename.
 carry mf w w1. carry mh w1 ww. carry mf tabs t1. carry mh t1 tt0. carry mh ctx cc. carry mh pred dd. carry mh obs oo.
 pose (z:=acted h E). pose (v:=vals [rn h d;rn h n;rn h D;rn h A;g;gv;x]).
 pose (cc0:=ArithmeticContextSuccessorView.children K(z 0)(z 1)(v 1)(v 2)(v 3)(SuffixFrame.old_model _ _ ww)cc).
 eapply(VariableSuffix.pack _ z v). eapply VariableSuffix.first;[exact ww|exact tt0| |exact cc|exact oo].
 unfold VariableSuffix.base;cbn [formulas]. repeat (apply and_intro;[first [exact dd|exact(and_left _ _ _ cc0)|exact(and_right _ _ _ cc0)|exact grade|exact tr]|]);apply eq_reflexivity.
Qed.

Lemma previous G e b ds d n D A (sm:derives G(model(e 0)(e 1)(Succ(e 0))))
 (dn:derives G(old e Natural[d;n]))(sn:derives G(old e Natural[ds;Succ n]))(wf:derives G(old e Tree[b;cj ds(cx D A)])):
 derives G(Subtree.has(e 0)(e 1)b d D).
Proof.
 eapply(Descent.open_found _ _ _ _ _ _ _ _ (Declaration.from_wf _ _ _ _ _ _ _ _ _ sm dn sn wf)).
 intros J f x g gv mf less tr _;rewrite Subtree.has_ren. carry mf sm mm.
 eapply Subtree.grow;[apply ArithmeticCallBounds.forget_successor;exact less|].
 eapply (Subtree.from_tree _ _ _ x (Labels.typing(pair_term(rn f A)(U g))));[exact mm|exact tr].
Qed.

Lemma advance G e i (w:derives G(World.ready e))(tabs:derives G(Tables.rows(e 6)(Tables.aux e)))
 (row:derives G(VC.row 5(e 0)template e i)):entry G e (Succ i).
Proof.
 intros m ds C X b dn ct lk fits wf. pose(sm:=SuffixFrame.old_model _ _ w).
 eapply(parts G e ds C m (Succ i) X b _ sm dn ct lk wf).
 intros J f d n D A mf E mn cd pred next ctx obs tree. rewrite VariableSuffix.after_ren.
 eapply (agree _ E _ (Succ n)(cx D A));[exact mn|exact cd|]. carry mf sm mm.
 pose(prev:=previous _ E _ _ _ _ _ _ mm pred next tree).
 assert (le:derives J(Le(Succ(Succ(rn f i)))(Succ n))) by
 (eapply right_equality;[apply symmetry;exact mn|exact(mf _ fits)]).
 eapply(SuffixOrigin.Views.at_succ J (E 0)(E 1) D A (rn f i)(rn f X) _ mm obs).
 intros K h mh Y older shift. rewrite VariableSuffix.after_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mh _ prev) as pp;rewrite Subtree.has_ren in pp.
 eapply ex_elim;[exact pp|]. unfold shift_formula;rewrite VariableSuffix.after_ren,ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?F::?J0) _=>pose (mk:=under_binder K F);pose (before:=and_right _ _ _ (here J0 F)) end.
 pose (z:=acted S(acted h E)). carry mf w w0. carry mh w0 w1. carry mk w1 ww.
 carry mf tabs t0. carry mh t0 t1. carry mk t1 tt0.
 carry mf row r0. carry mh r0 r1. carry mk r1 rr0.
 carry mh ctx c0. carry mk c0 cc. carry mh pred d0. carry mk d0 dd.
 carry mk older ol. carry mk shift sh.
 pose (prefix_rows:=ArithmeticContextSuccessorView.children _ (z 0)(z 1)(rn S(rn h n))(rn S(rn h D))(rn S(rn h A))
    (SuffixFrame.old_model _ z ww) cc).
 pose (oldroom:=ArithmeticDiscreteOrder.reflects _ _ _ (mk _ (mh _ le))).
 pose (pr:=read _ z _ rr0 _ _ _ _ (Var 0) dd (and_left _ _ _ prefix_rows) ol oldroom before).
 eapply (VariableSuffix.unpack _ z _ _ _ _ _ pr). intros L k v ml tr. rewrite VariableSuffix.after_ren,ArithmeticBinaryConstructors.binary_rename.
 carry ml ww www. carry ml tt0 tables0. carry ml cc context0. carry ml sh image.
 eapply (VariableSuffix.pack _ _ v),VariableSuffix.snoc;[exact www|exact tables0|exact tr|exact context0| |exact image].
 eapply transitive;[exact(ml _ (mk _ (mh _ le)))|exact(SuffixFrame.bound_field _ (acted k z) _ _ 0 context0)].
Qed.
Theorem all_indices G e i (w:derives G(World.ready e))(tabs:derives G(Tables.rows(e 6)(Tables.aux e))):entry G e i.
Proof.
 assert (rows:derives G(All(VC.predicate 5(e 0)template e))).
 { eapply VC.all;[exact small| |].
   - apply make_row;intros J f mf. carry mf w ww. carry mf tabs tt0. exact(initial J (acted f e) ww tt0).
   - intros J f h mf ih. apply (make_row J (acted f e) (Succ h));intros K g mg. carry mf w w0. carry mg w0 ww.
     carry mf tabs t0. carry mg t0 tt0. carry mg ih rr0. exact(advance _ _ _ ww tt0 rr0). }
 pose proof(all_elim _ _ i rows) as row;rewrite VC.inst_row in row;exact(read _ _ _ row).
Qed.
Print Assumptions all_indices.
