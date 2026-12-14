(** Physical formation of the literal lookup classifier for every index. *)
From SourceInduction Require VariableContext VariableSuffix VariableTrace.
From SubstitutionBinders Require Import Ops.
From PublicLookupStep Require SuffixFrame.
From OriginalContext Require Declaration Descent.
From TreePilot Require Complete Steps.
From OperandFrameWork Require Funding Tables.
From OriginalCutAllocation Require Price Root.
From PTSrk.SelfConsistency Require Import ArithmeticContextSuccessorView ArithmeticTypedSourceTreeViews
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedVariable
 ArithmeticModelCarrier ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn:=rename_term.
Local Abbreviation cx:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rr Q R op xs:=(fact R(Succ Q)op xs).
Definition formed W S ds C X:=ArithmeticBoundedQuantifierBlocks.exists_block 2 W
 (rr (up 2 W)(up 2 S) Tree[Var 0;tj(up 2 ds)(up 2 C)(up 2 X)(U(Var 1))]).
Lemma formed_ren W S ds C X f:rename_formula f(formed W S ds C X)=formed(rn f W)(rn f S)(rn f ds)(rn f C)(rn f X).
Proof. unfold formed;rewrite ArithmeticBoundedClauseSyntax.block_rename,fact_rename;cbn [map rename_term];
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G W S ds C X g c (tree:derives G(rr W S Tree[c;tj ds C X(U g)])):derives G(formed W S ds C X).
Proof.
 apply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>nth i [c;g] Zero)).
 - intros [|[|i]] h;try lia;cbn [nth].
   + exact(SuffixFrame.bound_field _ (fun i=>nth i [W;S] Zero) _ _ 0 tree).
   + pose (size:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 tree)). eapply transitive;[|exact size].
     do 4(eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
     apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
 - rewrite fact_subst;cbn [map subst_term];rewrite Declaration.tj_sub,ArithmeticTypedVariable.unary_subst,
    !ArithmeticLocalAssignments.assign_up;exact tree.
Qed.
Lemma materialize G e ds C X g W S (w:derives G(World.ready e))
 (dest:derives G(model W S(Succ W)))(paid:derives G(Le(Complete.carrier(e 2))W))
 (pr:derives G(Projected.member(e 4)(Succ(e 2))(tj ds C X(U g)))):derives G(formed W S ds C X).
Proof.
 eapply ex_elim;[exact(Complete.regenerate _ (e 2)(e 3)(e 4)_ ltac:(slot 2 w) ltac:(slot 3 w) pr)|].
 unfold shift_formula;rewrite formed_ren.
 match goal with |-derives (?H::?K) _=>pose (J1:=H::K);pose (mf:=under_binder G H);pose (p:=and_right _ _ _ (here K H)) end.
 eapply ex_elim;[exact(and_right _ _ _ p)|]. unfold shift_formula;rewrite formed_ren.
 match goal with |-derives (?F::?L) _=>pose (mg:=under_binder J1 F);pose (src:=and_right _ _ _ (and_right _ _ _ (here L F))) end.
 pose proof(mg _ (and_left _ _ _ p))as sm;rewrite model_rename in sm.
 pose proof(mg _ (mf _ dest))as target;rewrite !model_rename in target.
 eapply pack;exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mg _ (mf _ paid))sm target src).
Qed.

Lemma in_world G e ds C m i X b W S (w:derives G(World.ready e))(tabs:derives G(Tables.rows(e 6)(Tables.aux e)))
 (dest:derives G(model W S(Succ W)))(room:derives G(Le(Complete.carrier(e 2))W))
 (dn:derives G(old e Natural[ds;m]))(ct:derives G(old e Context[m;C]))(lk:derives G(old e Lookup[C;i;X]))
 (fit:derives G(Le(Succ i)m))(wf:derives G(old e Tree[b;cj ds C])):derives G(formed W S ds C X).
Proof.
 pose(path:=VariableTrace.all_indices _ e i w tabs m ds C X b dn ct lk fit wf).
 eapply(VariableSuffix.unpack _ e _ _ _ _ _ path);intros J f v mf row;rewrite formed_ren.
 pose proof(mf _ w)as ww;rewrite World.ready_ren in ww. pose proof(mf _ tabs)as tt0;rewrite SuffixFrame.tables_ren in tt0.
 pose proof(mf _ dn)as len;pose proof(mf _ ct)as ctx;pose proof(mf _ wf)as tr;rewrite fact_rename in len,ctx,tr.
 pose(proof:=VariableSuffix.consume _ (acted f e) v _ _ _ _ _ _ ww tt0 row len ctx tr).
 pose proof(mf _ dest)as dm;rewrite model_rename in dm.
 eapply(materialize _ (acted f e));[exact ww|exact dm| |exact proof].
 pose proof(mf _ room)as z;change (derives J(Le(rn f(Complete.carrier(e 2)))(rn f W))) in z.
 rewrite Complete.carrier_ren in z;exact z.
Qed.

Lemma allocate G Q R n d D A g c Z (sm:derives G(model Q R(Succ Q)))(scope:derives G(rr Q R Scope[n;A]))
 (tree:derives G(rr Q R Tree[c;tj d D A(U g)]))
 (use:forall J f e,extends G J f->e 0=rn f Q->e 1=rn f R->e 2=Price.destination(rn f Q)->
 derives J(World.ready e)->derives J(Tables.rows(e 6)(Tables.aux e))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Root.allocate _ Q R n d D (U g) A _ sm scope (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 tree))).
 intros J f O X S0 C T W H P e mf w _.
 eapply(Funding.unpack J e);intros K h tabs mh t. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(z:=Funding.place(acted h e)tabs). pose proof(mh _ w)as ww;rewrite World.ready_ren in ww.
 eapply(use K (fun j=>h(f j)) z);[intros F a;pose proof(mh _ (mf _ a))as b;now rewrite ArithmeticDomainSyntax.rename_formula_comp in b|
 apply ArithmeticEquality.rename_term_comp|apply ArithmeticEquality.rename_term_comp| |exact ww|exact t].
 change(rn h(Price.destination(rn f Q))=Price.destination(rn (fun j=>h(f j)) Q)).
 rewrite Price.dest_ren,ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Definition width Q:=Complete.carrier(Price.destination Q).
Lemma width_ren Q f:rn f(width Q)=width(rn f Q).
Proof. unfold width;rewrite Complete.carrier_ren,Price.dest_ren;reflexivity. Qed.
Local Ltac carried mf h name := pose proof(mf _ h) as name;rewrite ?model_rename,?fact_rename in name.
Lemma funded G Q R n d D A g c ds C m i X b W S
 (sm:derives G(model Q R(Succ Q)))(scope:derives G(rr Q R Scope[n;A]))(tree:derives G(rr Q R Tree[c;tj d D A(U g)]))
 (dest:derives G(model W S(Succ W)))(room:derives G(Le(width Q)W))
 (dn:derives G(rr Q R Natural[ds;m]))(ct:derives G(rr Q R Context[m;C]))(lk:derives G(rr Q R Lookup[C;i;X]))
 (fit:derives G(Le(Succ i)m))(wf:derives G(rr Q R Tree[b;cj ds C])):derives G(formed W S ds C X).
Proof.
 eapply(allocate _ Q R n d D A g c _ sm scope tree).
 intros J f e mf q r w ww tabs;rewrite formed_ren. eapply(in_world _ e _ _ (rn f m)(rn f i)_ (rn f b));[exact ww|exact tabs| | | | | |exact(mf _ fit)|].
 - carried mf dest dm;exact dm.
 - rewrite w. pose proof(mf _ room)as z;change(derives J(Le(rn f(width Q))(rn f W)))in z;rewrite width_ren in z;exact z.
 - rewrite q,r;carried mf dn h;exact h.
 - rewrite q,r;carried mf ct h;exact h.
 - rewrite q,r;carried mf lk h;exact h.
 - rewrite q,r;carried mf wf h;exact h.
Qed.

Theorem at_lookup G Q R W S ds C m i X b
 (sm:derives G(model Q R(Succ Q)))(dest:derives G(model W S(Succ W)))(room:derives G(Le(width Q)W))
 (dn:derives G(rr Q R Natural[ds;m]))(ct:derives G(rr Q R Context[m;C]))(lk:derives G(rr Q R Lookup[C;i;X]))
 (fit:derives G(Le(Succ i)m))(wf:derives G(rr Q R Tree[b;cj ds C])):derives G(formed W S ds C X).
Proof.
 pose (e:=fun j=>nth j [Q;R] Zero). eapply(VariableTrace.parts G e ds C m i X b _ sm dn ct lk wf).
 intros J f d n D A mf E _ _ p s ctx _ tr. rewrite formed_ren.
 carried mf sm mm. pose(sc:=and_right _ _ _ (ArithmeticContextSuccessorView.children _ _ _ _ _ _ mm ctx)).
 eapply(Descent.open_found _ _ _ _ _ _ _ _ (Declaration.from_wf _ _ _ _ _ _ _ _ _ mm p s tr)).
 intros K h x g gv mh _ tree _. rewrite formed_ren.
 eapply(funded _ (rn h(rn f Q))(rn h(rn f R))(rn h n)(rn h d)(rn h D)(rn h A) g x _ _
    (rn h(rn f m))(rn h(rn f i))_ (rn h(rn f b))).
 all:first [carried mh mm z;exact z|carried mh sc z;exact z|exact tree|carried mf dest z;carried mh z zz;exact zz|
  pose proof(mh _ (mf _ room)) as z;change(derives K(Le(rn h(rn f(width Q)))(rn h(rn f W))))in z;
  rewrite !width_ren in z;exact z|carried mf dn z;carried mh z zz;exact zz|carried mf ct z;carried mh z zz;exact zz|
  carried mf lk z;carried mh z zz;exact zz|exact(mh _ (mf _ fit))|carried mf wf z;carried mh z zz;exact zz].
Qed.
Print Assumptions in_world.
Print Assumptions at_lookup.
