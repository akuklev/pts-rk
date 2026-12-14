(** Bounded induction on the original lookup index. Every recursive call
    selects the real predecessor context below its sorted declaration. *)
From ManuscriptVariableFormation Require Origin Physical Links Board.
From ManuscriptFundedWeakLookup Require Import Funds.
From ManuscriptPassPreservation Require VariableContext.
From PTSrk.SelfConsistency Require Import ArithmeticContextSuccessorView ArithmeticFusedLookupIndex ArithmeticNaturalFunctionality
 ArithmeticTypedSourceContextStep ArithmeticTypedSourceContextOrigin ArithmeticFusedSymbolicVectorEquality ArithmeticCallBounds ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend). Local Abbreviation U:=(unary TSort).
Local Abbreviation old p:=(fact(p 1)(Succ(p 0))). Local Abbreviation VC:=Links.VC.value.
Definition goal(p s:env):=Imp(old p Natural[s 1;s 2])(Imp(old p Context[s 2;s 3])
 (Imp(old p Lookup[s 3;s 0;s 4])(Imp(old p Tree[s 5;cj(s 1)(s 3)])(Origin.has p(s 5)(s 2)(s 3)(s 0)(s 4))))).
Definition template:=goal(tailvars 6)Var.
Lemma literal p s:VC 6 template p s=goal p s.
Proof. unfold Links.VC.value,template,goal;cbn [subst_formula];rewrite !fact_subst,Origin.has_sub;reflexivity. Qed.
Lemma small:bounded template.
Proof. unfold template,goal;repeat (apply bounded_imp;[apply fact_bounded|]);apply Origin.small. Qed.
Definition entry G p i:=forall ds m C X b,derives G(old p Natural[ds;m])->derives G(old p Context[m;C])->
 derives G(old p Lookup[C;i;X])->derives G(old p Tree[b;cj ds C])->derives G(Origin.has p b m C i X).
Definition read G p i (row:derives G(Links.VC.row 5(p 0)template p i)):entry G p i.
Proof. intros ds m C X b dn ctx lk wf;pose(s:=fun j=>nth j[i;ds;m;C;X;b]Zero).
 assert(fit:forall j,j<6->derives G(Le(s j)(p 0))).
 { intros [|[|[|[|[|[|j]]]]]] h;try lia;first[exact(Workspace.field _ _ _ _ _ 1 lk)|exact(Workspace.field _ _ _ _ _ 0 dn)|
   exact(Workspace.field _ _ _ _ _ 1 dn)|exact(Workspace.field _ _ _ _ _ 1 ctx)|exact(Workspace.field _ _ _ _ _ 2 lk)|exact(Workspace.field _ _ _ _ _ 0 wf)]. }
 pose proof(Links.VC.use _ 5 _ _ p i s row(eq_reflexivity _ _)fit)as H;rewrite literal in H.
 exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ H dn)ctx)lk)wf). Qed.
Lemma make G p i (go:forall J f,mv G J f->entry J(act f p)(rn f i)):derives G(Links.VC.row 5(p 0)template p i).
Proof.
 apply Links.VC.intro;intros J f s mf _ eq.
 pose(a:=fun j=>match j with 0=>rn f i|_=>s j end).
 eapply(ArithmeticFusedSymbolicVectorEquality.transport J 6 template _ a).
 - intros [|j] h;[apply ArithmeticEquality.symmetry;exact eq|apply eq_reflexivity].
 - rewrite literal;do 4 apply imp_intro.
   apply(go _ f ltac:(intros F z;do 4 apply under;exact(mf _ z))(s 1)(s 2)(s 3)(s 4)(s 5));
   [do 3 apply under;apply here|apply under,under,here|apply under,here|apply here].
Qed.
Definition inspect G p ds m C X b i (ready:derives G(Board.ready p))
 (dn:derives G(old p Natural[ds;m]))(ctx:derives G(old p Context[m;C]))(lk:derives G(old p Lookup[C;i;X]))
 (wf:derives G(old p Tree[b;cj ds C]))
 (use:forall J f,mv G J f->forall D A x d g n v,let E:=act f p in derives J(Board.ready E)->
 derives J(ArithmeticTypedSourceContextStep.point(E 0)(E 1)(rn f b)(rn f ds)D A x d g n v)->
 derives J(old E Context[Succ n;ext D A])->derives J(old E Lookup[ext D A;rn f i;rn f X])->
 derives J(Origin.has E(rn f b)(Succ n)(ext D A)(rn f i)(rn f X))):
 derives G(Origin.has p b m C i X).
Proof.
 eapply(Physical.layer _ _ _ _ _ _ _ _ _ (Board.src _ _ ready)wf lk).
 intros J f mf D A x d g n v eq point;rewrite Origin.has_ren.
 pose proof(mf _ ready)as fund;rewrite Board.ready_ren in fund.
 pose proof(mf _ dn)as num;pose proof(mf _ ctx)as oldctx;pose proof(mf _ lk)as looked;rewrite fact_rename in num,oldctx,looked.
 pose(same:=ArithmeticNaturalFunctionality.natural_unique J _ _ _ _ _ (Board.src _ _ fund)
    (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ point)))) num).
 eapply Links.retarget;[exact same|exact eq|]. apply(use J f mf D A x d g n v fund point).
 - eapply two_equal;[exact(ArithmeticEquality.symmetry _ _ _ same)|exact(ArithmeticEquality.symmetry _ _ _ eq)|exact oldctx].
 - eapply ArithmeticCallArguments.three_equal;[exact(ArithmeticEquality.symmetry _ _ _ eq)|apply eq_reflexivity|apply eq_reflexivity|exact looked].
Qed.
Lemma zero G p (fund:derives G(Board.ready p)):entry G p Zero.
Proof. intros ds m C X b dn ctx lk wf;eapply(inspect _ _ _ _ _ _ _ _ fund dn ctx lk wf).
 intros J f mf D A x d g n v E paid info current hit;eapply Links.newest;
 [exact paid|Origin.field info 0|Origin.field info 2|Origin.field info 4|Origin.field info 5|exact current|exact hit]. Qed.
Lemma successor G p i (fund:derives G(Board.ready p))(ih:derives G(Links.VC.row 5(p 0)template p i)):entry G p(Succ i).
Proof.
 intros ds m C X b dn ctx lk wf;eapply(inspect _ _ _ _ _ _ _ _ fund dn ctx lk wf).
 intros J f mf D A x d g n v E paid info current hit.
 pose(src:=Board.src J E paid).
 pose(children:=ArithmeticContextSuccessorView.children J _ _ _ _ _ src current).
 pose(cap:=transitive _ _ _ _ (ArithmeticFusedLookupIndex.bound J _ _ _ _ _ _ src current hit)(Workspace.field _ _ _ _ _ 0 current)).
 eapply(VariableContext.tail_type J(E 0)(E 1)D A(rn f i)(rn f X)_ src hit);intros K h mh Y looked shift.
 rewrite Origin.has_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mh _ info)as info';rewrite ArithmeticTypedSourceContextStep.point_rename in info'.
 pose(found:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ info')))))).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ found);intros L k q mk le wf0.
 rewrite Origin.has_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mk _ info')as info0;rewrite ArithmeticTypedSourceContextStep.point_rename in info0.
 pose proof(mk _ (mh _ paid))as funds;rewrite !Board.ready_ren in funds.
 pose proof(mk _ (mh _ (and_left _ _ _ children)))as ctx0;pose proof(mk _ (mh _ (and_right _ _ _ children)))as scope;rewrite !fact_rename in ctx0,scope.
 pose proof(mk _ looked)as lk0;pose proof(mk _ shift)as sh0;rewrite fact_rename in lk0,sh0.
 pose proof(mk _ (mh _ (mf _ ih)))as before;rewrite !Links.VC.row_ren in before.
 pose(prev:=read L _ _ before _ _ _ _ q ltac:(Origin.field info0 2)ctx0 lk0 wf0).
 eapply Links.older;[exact funds| |exact prev|exact ctx0|exact scope|exact(mk _ (mh _ cap))|exact sh0].
 eapply transitive;[exact le|apply ArithmeticCallBounds.forget_successor;Origin.field info0 0].
Qed.
Theorem run G p i (fund:derives G(Board.ready p)):entry G p i.
Proof.
 assert(all:derives G(All(Links.VC.predicate 5(p 0)template p))).
 { apply Links.VC.all;[apply small| |].
   - apply make;intros J f mf;apply zero;pose proof(mf _ fund)as ff;rewrite Board.ready_ren in ff;exact ff.
   - intros J f j mf ih;apply(make J(act f p)(Succ j));intros K g mg;apply successor;
     [pose proof(mg _ (mf _ fund))as ff;rewrite !Board.ready_ren in ff;exact ff|pose proof(mg _ ih)as h;rewrite Links.VC.row_ren in h;exact h]. }
 pose proof(all_elim _ _ i all)as r;rewrite Links.VC.inst_row in r;exact(read _ _ _ r).
Qed.
Print Assumptions run.
