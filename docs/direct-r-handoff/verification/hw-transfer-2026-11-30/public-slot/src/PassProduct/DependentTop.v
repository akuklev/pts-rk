(** A changed product at the principal old classifier of the public pass. *)
From SubstitutionBinders Require Import Ops.
From TreePilot Require Complete.
From ParallelDigit Require Spine.
From CutTransform Require VarCut.
From LocalLookup Require PassOne PassSingle PassCallee PassNodes PassClause PassPrincipal PublicWidth LogWidth.
From PassProduct Require Open Rows SelectedGrade ObservedChildren TopFiber.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassNodeView ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation
 ArithmeticGroundHornSyntax ArithmeticCheckerRules ArithmeticNaturalFunctionality ArithmeticModelCarrier
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cap v i := (LogWidth.wide (PublicWidth.base v) i).
Local Abbreviation pi := (binary TPi).
Local Abbreviation U := (unary TSort).
Local Abbreviation top := (unary TVar (nc 0)).
Local Abbreviation ctx := (binary GExtend).
Local Abbreviation mem M W := (Projected.member M (Succ W)).
Local Abbreviation share := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation obs := ArithmeticParallelPassObservation.obs.
Local Abbreviation ren := ArithmeticParallelPassObservation.ren.

Section ProductCase.
Context (G:list formula) (v:term) (q:nat -> term) (i n d D A B k T u S M R P C a0:term) (js:list term).
Let X := pi A B.
Let Y := pi (U k) top.
Let r := SelectedGrade.key d D A B a0 k.
Let V := cap v i.
Let W := cap v (Succ i).
Context
 (site:PassCallee.site G v q i n d D X Y T u S M)
 (origin:PassNodes.origin G V R P d D X C T r js)
 (ih:forall J f depth E x y H m, ext G J f ->
    derives J (Le (Succ x) (rn f X)) ->
    derives J (obs (ren f (share v q)) m x y) ->
    derives J (mem (rn f P) (cap (rn f v) (rn f i)) (tj depth E x H)) ->
    derives J (PassSingle.result true (rn f M) (cap (rn f v) (Succ (rn f i))) depth E x y H)).

Theorem principal : derives G (PassSingle.result true M W d D X Y C).
Proof.
 pose (frame := ArithmeticTypedSourceParallelContractum.shared_model G v q
    (PassCallee.ready _ _ _ _ _ _ _ _ _ _ _ _ _ site)).
 assert (view:derives G (ArithmeticParallelPassViewSyntax.view (share v q)
    ArithmeticBinaryConstructors.PiNode n A B Y)).
 { eapply ArithmeticParallelPassNodeView.node; [exact frame|apply or_right;
     exact (PassCallee.physical _ _ _ _ _ _ _ _ _ _ _ _ _ site)]. }
 destruct origin as [sm sp arity rule_row source_children route genuine].
 pose (cl := PassClause.matching G V R d D X C r (codes js) ArithmeticBinaryConstructors.PiNode
    A B (eq_reflexivity G X) genuine).
 pose (pre := PassCallee.prepared _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site sm sp).
 destruct pre as [[[[[[[_ _]dm]pt]floor]pay]depth]scope].
 pose (observed := ObservedChildren.product _ _ _ _ _ _ _ view).
 eapply (SelectedGrade.open_rule G V R P d D A B C a0 k js _ cl source_children).
 intros J f l s a c av cv h hv mv src grade.
 destruct src as [dn sn an cn mx gn cx sa sb et ka kb].
 unfold V,W in *.
 rewrite PassCallee.time_ren in dn,sn,an,cn,mx,gn,cx,sa,sb,ka,kb.
 pose proof (mv _ sm) as source_model. pose proof (mv _ dm) as dest.
 rewrite model_rename in source_model,dest; cbn [rename_term] in source_model,dest;
 rewrite PassCallee.time_ren in source_model,dest.
 pose proof (mv _ pt) as projection; rewrite Complete.projected_ren,PassCallee.time_ren in projection.
 pose (fl := PublicWidth.clock_floor J (rn f v)).
 pose proof (mv _ pay) as paid; cbn [rename_formula] in paid; rewrite PassCallee.time_ren in paid.
 pose proof (mv _ depth) as dn1; pose proof (mv _ scope) as sc.
 rewrite fact_rename in dn1,sc; cbn [map rename_term] in dn1,sc; rewrite PassCallee.time_ren in dn1,sc.
 pose (lift := ArithmeticModelCarrier.original_fact J _ _ _ _ Natural _
    (PassOne.later J (PublicWidth.base (rn f v)) (rn f i)) source_model dest dn).
 pose (same_depth := ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ dest lift dn1).
 pose (out_scope := two_equal _ _ _ Scope _ _ _ _ (symmetry _ _ _ same_depth)
   (eq_reflexivity J (rn f Y)) sc).
 pose proof (mv _ observed) as branches; cbn [rename_formula] in branches;
 rewrite !ArithmeticParallelPassObservation.obs_rename in branches.
 assert (strict_A:derives J (Le (Succ (rn f A)) (rn f X))).
 { unfold X; rewrite ArithmeticBinaryConstructors.binary_rename; apply ArithmeticBinaryConstructors.first_bound. }
 assert (strict_B:derives J (Le (Succ (rn f B)) (rn f X))).
 { unfold X; rewrite ArithmeticBinaryConstructors.binary_rename; apply ArithmeticBinaryConstructors.second_bound. }
 pose (left := ih J f _ _ _ _ _ _ mv strict_A (and_left _ _ _ branches) ka).
 pose (right := ih J f _ _ _ _ _ _ mv strict_B (and_right _ _ _ branches) kb).
 pose (rank := two_equal _ _ _ Natural _ _ _ _ grade (eq_reflexivity J cv) cn).
 pose (fresh := TopFiber.repair J (PublicWidth.base (rn f v)) (rn f i) (rn f R) (rn f S) (rn f M)
   (rn f d) (rn f D) l s a av (rn f k) cv fl source_model dest projection dn sn cx an rank (and_left _ _ _ left)).
 assert (fiber:derives J (mem (rn f M) (cap (rn f v) (Succ (rn f i)))
   (tj s (ctx (rn f D) (U (rn f k))) top (U c)))).
 { eapply VarCut.transport; [|exact fresh]. apply ArithmeticTypedSourceApplicationRules.tj_equal;
   try apply eq_reflexivity.
   apply ArithmeticCallCongruence.pair_equal; [apply eq_reflexivity|apply symmetry;exact grade]. }
 assert (typing:derives J (mem (rn f M) (cap (rn f v) (Succ (rn f i)))
   (tj (rn f d) (rn f D) (pi (U (rn f k)) top) (U h)))).
 { eapply Rows.rebuilt with (b:=PublicWidth.base (rn f v)) (i:=rn f i) (R:=rn f R)
     (S:=rn f S) (n:=l) (s:=s) (a:=a) (c:=c) (av:=av) (cv:=cv) (gv:=hv);
   first [exact fl|exact source_model|exact dest|exact projection|exact dn|exact sn|
      exact an|exact cn|exact mx|exact gn|exact cx|exact sa|exact sb|exact paid|
      exact out_scope|exact (and_left _ _ _ left)|exact fiber]. }
 pose (signed := Rows.signed J (PublicWidth.base (rn f v)) (rn f i) (rn f R) (rn f S) (rn f M)
   (rn f d) (rn f D) l s (rn f A) (rn f B) (U (rn f k)) top a c av cv h hv
   fl source_model dest projection dn sn an cn mx gn cx sa sb paid out_scope
   (and_right _ _ _ left) (and_right _ _ _ right)).
 rewrite PassPrincipal.result_ren,PassCallee.time_ren; cbn [rename_term].
 apply and_intro.
 - eapply VarCut.transport; [|exact typing]. apply ArithmeticTypedSourceApplicationRules.tj_equal;
     first [apply eq_reflexivity|exact et].
 - eapply VarCut.transport; [|exact signed]. apply ArithmeticTypedSourceApplicationRules.ej_equal;
     first [apply eq_reflexivity|exact et].
Qed.

Theorem at_site : derives G (PassSingle.result true M W d D X Y T).
Proof.
 pose (pre := PassCallee.prepared _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site
    (PassNodes.earlier _ _ _ _ _ _ _ _ _ _ _ origin)
    (PassNodes.earlier_projection _ _ _ _ _ _ _ _ _ _ _ origin)).
 pose (trail := PassNodes.path _ _ _ _ _ _ _ _ _ _ _ origin).
 apply and_intro.
 - exact (Spine.walk false _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre trail (and_left _ _ _ principal)).
 - exact (Spine.walk true _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre trail (and_right _ _ _ principal)).
Qed.
End ProductCase.

Print Assumptions principal.
Print Assumptions at_site.
