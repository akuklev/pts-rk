(** Complete the destination lookup in EA and construct both endpoint scopes.
    The observed old lookup fixes its literal classifier by functionality. *)
From SubstitutionBinders Require Import Ops.
From LocalLookup Require PairedEdge LogWidth PublicWidth.
From PTSrk.SelfConsistency Require Import ArithmeticContextLookupComplete ArithmeticContextLookupRecovery
 ArithmeticLookupScope ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticContextLookupModelSyntax ArithmeticModelCarrier
 ArithmeticDomainSyntax ArithmeticDiscreteOrder ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr B R op xs:=(fact R(Succ B)op xs).
Local Abbreviation sc:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition work Q:=iterate 76 Q.

Lemma work_price G v Q (small:derives G(Le Q(iterate 281 v))):
 derives G(Le(sc(work Q))(PublicWidth.base v)).
Proof.
 pose proof(expression_bound (sc(Var 0)) G (fun _=>work Q) (iterate (76+281) v)
   (fun _=>ltac:(rewrite iterate_add;apply monotone,small)))as paid.
 rewrite ArithmeticScopeCarrier.scope_limit_subst in paid.
 eapply transitive;[exact paid|]. rewrite <-iterate_add. apply height_monotone;vm_compute;lia.
Qed.

Lemma both G Q P V W R m h L E X Z
 (sm:derives G(model Q P(Succ Q)))(dm:derives G(model W R(Succ W)))
 (money:derives G(Le(sc(work Q))W))(pay:derives G(Le(work Q)V))(within:derives G(Le V W))
 (lc:derives G(rr Q P Context[m;L]))(ec:derives G(rr Q P Context[m;E]))(index:derives G(Le(Succ h)m))
 (oldrow:derives G(rr W R Lookup[L;h;X]))
 (use:forall J f Y, ext G J f ->
   derives J(Le(rn f X)(rn f V))->derives J(Le Y(rn f V))->
   derives J(rr(rn f W)(rn f R)Scope[rn f m;rn f X])->derives J(rr(rn f W)(rn f R)Scope[rn f m;Y])->
   derives J(rr(rn f W)(rn f R)Lookup[rn f E;rn f h;Y])->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(PairedEdge.tables G(work Q)). intros J f S0 T mv mm _.
 pose(K:=rn f(work Q)).
 pose proof(mv _ sm)as sm1. rewrite model_rename in sm1.
 pose proof(mv _ dm)as dm1. rewrite model_rename in dm1.
 pose proof(mv _ lc)as l1. pose proof(mv _ ec)as e1. pose proof(mv _ oldrow)as x1. rewrite fact_rename in l1,e1,x1.
 pose proof(mv _ money)as funds. cbn [rename_formula] in funds. rewrite ArithmeticScopeCarrier.scope_limit_rename in funds.
 pose(kw:=mv _ (transitive _ _ _ _ pay within)).
 pose proof(expression_bound (ArithmeticContextLookupModelSyntax.completion_limit(Var 0)) J (fun _=>rn f Q) (rn f Q)
   (fun _=>reflexive J (rn f Q))) as cover. rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst in cover.
 assert(cap:derives J(Le(ArithmeticContextLookupModelSyntax.completion_limit(rn f Q))K)).
 { unfold K,work. rewrite iterate_rename. exact cover. }
 assert (qk:derives J(Le(rn f Q)K)) by (unfold K,work;rewrite iterate_rename;apply increasing).
 pose (left:=ArithmeticContextLookupRecovery.recover J (rn f Q)(rn f P) K S0 (rn f W)(rn f R)(rn f m)(rn f L)(rn f h)(rn f X)
  sm1 mm dm1 cap kw l1 (mv _ index) x1).
 pose(lift:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs qk sm1 mm).
 pose(scopeX:=ArithmeticLookupScope.scope_lookup J K (rn f W) S0 (rn f R)(rn f m)(rn f L)(rn f h)(rn f X)
  funds mm dm1 (lift _ _ l1)left).
 pose(priceX:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 left))(mv _ pay)).
 eapply ex_elim;[exact(ArithmeticContextLookupComplete.complete J (rn f Q)(rn f P) K S0 (rn f m)(rn f E)(rn f h)
  sm1 mm cap e1 (mv _ index))|].
 unfold shift_formula. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 match goal with |- derives (?H::?J0) _ =>
   pose (mk:=ArithmeticSourceModelWitnesses.under_binder J H);
   pose proof (and_right _ _ _ (here J0 H)) as right
 end.
 eapply(use _ (fun i=>S(f i))(Var 0)).
 - intros F pf. pose proof(mk _ (mv _ pf))as z. now rewrite ArithmeticDomainSyntax.rename_formula_comp in z.
 - pose proof(mk _ priceX)as z. match type of z with derives ?H _=>change(derives H (Le(rn S(rn f X))(rn S(rn f V))))in z end. rewrite !ArithmeticEquality.rename_term_comp in z. exact z.
 - eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 right))|].
   pose proof(mk _ (mv _ pay))as z. match type of z with derives ?H _=>change(derives H (Le(rn S K)(rn S(rn f V))))in z end. rewrite (ArithmeticEquality.rename_term_comp V S f) in z.
   exact z.
 - pose proof(mk _ scopeX)as z. rewrite fact_rename in z. cbn [rename_term map] in z. now rewrite !ArithmeticEquality.rename_term_comp in z.
 - pose(ecK:=lift _ _ e1). pose proof(mk _ ecK)as cc. rewrite fact_rename in cc.
   pose proof(mk _ funds)as z. cbn [rename_formula] in z. rewrite ArithmeticScopeCarrier.scope_limit_rename in z.
   pose proof(mk _ mm)as mm2. pose proof(mk _ dm1)as dm2. rewrite model_rename in mm2,dm2.
   pose(s:=ArithmeticLookupScope.scope_lookup _ (rn S K)(rn S(rn f W))(rn S S0)(rn S(rn f R))
     (rn S(rn f m))(rn S(rn f E))(rn S(rn f h))(Var 0) z mm2 dm2 cc right).
   now rewrite !ArithmeticEquality.rename_term_comp in s.
 - pose proof(mk _ kw)as grow. pose proof(mk _ mm)as mm2. pose proof(mk _ dm1)as dm2. rewrite model_rename in mm2,dm2.
   pose(r:=ArithmeticModelCarrier.original_fact _ (rn S K)(rn S(rn f W))(rn S S0)(rn S(rn f R))
    Lookup[rn S(rn f E);rn S(rn f h);Var 0] grow mm2 dm2 right).
   now rewrite !ArithmeticEquality.rename_term_comp in r.
Qed.
Print Assumptions work_price.
Print Assumptions both.
