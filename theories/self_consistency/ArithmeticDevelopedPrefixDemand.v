(** Request a sweep of a signed application after its registered offsets.
    The initial and final depths are common to all its application children. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticUniformSweepActions
 ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticQuantifierBlocks ArithmeticRankedOccurrenceInduction
 ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticDevelopedSpineSweepDemand
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPrefixDemand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation line:=ArithmeticDevelopedSpineSweepDemand.line. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition observer(e:fs)k:=e(10+k).
Definition room e:=rank(observer e).
Definition inputs e u a:=And(Le(e 31)(room e))(And(Le u(room e))(And(Le a(room e))(Le(e 30)(room e)))).
Definition path e u a F L:=prefix(observer e)(key(e 31)u a)(key(e 30)F L).
Lemma room_ext e z(E:forall i,e i=z i):room e=room z.
Proof. unfold room,rank,observer;repeat rewrite E;reflexivity. Qed.
Definition point_at R e t T l u a F L:=Imp(And(inputs e u a)(path e u a F L))(line R e t T l F L).
Definition demand_at R e t T l u a:=ArithmeticBoundedQuantifierBlocks.alls 2(room e)(point_at R(ren(fun i=>2+i)e)(up 2 t)(up 2 T)(up 2 l)(up 2 u)(up 2 a)(Var 1)(Var 0)).
Lemma point_ext_at R e z t T l u a F L(E:forall i,e i=z i):point_at R e t T l u a F L=point_at R z t T l u a F L.
Proof. unfold point_at,inputs,path;rewrite(room_ext e z E),(E 30),(E 31),(ArithmeticDevelopedOffsetPrefix.path_ext(observer e)(observer z)_ _ (fun i=>E(10+i))),(ArithmeticDevelopedSpineSweepDemand.line_ext R e z _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren_at R e t T l u a F L f:rename_formula f(point_at R e t T l u a F L)=point_at R(ren f e)(rn f t)(rn f T)(rn f l)(rn f u)(rn f a)(rn f F)(rn f L).
Proof. unfold point_at,inputs,path,room;cbn[rename_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticUniformStampObservers.rank_ren,ArithmeticDevelopedSpineSweepDemand.line_ren;reflexivity. Qed.
Lemma point_sub_at R e t T l u a F L f:subst_formula f(point_at R e t T l u a F L)=point_at R(sub f e)(st f t)(st f T)(st f l)(st f u)(st f a)(st f F)(st f L).
Proof. unfold point_at,inputs,path,room;cbn[subst_formula];rewrite ArithmeticDevelopedOffsetPrefix.path_sub,!ArithmeticFusedOccurrenceCopyTree.key_sub,ArithmeticUniformSweepActions.rank_sub,ArithmeticDevelopedSpineSweepDemand.line_sub;reflexivity. Qed.
Lemma demand_ext_at R e z t T l u a(E:forall i,e i=z i):demand_at R e t T l u a=demand_at R z t T l u a.
Proof. unfold demand_at;rewrite(room_ext e z E);f_equal;apply point_ext_at;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma demand_ren_at R e t T l u a f:rename_formula f(demand_at R e t T l u a)=demand_at R(ren f e)(rn f t)(rn f T)(rn f l)(rn f u)(rn f a).
Proof. unfold demand_at,room;rewrite all_block_rename,point_ren_at,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply point_ext_at;intro i;apply up_rename. Qed.
Lemma demand_sub_at R e t T l u a f:subst_formula f(demand_at R e t T l u a)=demand_at R(sub f e)(st f t)(st f T)(st f l)(st f u)(st f a).
Proof. unfold demand_at,room;rewrite block_subst,point_sub_at,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply point_ext_at;intro i;apply lifted_up. Qed.
Definition motive_at R:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ t T l u a=>demand_at R e t T l u a)
 (fun e d t T l u a=>ltac:(apply alls_bounded;unfold point_at;apply bounded_imp;[unfold inputs;repeat first[apply ArithmeticDevelopedOffsetPrefix.path_bounded|apply bounded_le|apply bounded_and]|exact(ArithmeticRankedOccurrenceInduction.test_bounded (ArithmeticDevelopedSpineSweepDemand.motive R) _ Zero _ _ _ _ _)]))
 (fun e z d t T l u a E=>demand_ext_at R e z t T l u a E)(fun e d t T l u a f=>demand_ren_at R e t T l u a f)(fun e d t T l u a f=>demand_sub_at R e t T l u a f).
Lemma use_at G R e t T l u a F L (rows:derives G(demand_at R e t T l u a))(src:bounds G(observer e)(e 31)u a)(dst:bounds G(observer e)(e 30)F L)(route:derives G(path e u a F L)):
 derives G(line R e t T l F L).
Proof.
 destruct src as [[bn bt] bl];destruct dst as [[bm bF] bL].
 pose(w:=fun i=>nth i[L;F]Zero).
 assert(fit:forall i,i<2->derives G(Le(w i)(room e)))by(intros [|[|i]] h;first[exact bL|exact bF|lia]).
 pose proof(assigned 2 G(room e)_ w fit rows)as f.
 rewrite point_sub_at,!assign_up,(point_ext_at R _ e _ _ _ _ _ _ _ (fun i=>assign_up 2 w(e i)))in f.
 eapply imp_elim;[exact f|repeat first[assumption|apply and_intro]].
Qed.
Lemma introduce_at G R e t T l u a (go:forall J z F L,mv G J z->bounds J(observer(ren z e))((ren z e)31)(rn z u)(rn z a)->
 bounds J(observer(ren z e))((ren z e)30)F L->derives J(path(ren z e)(rn z u)(rn z a)F L)->
 derives J(line R(ren z e)(rn z t)(rn z T)(rn z l) F L)):derives G(demand_at R e t T l u a).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose(z:=fun i=>2+i).
 match goal with |-derives (?H::?K) _=>pose(ext:=ArithmeticSourceModelWitnesses.under_block 2 G(room e)H);pose(h:=here K H)end.
 pose(b:=and_left _ _ _ h). eapply(go _ z(Var 1)(Var 0)ext).
 - repeat split;first[exact(and_left _ _ _ b)|exact(and_left _ _ _ (and_right _ _ _ b))|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ b)))].
 - repeat split;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ b)))| |];change(rank(observer(ren z e)))with(rank(ren z(observer e)));rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - exact(and_right _ _ _ h).
Qed.

Definition point R e u a F L:=point_at R e u Zero Zero u a F L.
Definition demand R e u a:=demand_at R e u Zero Zero u a.
Lemma point_ext R e z u a F L(E:forall i,e i=z i):point R e u a F L=point R z u a F L.
Proof. exact(point_ext_at R e z u Zero Zero u a F L E). Qed.
Lemma point_ren R e u a F L f:rename_formula f(point R e u a F L)=point R(ren f e)(rn f u)(rn f a)(rn f F)(rn f L).
Proof. exact(point_ren_at R e u Zero Zero u a F L f). Qed.
Lemma point_sub R e u a F L f:subst_formula f(point R e u a F L)=point R(sub f e)(st f u)(st f a)(st f F)(st f L).
Proof. exact(point_sub_at R e u Zero Zero u a F L f). Qed.
Lemma demand_ext R e z u a(E:forall i,e i=z i):demand R e u a=demand R z u a.
Proof. exact(demand_ext_at R e z u Zero Zero u a E). Qed.
Lemma demand_ren R e u a f:rename_formula f(demand R e u a)=demand R(ren f e)(rn f u)(rn f a).
Proof. exact(demand_ren_at R e u Zero Zero u a f). Qed.
Lemma demand_sub R e u a f:subst_formula f(demand R e u a)=demand R(sub f e)(st f u)(st f a).
Proof. exact(demand_sub_at R e u Zero Zero u a f). Qed.
Definition motive R:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ _ _ _ u a=>demand R e u a)
 (fun e d n t j u a=>ltac:(apply alls_bounded;unfold point;apply bounded_imp;[unfold inputs;repeat first[apply ArithmeticDevelopedOffsetPrefix.path_bounded|apply bounded_le|apply bounded_and]|exact(ArithmeticRankedOccurrenceInduction.test_bounded (ArithmeticDevelopedSpineSweepDemand.motive R) _ Zero _ _ _ _ _)]))
 (fun e z d n t j u a E=>demand_ext R e z u a E)(fun e d n t j u a f=>demand_ren R e u a f)(fun e d n t j u a f=>demand_sub R e u a f).
Lemma use G R e u a F L (rows:derives G(demand R e u a))(src:bounds G(observer e)(e 31)u a)(dst:bounds G(observer e)(e 30)F L)(route:derives G(path e u a F L)):
 derives G(line R e u Zero Zero F L).
Proof. exact(use_at G R e u Zero Zero u a F L rows src dst route). Qed.
Lemma introduce G R e u a (go:forall J z F L,mv G J z->bounds J(observer(ren z e))((ren z e)31)(rn z u)(rn z a)->
 bounds J(observer(ren z e))((ren z e)30)F L->derives J(path(ren z e)(rn z u)(rn z a)F L)->
 derives J(line R(ren z e)(rn z u)Zero Zero F L)):derives G(demand R e u a).
Proof. exact(introduce_at G R e u Zero Zero u a go). Qed.
End ArithmeticDevelopedPrefixDemand.
Print Assumptions ArithmeticDevelopedPrefixDemand.use.
Print Assumptions ArithmeticDevelopedPrefixDemand.introduce.
