(** Substituting a normal term into an application-free annotated term preserves normality at every cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticStrongInduction
 ArithmeticPrefixRules ArithmeticInductionSyntax ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseArguments
 ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases ArithmeticNormalConstructors
 ArithmeticFactTransport ArithmeticNormalViews ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticReadbackNodeCases
 ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion ArithmeticShiftScopeNodes
 ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicFields ArithmeticModelCarrier ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticNormalEnvironmentBounds ArithmeticAuxiliaryScope
 ArithmeticAdditionCancellation ArithmeticWorkerBodyAtomicSubstitution ArithmeticNormalShift ArithmeticBinderSkeletonGrammar ArithmeticBinderSkeletonSyntax ArithmeticBinderSkeletonCertified
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticNormalizedProgram.
Module ArithmeticFusedBinderSubstitutionNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseArguments.ArithmeticClauseArguments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
 ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicFields.ArithmeticWorkerBodyAtomicFields.


Local Abbreviation models:=ArithmeticWorkerBodyAtomicSyntax.models.
Local Abbreviation seen:=ArithmeticWorkerBodyAtomicSyntax.seen. Local Abbreviation scope:=ArithmeticWorkerBodyAtomicSyntax.scope.
Local Abbreviation sub:=ArithmeticWorkerBodyAtomicSyntax.sub. Local Abbreviation fuel:=ArithmeticWorkerBodyAtomicSyntax.fuel.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation grammar:=ArithmeticBinderSkeletonGrammar.model.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation prior:=ArithmeticInductionSyntax.before.
Local Abbreviation nf P n t:=(seen true P n t).

Definition point P W R L X t n k a y:=Imp(Le t L)(Imp(mem X t)(Imp(sub W R k a t y)(Imp(nf P n a)(Imp(scope P n y)(Imp(Le(Add n t)(fuel P))(nf P n y)))))).
Definition line P W R L X t:=ArithmeticBoundedQuantifierBlocks.alls 4(Add W(normal_bound P))
 (point(up_parameters 4 P)(up 4 W)(up 4 R)(up 4 L)(up 4 X)(up 4 t)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property P W R L X:=line(rename_parameters S P)(shift_term W)(shift_term R)(shift_term L)(shift_term X)(Var 0).
Lemma bounded_line P W R L X t:bounded(line P W R L X t).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;repeat first[apply bounded_imp|apply ArithmeticBoundedDigits.digit_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Lemma point_ren P W R L X t n k a y f:rename_formula f(point P W R L X t n k a y)=point(rename_parameters f P)(rn f W)(rn f R)(rn f L)(rn f X)(rn f t)(rn f n)(rn f k)(rn f a)(rn f y).
Proof. unfold point,sub,seen,scope;cbn[rename_formula];rewrite ArithmeticFiniteSetActions.member_rename,!fact_rename;reflexivity. Qed.
Lemma point_sub P W R L X t n k a y f:subst_formula f(point P W R L X t n k a y)=point(subst_parameters f P)(st f W)(st f R)(st f L)(st f X)(st f t)(st f n)(st f k)(st f a)(st f y).
Proof. unfold point,sub,seen,scope;cbn[subst_formula];rewrite ArithmeticFiniteSetActions.member_subst,!fact_subst;reflexivity. Qed.
Lemma line_ren P W R L X t f:rename_formula f(line P W R L X t)=line(rename_parameters f P)(rn f W)(rn f R)(rn f L)(rn f X)(rn f t).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma line_sub P W R L X t f:subst_formula f(line P W R L X t)=line(subst_parameters f P)(st f W)(st f R)(st f L)(st f X)(st f t).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma prop_inst P W R L X t:inst t(property P W R L X)=line P W R L X t.
Proof. unfold inst,property;rewrite line_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren P W R L X f:rename_formula(lift_rename f)(property P W R L X)=property(rename_parameters f P)(rn f W)(rn f R)(rn f L)(rn f X).
Proof. unfold property;rewrite line_ren,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past P W R L X:ArithmeticInductionSyntax.past(property P W R L X)=prior(property(rename_parameters S P)(shift_term W)(shift_term R)(shift_term L)(shift_term X))(Var 0).
Proof. unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. Qed.
Definition use G P W R L X t n k a y(all:derives G(line P W R L X t))
 (size:derives G(Le t L))(pure:derives G(mem X t))(raw:derives G(sub W R k a t y))(arg:derives G(nf P n a))
 (scoped:derives G(scope P n y))(room:derives G(Le(Add n t)(fuel P))):derives G(nf P n y).
Proof.
 pose(f:=fun i=>nth i[y;a;k;n]Zero).
 assert(lim:forall i,i<4->derives G(Le(f i)(Add W(normal_bound P)))).
 {intros [|[|[|[|i]]]] h;try lia;first[eapply transitive;[apply reflects;exact(field_bound G R(Succ W)Substitute[k;a;t;y]3 raw)|apply ArithmeticAdditionCancellation.extend_right]|
  eapply transitive;[apply reflects;exact(field_bound G R(Succ W)Substitute[k;a;t;y]1 raw)|apply ArithmeticAdditionCancellation.extend_right]|
  eapply transitive;[apply reflects;exact(field_bound G R(Succ W)Substitute[k;a;t;y]0 raw)|apply ArithmeticAdditionCancellation.extend_right]|
  eapply transitive;[apply reflects;exact(field_bound G(normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)[n;a]0 arg)|apply ArithmeticDigitBounds.extend_left]]. }
 pose proof(ArithmeticUniversalBlocks.assigned 4 G _ _ f lim all)as z;rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in z.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ z size)pure)raw)arg)scoped)room).
Qed.
Definition child G P W R L X t a (ih:derives G(prior(property P W R L X)t))(lt0:derives G(Le(Succ a)t)):derives G(line P W R L X a).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ ih lt0)as h;rewrite prop_inst in h;exact h. Qed.
Definition lifted_normal G P W R n x y (M:derives G (models P W R)) (N:derives G (Le n (fuel P)))
 (A:derives G (seen true P n x)) (F:derives G (fact R (Succ W) Shift [Zero;x;y])) : derives G (seen true P (Succ n) y).
Proof.
 pose proof (and_left _ _ _ M) as MP.
 pose proof (field G P W R 2 Shift [Zero;x;y] M F) as BY.
 pose proof (ArithmeticNormalEnvironmentBounds.lower _ _ _ _ _ _ n (capacities _ _ MP) N) as bounds.
 assert (WW:derives G (Le (worker_bound P) (syntax_bound P))).
 { eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [Succ n;worker_bound P] 1)|eapply and_left;exact bounds]. }
 eapply (ArithmeticNormalShift.normal_shift _ true);[exact (original_model _ _ MP)|exact (normal_model _ _ MP)|exact A| | |].
 - eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[do 2 eapply and_right;exact M|exact WW]|eapply and_left;eapply and_right;exact M|exact (original_model _ _ MP)|exact F].
 - eapply transitive;[apply ArithmeticNormalEnvironmentBounds.call_two_mono;[apply reflexive|exact BY]|eapply and_left;exact bounds].
 - eapply head;[exact MP|apply ArithmeticSuccessorDeductions.successor_monotone;exact N|exact BY].
Defined.

Local Ltac relax H:=first [exact H|apply under;relax H].
Lemma children G P W R L X n k a y left right u v (lambda:bool) (tag0:=if lambda then TLam else TPi)(kind:=if lambda then LamNode else PiNode)
 (ms:derives G(models P W R))(gr:derives G(grammar L X))(ih:derives G(prior(property P W R L X)(binary tag0 left right)))
 (size:derives G(Le(binary tag0 left right)L))(pure:derives G(mem X(binary tag0 left right)))(arg:derives G(nf P n a))
 (sc:derives G(scope P n(binary tag0 u v)))(cost:derives G(Le(Add n(binary tag0 left right))(fuel P)))(ub:derives G(Le(binary tag0 u v)(worker_bound P)))
 (shift:derives G(fact R(Succ W)Shift[Zero;a;y]))(sa:derives G(sub W R k a left u))(sb:derives G(sub W R(Succ k)y right v)):
 derives G(nf P n(binary tag0 u v)).
Proof.
 pose(mp:=and_left _ _ _ ms).
 assert(la:derives G(Le left L))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact size]).
 assert(lb:derives G(Le right L))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact size]).
 assert(kids:derives G(And(mem X left)(mem X right)))by(destruct lambda;exact(ArithmeticBinderSkeletonGrammar.classify G L X kind left right gr la lb pure)).
 pose(sh:=lifted_normal _ _ _ _ _ _ _ ms(base _ _ _ _ cost)arg shift).
 destruct lambda;unfold tag0 in *;unfold kind in *.
 all:match goal with |-derives _ (nf _ _ (binary ?tg _ _))=>
   let q:=lazymatch tg with TLam=>constr:(LamNode)|TPi=>constr:(PiNode) end in
   pose(cs:=ArithmeticScopeViews.node_children _ q _ _ _ _ _ (original_model _ _ mp)sc);
   lazymatch q with PiNode=>eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact(normal_model _ _ mp)|]|_=>idtac end;
   apply(ArithmeticNormalConstructors.node _ q _ _ _ _ n u v(normal_model _ _ mp));
   [eapply use;[exact(child _ _ _ _ _ _ _ left ih(first_bound _ _ _ _))|exact la|exact(and_left _ _ _ kids)|exact sa|exact arg|exact(and_left _ _ _ cs)|eapply first;[apply first_bound|exact cost]]|
    eapply use;[exact(child _ _ _ _ _ _ _ right ih(second_bound _ _ _ _))|exact lb|exact(and_right _ _ _ kids)|exact sb|exact sh|exact(and_right _ _ _ cs)|exact(second G q P n right _ (second_bound _ _ _ _)cost)]|
    eapply transitive;[apply ArithmeticNormalCallBounds.kind_bound|eapply head;[exact mp|apply successor_right;exact(base _ _ _ _ cost)|exact ub]]]
 end.
Qed.
Local Ltac enter G P W R n k x t u L X MS GR I SZ MEM A S K B len cl args lhs rhs :=
 let pm:=fresh "models" in pose proof (push len W G _ MS) as pm;unfold raise in pm;rewrite ArithmeticWorkerBodyAtomicSyntax.models_rename in pm;
 let pi:=fresh "source_prior" in pose proof (push len W G _ I) as pi;unfold raise in pi;rewrite ArithmeticInductionSyntax.before_rename,prop_ren in pi;
 let pg:=fresh in pose proof(push len W G _ GR)as pg;unfold raise in pg;rewrite ArithmeticBinderSkeletonGrammar.model_rename in pg;
 let pl:=fresh in pose proof(push len W G _ SZ)as pl;unfold raise in pl;cbn[rename_formula]in pl;
 let px:=fresh in pose proof(push len W G _ MEM)as px;unfold raise in px;rewrite ArithmeticFiniteSetActions.member_rename in px;
 let pa:=fresh "atomic_image" in pose proof (push len W G _ A) as pa;unfold raise,seen in pa;rewrite fact_rename in pa;cbn [map rename_term] in pa;
 let ps:=fresh "scope_result" in pose proof (push len W G _ S) as ps;unfold raise,scope in ps;rewrite fact_rename in ps;cbn [map rename_term] in ps;
 let pk:=fresh "source_size" in pose proof (push len W G _ K) as pk;unfold raise in pk;cbn [rename_formula rename_term] in pk;
 let pb:=fresh "result_size" in pose proof (push len W G _ B) as pb;unfold raise in pb;cbn [rename_formula rename_term] in pb;
 unfold branch,raise,seen,ArithmeticWorkerBodyAtomicSyntax.seen;rewrite fact_rename;cbn [map rename_term];
 match goal with |-derives (?C::?J) _=>
 pose proof (argument _ cl R (Succ W) Substitute args [k;x;t;u] 1 eq_refl (here J C)) as EX;
 pose proof (argument _ cl R (Succ W) Substitute args [k;x;t;u] 2 eq_refl (here J C)) as ET;
 pose proof (argument _ cl R (Succ W) Substitute args [k;x;t;u] 3 eq_refl (here J C)) as EU;
 cbn [nth] in EX,ET,EU;
 pose proof (under _ C _ pm) as M;pose proof (and_left _ _ _ M) as MP;
 assert (lim:derives (C::J) (Le (Add (up len n) lhs) (fuel (up_parameters len P)))) by
   (eapply left_equality;[apply addition_right,symmetry;exact ET|relax pk]);
 assert (size:derives (C::J) (Le rhs (worker_bound (up_parameters len P)))) by (eapply left_equality;[apply symmetry;exact EU|relax pb]);
 assert (scoped:derives (C::J) (scope (up_parameters len P) (up len n) rhs)) by
   (eapply ArithmeticFactTransport.transport;[|relax ps];split;[apply eq_reflexivity|split;[apply symmetry;exact EU|exact tt]]);
 pose proof(under _ C _ pg)as grammar0;
 assert(source_bound:derives(C::J)(Le lhs(up len L)))by(eapply left_equality;[apply symmetry;exact ET|relax pl]);
 assert(source_mem:derives(C::J)(mem(up len X)lhs))by(eapply ArithmeticBinderSkeletonSyntax.member_eq;[apply symmetry;exact ET|relax px]);
 assert (img:derives (C::J) (seen true (up_parameters len P) (up len n) (Var 1))) by
   (eapply ArithmeticFactTransport.transport;[|relax pa];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|exact tt]]);
 eapply (ArithmeticFactTransport.transport _ _ _ _ [up len n;rhs]);[split;[apply eq_reflexivity|split;[exact EU|exact tt]]|];
 pose proof (under _ C _ pi) as prior
 end.
Local Ltac leaf G P W R n k x t u L X M GR I SZ MEM A S K B len cl var a z :=
 let MP:=ident:(MP) in let scoped:=ident:(scoped) in let lim:=ident:(lim) in let size:=ident:(size) in
 let src:=constr:(unary (ArithmeticNormalConstructors.leaf_tag var) a) in let outp:=constr:(unary (ArithmeticNormalConstructors.leaf_tag var) z) in
 let args:=constr:([Var 0;Var 1;src;outp]) in
 enter G P W R n k x t u L X M GR I SZ MEM A S K B len cl args src outp;
 eapply (sort_or_variable _ true var (up_parameters len P));[exact MP|exact scoped|eapply head;[exact MP|apply successor_right;eapply base;exact lim|exact size]].
Local Ltac premise_at c j args name :=
 match goal with |-derives (?F::?C) _=>pose proof (premise _ c _ _ _ j _ args ltac:(cbn;lia) eq_refl (here C F)) as name end.
Lemma step G P W R L X t n k x u (MS:derives G(models P W R))(GR:derives G(grammar L X))
 (I:derives G(prior(property P W R L X)t))(SZ:derives G(Le t L))(MEM:derives G(mem X t))(F:derives G(sub W R k x t u))
 (A:derives G(nf P n x))(S:derives G(scope P n u))(K:derives G(Le(Add n t)(fuel P))):derives G(nf P n u).
Proof.
 pose proof (field G P W R 3 Substitute [k;x;t;u] MS F) as B;cbn [nth] in B.
 eapply checker;[|eapply and_left;eapply and_right;exact MS|eapply and_left;exact F|eapply and_right;exact F].
 change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
  G W R (Succ W) (invoke Substitute [k;x;t;u]) (nf P n u)).
 split;[leaf G P W R n k x t u L X MS GR I SZ MEM A S K B 4 subst_sort false (Var 2) (Var 2)|].
 split;[leaf G P W R n k x t u L X MS GR I SZ MEM A S K B 4 subst_below true (Var 2) (Var 2)|].
 split;[|].
 { enter G P W R n k x t u L X MS GR I SZ MEM A S K B 3 subst_selected [Var 0;Var 1;unary TVar (Var 2);Var 1] (unary TVar (Var 2)) (Var 1).
   exact img. }
 split;[leaf G P W R n k x t u L X MS GR I SZ MEM A S K B 5 subst_above true (Var 2) (Var 3)|].
 Local Ltac binder G P W R n k x t u L X MS GR I SZ MEM A S K B q tg :=
 let shrink:=ident:(shrink) in let left_sub:=ident:(left_sub) in let right_sub:=ident:(right_sub) in
 let lhs:=constr:(binary tg (Var 2) (Var 3)) in let rhs:=constr:(binary tg (Var 4) (Var 5)) in let clause:=constr:(subst_binder tg) in
 enter G P W R n k x t u L X MS GR I SZ MEM A S K B 7 clause [Var 0;Var 1;lhs;rhs] lhs rhs;
 premise_at clause 0 [Zero;Var 1;Var 6] shrink;
 premise_at clause 1 [Var 0;Var 1;Var 2;Var 4] left_sub;
 premise_at clause 2 [Succ (Var 0);Var 6;Var 3;Var 5] right_sub;
 eapply(children _ (up_parameters 7 P)(up 7 W)(up 7 R)(up 7 L)(up 7 X)(up 7 n)(Var 0)(Var 1)(Var 6)(Var 2)(Var 3)(Var 4)(Var 5)q);
 [eassumption|eassumption|eapply ArithmeticWorkerBodyAtomicSubstitution.align_before;[apply symmetry;eassumption|eassumption]|eassumption|eassumption|eassumption|eassumption|eassumption|eassumption|exact shrink|exact left_sub|exact right_sub].
 split;[binder G P W R n k x t u L X MS GR I SZ MEM A S K B false TPi|]. split;[binder G P W R n k x t u L X MS GR I SZ MEM A S K B true TLam|]. split;[|exact tt].
 enter G P W R n k x t u L X MS GR I SZ MEM A S K B 6 subst_application
   [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] (binary TApp (Var 2) (Var 3)) (binary TApp (Var 4) (Var 5)).
 apply false_elim;eapply(ArithmeticBinderSkeletonGrammar.classify _ (up 6 L)(up 6 X)AppNode(Var 2)(Var 3)grammar0);
 [eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact source_bound]|
  eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact source_bound]|exact source_mem].
Qed.

Lemma at_step G P W R L X t (ms:derives G(models P W R))(gr:derives G(grammar L X))(ih:derives G(prior(property P W R L X)t)):derives G(line P W R L X t).
Proof.
 pose proof(push 4(Add W(normal_bound P))G _ ms)as mm;unfold raise in mm;rewrite ArithmeticWorkerBodyAtomicSyntax.models_rename in mm.
 pose proof(push 4(Add W(normal_bound P))G _ gr)as gg;unfold raise in gg;rewrite ArithmeticBinderSkeletonGrammar.model_rename in gg.
 pose proof(push 4(Add W(normal_bound P))G _ ih)as ii;unfold raise in ii;rewrite ArithmeticInductionSyntax.before_rename,prop_ren in ii.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 6 apply imp_intro;eapply step;[relax mm|relax gg|relax ii|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Theorem preserved G P W R L X t n k x y (ms:derives G(models P W R))(gr:derives G(grammar L X))(lt0:derives G(Le t L))(pure:derives G(mem X t))
 (raw:derives G(sub W R k x t y))(norm:derives G(nf P n x))(sc:derives G(scope P n y))(budget:derives G(Le(Add n t)(fuel P))):derives G(nf P n y).
Proof.
 assert(ind:derives G(All(property P W R L X))).
 {apply ArithmeticStrongInduction.course_of_values;[apply bounded_line|].
  pose proof(renaming _ _ S ms)as mm;rewrite ArithmeticWorkerBodyAtomicSyntax.models_rename in mm.
  pose proof(renaming _ _ S gr)as gg;rewrite ArithmeticBinderSkeletonGrammar.model_rename in gg.
  apply all_intro,imp_intro,at_step;[apply under;exact mm|apply under;exact gg|rewrite <-past;apply here]. }
 pose proof(all_elim G _ t ind)as row0;rewrite prop_inst in row0;exact(use _ _ _ _ _ _ _ _ _ _ _ row0 lt0 pure raw norm sc budget).
Qed.

Definition original G P W R L X t n k x u (MS:derives G(models P W R))(gr:derives G(grammar L X))(size:derives G(Le t L))(pure:derives G(mem X t))
 (F:derives G(sub W R k x t u))(A:derives G(nf P n x))
 (S:derives G (fact R (Succ W) Scope [Succ n;t])) (K:derives G (Le k n)) : derives G (nf P n u).
Proof.
 pose proof (and_left _ _ _ MS) as MP.
 pose proof (field G P W R 0 Scope [Succ n;t] MS S) as BW.
 pose proof (field G P W R 2 Substitute [k;x;t;u] MS F) as TW.
 pose proof (field G P W R 1 Substitute [k;x;t;u] MS F) as XW.
 assert (nW:derives G (Le n (worker_bound P))) by (apply ArithmeticCallBounds.forget_successor;exact BW).
 assert (rawW:derives G (Le W (worker_bound P))) by (do 2 eapply and_right;exact MS).
 assert (unit:derives G (Le (worker_bound P) (fuel P))) by apply ArithmeticAdditionCancellation.extend_right.
 pose proof (ArithmeticNormalEnvironmentBounds.lower _ _ _ _ _ _ _ (capacities _ _ MP) unit) as bound.
 assert (rawroom:derives G (Le (ArithmeticScopeCarrier.scope_limit W) (syntax_bound P))).
 { eapply transitive;[apply ArithmeticNormalEnvironmentBounds.call_two_mono;[apply successor_right;exact rawW|exact rawW]|eapply and_left;exact bound]. }
 eapply preserved;[exact MS|exact gr|exact size|exact pure|exact F|exact A| |apply ArithmeticAdditionOrder.monotone;[exact nW|exact TW]].
 eapply ArithmeticSubstitutionScope.scope_substitute;[exact rawroom|eapply and_left;eapply and_right;exact MS|exact (original_model _ _ MP)|exact K|exact S| |exact F].
 eapply (ArithmeticAuxiliaryScope.normal_scope _ true (normal_bound P) (syntax_bound P) (syntax_bound P) (syntax_table P) (normal_table P) (syntax_table P));
 [apply reflexive|exact (original_model _ _ MP)|exact (original_model _ _ MP)|exact (normal_model _ _ MP)|exact A|].
 eapply transitive;[apply ArithmeticNormalEnvironmentBounds.call_two_mono;[apply successor_right;exact nW|exact XW]|eapply and_left;exact bound].
Defined.
End ArithmeticFusedBinderSubstitutionNormal.
Print Assumptions ArithmeticFusedBinderSubstitutionNormal.original.
