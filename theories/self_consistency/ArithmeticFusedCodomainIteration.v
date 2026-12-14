(** Simultaneous bounded witnesses for the two formations and the actual
    lifted substitution/read after iterating the same product constructor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticNormalizedProgram ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows ArithmeticFusedCompactVariableOrigin ArithmeticFusedSortGradeInduction
 ArithmeticFusedCodomainProbe ArithmeticGreedyWalkBudget ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticVariableEndpointTyping ArithmeticFusedZeroBinderPrice ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticRankStampNodes ArithmeticBinaryConstructors ArithmeticSourceStageSelection.
Module ArithmeticFusedCodomainIteration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation srt:=(unary TSort).
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation region:=ArithmeticGreedyWalkBudget.region. Local Abbreviation wrap:=ArithmeticFusedCodomainProbe.wrap.
Local Abbreviation script:=ArithmeticFusedCodomainProbe.script. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs).
Local Abbreviation lit:=(srt(nc 0)). Local Abbreviation quote0:=(unary CVar(atom TSort)).
Local Abbreviation exs:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation width M:=(Add(syntax_bound M)(normal_bound M)).
Local Opaque iterate.

Definition state M v n C m D k y a b i t x h z c d:=
 And(typed M n C t(srt c))(And(num M c a)(And(typed M m D z(srt d))(And(num M d b)
 (And(row M m k y t x h z)(And(Le t(region v i))(And(Le x(region v i))(And(Le h(region v i))(Le z(region v i))))))))).
Definition result M v n C m D k y a b i:=exs 6(width M)
 (state(up_parameters 6 M)(up 6 v)(up 6 n)(up 6 C)(up 6 m)(up 6 D)(up 6 k)(up 6 y)(up 6 a)(up 6 b)(up 6 i)
 (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)).
Lemma state_ren M v n C m D k y a b i t x h z c d f:rename_formula f(state M v n C m D k y a b i t x h z c d)=
 state(rename_parameters f M)(rn f v)(rn f n)(rn f C)(rn f m)(rn f D)(rn f k)(rn f y)(rn f a)(rn f b)(rn f i)
 (rn f t)(rn f x)(rn f h)(rn f z)(rn f c)(rn f d).
Proof. unfold state,num,ArithmeticTypedSourcePackets.nat_value;cbn[rename_formula];
 rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticArgumentPruning.unary_rename,!fact_rename,ArithmeticCapturedBinderRows.row_ren;reflexivity. Qed.
Lemma state_sub M v n C m D k y a b i t x h z c d f:subst_formula f(state M v n C m D k y a b i t x h z c d)=
 state(subst_parameters f M)(st f v)(st f n)(st f C)(st f m)(st f D)(st f k)(st f y)(st f a)(st f b)(st f i)
 (st f t)(st f x)(st f h)(st f z)(st f c)(st f d).
Proof. unfold state,num,ArithmeticTypedSourcePackets.nat_value,row,ArithmeticCapturedBinderRows.row;cbn[subst_formula];
 rewrite !ArithmeticFusedSortGradeInduction.typed_sub,!ArithmeticTypedVariable.unary_subst,!fact_subst,ArithmeticTypedSourcePackets.read_subst;reflexivity. Qed.
Lemma result_ren M v n C m D k y a b i f:rename_formula f(result M v n C m D k y a b i)=
 result(rename_parameters f M)(rn f v)(rn f n)(rn f C)(rn f m)(rn f D)(rn f k)(rn f y)(rn f a)(rn f b)(rn f i).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,state_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub M v n C m D k y a b i f:subst_formula f(result M v n C m D k y a b i)=
 result(subst_parameters f M)(st f v)(st f n)(st f C)(st f m)(st f D)(st f k)(st f y)(st f a)(st f b)(st f i).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,state_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma result_bounded M v n C m D k y a b i:bounded(result M v n C m D k y a b i).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold state,typed,ArithmeticFusedCompactVariableOrigin.typed,row,ArithmeticCapturedBinderRows.row;
 repeat first[apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply fact_bounded|apply bounded_and|constructor]. Qed.

Lemma pack G M v n C m D k y a b i t x h z c d (data:derives G(state M v n C m D k y a b i t x h z c d)):
 derives G(result M v n C m D k y a b i).
Proof.
 assert(rr:derives G(row M m k y t x h z))by field data.
 assert(na:derives G(num M c a))by field data. assert(nb:derives G(num M d b))by field data.
 pose(r:=fun j=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G M m x h z j(and_right _ _ _ rr))
 (ArithmeticDigitBounds.extend_left G(syntax_bound M)(normal_bound M))).
 pose(s:=fun op xs j (H:derives G(raw M op xs))=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G _ _ op xs j H))
 (ArithmeticAdditionCancellation.extend_right G(syntax_bound M)(normal_bound M))).
 pose(w:=fun j=>nth j[t;x;h;z;c;d]Zero).
 eapply(ArithmeticWitnessAssignments.witnesses G 6(width M)_ w).
 - intros [|[|[|[|[|[|j]]]]]] bj;try lia;[exact(s _ _ 2(and_left _ _ _ rr))|exact(r 1)|exact(r 2)|exact(r 3)|exact(s _ _ 0 na)|exact(s _ _ 0 nb)].
 - rewrite state_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact data.
Qed.

Lemma unpack G M v n C m D k y a b i P (data:derives G(result M v n C m D k y a b i))
 (use:forall J f t x h z c d,mv G J f->derives J(state(rename_parameters f M)(rn f v)(rn f n)(rn f C)(rn f m)(rn f D)
 (rn f k)(rn f y)(rn f a)(rn f b)(rn f i)t x h z c d)->derives J(rename_formula f P)):derives G P.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact data];unfold ArithmeticQuantifierBlocks.raise;
 eapply(use _ _ (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.

Record basis G M v n C m D k y raised := Basis {
 cfg:derives G(conditions M);
 syntax_room:derives G(Le(iterate 1024 v)(syntax_bound M));
 normal_room:derives G(Le(iterate 1024 v)(normal_bound M));
 fixed:forall j,derives G(Le(nth j[n;C;m;D;k;y;lit;quote0;atom CVar]Zero)v);
 shift_row:derives G(raw M Shift[Zero;y;raised]);
 sort_row:derives G(raw M Substitute[Succ k;raised;lit;lit]) }.
Arguments cfg {G M v n C m D k y raised}. Arguments syntax_room {G M v n C m D k y raised}.
Arguments normal_room {G M v n C m D k y raised}. Arguments fixed {G M v n C m D k y raised}.
Arguments shift_row {G M v n C m D k y raised}. Arguments sort_row {G M v n C m D k y raised}.
Lemma later G M v n C m D k y raised J f (move:mv G J f)(B:basis G M v n C m D k y raised):
 basis J(rename_parameters f M)(rn f v)(rn f n)(rn f C)(rn f m)(rn f D)(rn f k)(rn f y)(rn f raised).
Proof.
 constructor;[lift move (cfg B) conditions_rename| | | |lift move (shift_row B) fact_rename|lift move (sort_row B) fact_rename].
 - pose proof(move _ (syntax_room B))as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
 - pose proof(move _ (normal_room B))as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
 - intro l;pose proof(move _ (fixed B l))as h;destruct l as [|[|[|[|[|[|[|[|[|l]]]]]]]]];try exact h;destruct l;apply zero.
Qed.
Local Abbreviation window v:=(iterate 128 v).
Lemma advance G M v n C m D k y raised a b i t x h z c d ca cb
 (B:basis G M v n C m D k y raised)(iv:derives G(Le i v))
 (ga:derives G(Le(Succ a)(window v)))(gb:derives G(Le(Succ b)(window v)))
 (old:derives G(state M v n C m D k y a b i t x h z c d))
 (na:derives G(num M ca(Succ a)))(nb:derives G(num M cb(Succ b)))
 (aa:derives G(Le ca(window(window v))))(bb:derives G(Le cb(window(window v)))):
 derives G(result M v n C m D k y(Succ a)(Succ b)(Succ i)).
Proof.
 pose(cap:=ArithmeticFusedCodomainProbe.region_bound G v i iv). pose(w:=window v).
 pose(base:=fun j=>transitive _ _ _ _ (fixed B j)(increasing 128 G v)).
 assert(bs:derives G(Le(iterate 384 w)(syntax_bound M)))by(unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 1024);lia|exact(syntax_room B)]).
 assert(bn:derives G(Le(iterate 384 w)(normal_bound M)))by(unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 1024);lia|exact(normal_room B)]).
 pose(edge:=fun X flag (size:derives G(Le X(region v i)))=>ArithmeticFusedCodomainProbe.next_code G v i X flag size(fixed B 6)(fixed B 7)(fixed B 8)).
 eapply(pack G M v n C m D k y(Succ a)(Succ b)(Succ i)(wrap t)(wrap x)(script h)(wrap z)ca cb).
 apply and_intro;[|apply and_intro;[exact na|apply and_intro;[|apply and_intro;[exact nb|apply and_intro]]]].
 - eapply(ArithmeticFusedCodomainProbe.formation G M w n C t c a ca(cfg B)bs bn(base 0)(base 1));
   [eapply transitive;[field old|exact cap]|apply ArithmeticCallBounds.forget_successor;exact ga|exact aa|field old|field old|exact na].
 - eapply(ArithmeticFusedCodomainProbe.formation G M w m D z d b cb(cfg B)bs bn(base 2)(base 3));
   [eapply transitive;[field old|exact cap]|apply ArithmeticCallBounds.forget_successor;exact gb|exact bb|field old|field old|exact nb].
 - eapply(ArithmeticFusedCodomainProbe.reading G M w m k y raised t x h z(cfg B));
   [eapply transitive;[apply(height_monotone 192 384);lia|exact bs]|eapply transitive;[apply(height_monotone 192 384);lia|exact bn]| |exact(shift_row B)|exact(sort_row B)|field old].
   intros [|[|[|[|[|[|[|p]]]]]]];[exact(base 2)|exact(base 4)|exact(base 5)| | | | |destruct p;apply zero].
   all:eapply transitive;[field old|exact cap].
 - apply and_intro;[exact(edge t false ltac:(field old))|apply and_intro;[exact(edge x false ltac:(field old))|apply and_intro;[exact(edge h true ltac:(field old))|exact(edge z false ltac:(field old))]]].
Qed.

Lemma num_ren M a i f:rename_formula f(num M a i)=num(rename_parameters f M)(rn f a)(rn f i).
Proof. unfold num,ArithmeticTypedSourcePackets.nat_value;rewrite fact_rename;reflexivity. Qed.
Local Ltac raised_bound move bh:=
 let r:=fresh in pose proof(move _ bh)as r;cbn[rename_formula]in r;repeat rewrite iterate_rename in r;exact r.
Lemma selected G M v n C m D k y raised a b i ca cb
 (B:basis G M v n C m D k y raised)(iv:derives G(Le i v))
 (ga:derives G(Le(Succ a)(window v)))(gb:derives G(Le(Succ b)(window v)))
 (old:derives G(result M v n C m D k y a b i))
 (na:derives G(num M ca(Succ a)))(nb:derives G(num M cb(Succ b)))
 (aa:derives G(Le ca(window(window v))))(bb:derives G(Le cb(window(window v)))):
 derives G(result M v n C m D k y(Succ a)(Succ b)(Succ i)).
Proof.
 eapply(unpack _ _ _ _ _ _ _ _ _ _ _ _ _ old);intros J f t x h z c d move data;rewrite result_ren;cbn[rename_term].
 eapply(advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f ca)(rn f cb)(later _ _ _ _ _ _ _ _ _ _ _ _ move B)(move _ iv));
 [raised_bound move ga|raised_bound move gb|exact data|lift move na num_ren|lift move nb num_ren|raised_bound move aa|raised_bound move bb].
Qed.
Lemma choose G M v i P (mm:derives G(conditions M))(bs:derives G(Le(iterate 1024 v)(syntax_bound M)))(iv:derives G(Le i(window v)))
 (use:forall J f c,mv G J f->derives J(num(rename_parameters f M)c(rn f i))->derives J(Le c(window(window(rn f v))))->derives J(rename_formula f P)):
 derives G P.
Proof.
 eapply(ArithmeticVariableEndpointTyping.select G M i(window v)_ mm iv).
 - rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 1024);lia|exact bs].
 - intros J f c move num0 cb;eapply(use J f c move num0);rewrite iterate_rename in cb;exact cb.
Qed.
Lemma right_number G M v n C m D k y raised a b i ca
 (B:basis G M v n C m D k y raised)(iv:derives G(Le i v))
 (ga:derives G(Le(Succ a)(window v)))(gb:derives G(Le(Succ b)(window v)))
 (old:derives G(result M v n C m D k y a b i))
 (na:derives G(num M ca(Succ a)))(aa:derives G(Le ca(window(window v)))):
 derives G(result M v n C m D k y(Succ a)(Succ b)(Succ i)).
Proof.
 eapply(choose G M v(Succ b)_ (cfg B)(syntax_room B)gb);intros J f cb move nb bb;rewrite result_ren;cbn[rename_term].
 eapply(selected _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f ca)cb(later _ _ _ _ _ _ _ _ _ _ _ _ move B)(move _ iv)).
 all:first[raised_bound move ga|raised_bound move gb|lift move old result_ren|lift move na num_ren|exact nb|raised_bound move aa|exact bb].
Qed.
Lemma step G M v n C m D k y raised a b i
 (B:basis G M v n C m D k y raised)(iv:derives G(Le i v))
 (ga:derives G(Le(Succ a)(window v)))(gb:derives G(Le(Succ b)(window v)))
 (old:derives G(result M v n C m D k y a b i)):derives G(result M v n C m D k y(Succ a)(Succ b)(Succ i)).
Proof.
 eapply(choose G M v(Succ a)_ (cfg B)(syntax_room B)ga);intros J f ca move na aa;rewrite result_ren;cbn[rename_term].
 eapply(right_number _ _ _ _ _ _ _ _ _ _ _ _ _ ca(later _ _ _ _ _ _ _ _ _ _ _ _ move B)(move _ iv)).
 all:first[raised_bound move ga|raised_bound move gb|lift move old result_ren|exact na|exact aa].
Qed.

Lemma regrade G M v n C m D k y a b A B i (ea:derives G(Eq a A))(eb:derives G(Eq b B))
 (old:derives G(result M v n C m D k y a b i)):derives G(result M v n C m D k y A B i).
Proof.
 eapply(unpack _ _ _ _ _ _ _ _ _ _ _ _ _ old);intros J f t x h z c d move data;rewrite result_ren.
 eapply(pack _ _ _ _ _ _ _ _ _ _ _ _ t x h z c d).
 apply and_intro;[field data|apply and_intro;[|apply and_intro;[field data|apply and_intro;[|field data]]]].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ data))];repeat first[split|exact tt|apply eq_reflexivity|exact(move _ ea)].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))];
   repeat first[split|exact tt|apply eq_reflexivity|exact(move _ eb)].
Qed.
Lemma grade_room G v a i (av:derives G(Le a v))(iv:derives G(Le i v)):derives G(Le(Succ(Add a i))(window v)).
Proof.
 pose(f:=fun (a b:term)=>Succ(Add a b)).
 eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two f _ ltac:(reflexivity) eq_refl G a i v av iv)|].
 apply height_monotone;vm_compute;lia.
Qed.
Definition line M v n C m D k y a b i:=Imp(Le i v)(result M v n C m D k y(Add a i)(Add b i)i).
Definition prop M v n C m D k y a b:=line(rename_parameters S M)(shift_term v)(shift_term n)(shift_term C)(shift_term m)
 (shift_term D)(shift_term k)(shift_term y)(shift_term a)(shift_term b)(Var 0).
Lemma line_sub M v n C m D k y a b i f:subst_formula f(line M v n C m D k y a b i)=
 line(subst_parameters f M)(st f v)(st f n)(st f C)(st f m)(st f D)(st f k)(st f y)(st f a)(st f b)(st f i).
Proof. unfold line;cbn[subst_formula];rewrite result_sub;reflexivity. Qed.
Lemma inst_line M v n C m D k y a b i:inst i(prop M v n C m D k y a b)=line M v n C m D k y a b i.
Proof. unfold inst,prop;rewrite line_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma parameters_next M:subst_parameters next_subst(rename_parameters S M)=rename_parameters S M.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift. Qed.
Lemma next_line M v n C m D k y a b:subst_formula next_subst(prop M v n C m D k y a b)=
 line(rename_parameters S M)(shift_term v)(shift_term n)(shift_term C)(shift_term m)(shift_term D)(shift_term k)(shift_term y)(shift_term a)(shift_term b)(Succ(Var 0)).
Proof. unfold prop;rewrite line_sub,parameters_next,!next_shift;reflexivity. Qed.
Theorem run G M v n C m D k y raised a b j (B:basis G M v n C m D k y raised)
 (av:derives G(Le a v))(bv:derives G(Le b v))(jv:derives G(Le j v))(start:derives G(result M v n C m D k y a b Zero)):
 derives G(result M v n C m D k y(Add a j)(Add b j)j).
Proof.
 assert(rows:derives G(All(prop M v n C m D k y a b))).
 { apply induct;[apply bounded_imp;[constructor|apply result_bounded]|rewrite inst_line;apply imp_intro|rewrite next_line;apply all_intro,imp_intro,imp_intro].
   - eapply regrade;[apply symmetry,arithmetic,addition_zero|apply symmetry,arithmetic,addition_zero|apply under;exact start].
   - match goal with |-derives ?J _=>assert(move:mv G J S)by(intros X d;apply under,under;exact(renaming _ _ S d))end.
     pose(base:=later _ _ _ _ _ _ _ _ _ _ _ _ move B).
     match goal with |-derives ?J _=>pose(cut:=ltac:(apply here):derives J(Le(Succ(Var 0))(shift_term v)))end.
     pose(pr:=ArithmeticCallBounds.forget_successor _ _ _ cut).
     eapply regrade;[apply symmetry,arithmetic,addition_successor|apply symmetry,arithmetic,addition_successor|].
     eapply(step _ _ _ _ _ _ _ _ _ _ _ _ _ base pr).
     + apply grade_room;[exact(move _ av)|exact pr].
     + apply grade_room;[exact(move _ bv)|exact pr].
     + eapply imp_elim;[apply under,here|exact pr]. }
 pose(h:=all_elim G _ j rows);rewrite inst_line in h;exact(imp_elim _ _ _ h jv).
Qed.

End ArithmeticFusedCodomainIteration.
Print Assumptions ArithmeticFusedCodomainIteration.run.
