(** Inverting a compact application read after any number of left weak steps.
    The neutral endpoint is literal. A firing retains the actual raw body,
    its read to the normalized operator body, and the read of its contractum. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourcePackets ArithmeticReadbackFunctionality ArithmeticReadbackHeadForward ArithmeticCapturedBinderRead ArithmeticCapturedInnerReadCases
 ArithmeticFusedResidentDirectBeta ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticCallBounds ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockSubstitution
 ArithmeticFormulaActions ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticUniversalBlocks ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticSourceModelWitnesses ArithmeticPrefixRules ArithmeticDomainSyntax ArithmeticParallelPassObservation ArithmeticClauseRenaming ArithmeticSingleModelSelection.
Module ArithmeticFusedApplicationFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ss:=ArithmeticParallelPassObservation.sub. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sub K a b x:=(ArithmeticCheckerFacts.fact(syntax_table K)(Succ(syntax_bound K))Substitute[Zero;a;b;x]).
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation exs:=ArithmeticBoundedQuantifierBlocks.exists_block. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation before:=ArithmeticInductionSyntax.before. Local Abbreviation past:=ArithmeticInductionSyntax.past.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Definition firing K n a fn y (s:nat->term):=And(Eq fn(lam(s 0)(s 1)))
 (And(read K(Succ n)(s 2)(s 3)(s 1))(And(sub K a(s 2)(s 4))(read K n(s 4)(s 5)y))).
Definition fired K n a fn y:=exs 6(normal_bound K)(firing(up_parameters 6 K)(up 6 n)(up 6 a)(up 6 fn)(up 6 y)Var).
Definition result K n a fn an y:=Or(Eq y(app fn an))(fired K n a fn y).
Lemma firing_ren K n a fn y s g:rename_formula g(firing K n a fn y s)=firing(rename_parameters g K)(rn g n)(rn g a)(rn g fn)(rn g y)(rr g s).
Proof. unfold firing;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticTypedSourcePackets.read_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma firing_sub K n a fn y s g:subst_formula g(firing K n a fn y s)=firing(subst_parameters g K)(st g n)(st g a)(st g fn)(st g y)(ss g s).
Proof. unfold firing;cbn[subst_formula];rewrite !ArithmeticTypedSourcePackets.read_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma firing_ext K n a fn y s v (e:forall j,j<6->s j=v j):firing K n a fn y s=firing K n a fn y v.
Proof. unfold firing;repeat rewrite e by lia;reflexivity. Qed.
Lemma fired_ren K n a fn y g:rename_formula g(fired K n a fn y)=fired(rename_parameters g K)(rn g n)(rn g a)(rn g fn)(rn g y).
Proof. unfold fired;rewrite ArithmeticBoundedClauseSyntax.block_rename,firing_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;apply firing_ext;intros j hj;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact hj. Qed.
Lemma result_ren K n a fn an y g:rename_formula g(result K n a fn an y)=result(rename_parameters g K)(rn g n)(rn g a)(rn g fn)(rn g an)(rn g y).
Proof. unfold result;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,fired_ren;reflexivity. Qed.
Lemma result_sub K n a fn an y g:subst_formula g(result K n a fn an y)=result(subst_parameters g K)(st g n)(st g a)(st g fn)(st g an)(st g y).
Proof. unfold result,fired;cbn[subst_formula];rewrite ArithmeticGroundHornSyntax.block_subst,firing_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;f_equal;apply firing_ext;intros j hj;apply ArithmeticGroundHornSyntax.lifts_before;exact hj. Qed.
Lemma result_bounded K n a fn an y:bounded(result K n a fn an y).
Proof. apply bounded_or;[constructor|apply ArithmeticBoundedQuantifierBlocks.exists_bounded];unfold firing;repeat first[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_eq|apply bounded_and]. Qed.

Lemma pack G K n a fn y s (ff:derives G(firing K n a fn y s))(bb:derives G(Le fn(normal_bound K))):derives G(fired K n a fn y).
Proof.
 pose(rb:=and_left _ _ _ (and_right _ _ _ ff)). pose(rt:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ff))).
 pose(cb:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i rb).
 pose(ct:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i rt).
 eapply(ArithmeticWitnessAssignments.witnesses G 6 _ _ s).
 - intros j hj;destruct j as [|[|[|[|[|[|j]]]]]];try lia;[|exact(cb 3)|exact(cb 1)|exact(cb 2)|exact(ct 1)|exact(ct 2)].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|eapply left_equality;[field ff|exact bb]].
 - rewrite firing_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up.
   rewrite(firing_ext _ _ _ _ _ _ s ltac:(intros j hj;apply ArithmeticLocalAssignments.assign_before;exact hj));exact ff.
Qed.
Lemma beta G K n F a df fn h y w (model0:derives G(conditions K))(op:derives G(read K n F df fn))
 (edge:derives G(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta K n F a h y w)):derives G(fired K n a fn y).
Proof.
 assert(shape:derives G(Eq F(lam(w 2)(w 3))))by field edge.
 assert(rd:derives G(read K n(lam(w 2)(w 3))df fn))by(eapply ArithmeticFactTransport.transport;[|exact op];eqs).
 eapply(ArithmeticCapturedBinderRead.observe G K true n(w 2)(w 3)df fn _ model0 rd).
 intros J g da dt ann t m eq0 script ra rb.
 pose(K1:=rename_parameters g K).
 pose proof(m _ edge)as e;rewrite ArithmeticFusedResidentDirectBeta.beta_ren in e.
 rewrite fired_ren.
 eapply(pack J K1(rn g n)(rn g a)(rn g fn)(rn g y)(fun j=>nth j[ann;t;rn g(w 3);dt;rn g(w 4);rn g(w 1)]Zero)).
 - unfold firing;cbn[nth];repeat first[exact eq0|exact rb|field e|apply and_intro].
 - exact(m _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 op)).
Qed.

Definition point K n a fn an y h F df:=Imp(read K n F df fn)(Imp(read K n(app F a)h y)(result K n a fn an y)).
Definition line K n a fn an y h:=alls 2(normal_bound K)(point(up_parameters 2 K)(up 2 n)(up 2 a)(up 2 fn)(up 2 an)(up 2 y)(up 2 h)(Var 0)(Var 1)).
Definition property K n a fn an y:=line(rename_parameters S K)(rn S n)(rn S a)(rn S fn)(rn S an)(rn S y)(Var 0).
Lemma point_ren K n a fn an y h F df g:rename_formula g(point K n a fn an y h F df)=point(rename_parameters g K)(rn g n)(rn g a)(rn g fn)(rn g an)(rn g y)(rn g h)(rn g F)(rn g df).
Proof. unfold point;cbn[rename_formula];rewrite !ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename,result_ren;reflexivity. Qed.
Lemma point_sub K n a fn an y h F df g:subst_formula g(point K n a fn an y h F df)=point(subst_parameters g K)(st g n)(st g a)(st g fn)(st g an)(st g y)(st g h)(st g F)(st g df).
Proof. unfold point;cbn[subst_formula];rewrite !ArithmeticTypedSourcePackets.read_subst,result_sub;reflexivity. Qed.
Lemma line_ren K n a fn an y h g:rename_formula g(line K n a fn an y h)=line(rename_parameters g K)(rn g n)(rn g a)(rn g fn)(rn g an)(rn g y)(rn g h).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma line_sub K n a fn an y h g:subst_formula g(line K n a fn an y h)=line(subst_parameters g K)(st g n)(st g a)(st g fn)(st g an)(st g y)(st g h).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma prop_inst K n a fn an y h:inst h(property K n a fn an y)=line K n a fn an y h.
Proof. unfold inst,property;rewrite line_sub,parameters_inst,!ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren K n a fn an y g:rename_formula(lift_rename g)(property K n a fn an y)=property(rename_parameters g K)(rn g n)(rn g a)(rn g fn)(rn g an)(rn g y).
Proof. unfold property;rewrite line_ren,parameters_shift,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren K n a fn an y h g:rename_formula g(before(property K n a fn an y)h)=before(property(rename_parameters g K)(rn g n)(rn g a)(rn g fn)(rn g an)(rn g y))(rn g h).
Proof. rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma past_eq K n a fn an y:past(property K n a fn an y)=before(property(rename_parameters S K)(rn S n)(rn S a)(rn S fn)(rn S an)(rn S y))(Var 0).
Proof. unfold past,ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. Qed.
Lemma use G K n F df a fn an y h (all:derives G(line K n a fn an y h))(op:derives G(read K n F df fn))(whole:derives G(read K n(app F a)h y)):derives G(result K n a fn an y).
Proof.
 pose(z:=fun i=>match i with 0=>F|_=>df end).
 assert(fit:forall j,j<2->derives G(Le(z j)(normal_bound K)))by(intros [|[|j]] hj;try lia;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 op)|exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 op)]).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G(normal_bound K)_ z fit all)as p.
 rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in p.
 exact(imp_elim _ _ _ (imp_elim _ _ _ p op)whole).
Qed.
Lemma next G K n F df a da fn an y h (mq:derives G(conditions K))(arg:derives G(read K n a da an))(ih:derives G(before(property K n a fn an y)h))
 (op:derives G(read K n F df fn))(whole:derives G(read K n(app F a)h y)):derives G(result K n a fn an y).
Proof.
 eapply(ArithmeticCapturedInnerReadCases.trace G K n F a h y _ mq whole).
 intros J g kind w m edge;rewrite result_ren.
 pose(K1:=rename_parameters g K). pose(m1:=ltac:(lift m mq conditions_rename):derives J(conditions K1)).
 pose proof(m _ op)as ro;rewrite ArithmeticTypedSourcePackets.read_rename in ro.
 destruct kind.
 - apply or_left. eapply transitivity;[exact(and_left _ _ _ edge)|apply ArithmeticBinaryConstructors.binary_equal].
   + eapply(ArithmeticReadbackFunctionality.readback_unique _ true);[exact(original_model _ _ m1)|exact(normal_model _ _ m1)|field edge|exact ro].
   + eapply(ArithmeticReadbackFunctionality.readback_unique _ true);[exact(original_model _ _ m1)|exact(normal_model _ _ m1)|field edge|lift m arg ArithmeticTypedSourcePackets.read_rename].
 - apply or_right;eapply beta;[exact m1|exact ro|exact edge].
 - pose(wk:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))).
   pose(step:=ArithmeticReadbackHeadForward.forward J(normal_bound K1)(syntax_bound K1)(syntax_table K1)(normal_table K1)(rn g n)(rn g F)(w 2)(w 3)(rn g df)(rn g fn)(original_model _ _ m1)(normal_model _ _ m1)wk ro).
   pose proof(m _ ih)as smaller;rewrite prior_ren in smaller.
   pose proof(ArithmeticPrefixRules.use_row J _ (rn g h)(w 1)smaller(and_left _ _ _ (and_right _ _ _ edge)))as prev;rewrite prop_inst in prev.
   pose(tail0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))).
   eapply ex_elim;[exact step|]. unfold shift_formula;rewrite result_ren.
   match goal with |-derives (?A::?C) _=>pose(m1':=ArithmeticSourceModelWitnesses.under_binder J A);pose(rd:=and_right _ _ _ (and_right _ _ _ (here C A)))end.
   eapply use;[lift m1' prev line_ren|exact rd|pose proof(m1' _ tail0)as t;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in t;exact t].
Qed.
Lemma at_step G K n a da fn an y h (mq:derives G(conditions K))(arg:derives G(read K n a da an))(ih:derives G(before(property K n a fn an y)h)):derives G(line K n a fn an y h).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose(f:=fun i=>2+i).
 match goal with |-derives (?A::?B::?C) _=>pose(m:=fun X (p:derives G X)=>under _ A _ (under _ B _ (ArithmeticBoundedQuantifierBlocks.push 2(normal_bound K) G X p)))end.
 eapply(next _ (up_parameters 2 K)(up 2 n)(Var 0)(Var 1)(up 2 a)(up 2 da)(up 2 fn)(up 2 an)(up 2 y)(up 2 h)).
 - pose proof(m _ mq)as p;unfold ArithmeticQuantifierBlocks.raise in p;rewrite conditions_rename in p;exact p.
 - pose proof(m _ arg)as p;unfold ArithmeticQuantifierBlocks.raise in p;rewrite ArithmeticTypedSourcePackets.read_rename in p;exact p.
 - pose proof(m _ ih)as p;unfold ArithmeticQuantifierBlocks.raise in p;rewrite prior_ren in p;exact p.
 - apply under,here.
 - apply here.
Qed.
Theorem follow G K n F df a da fn an y h (mq:derives G(conditions K))(op:derives G(read K n F df fn))(arg:derives G(read K n a da an))
 (whole:derives G(read K n(app F a)h y)):derives G(result K n a fn an y).
Proof.
 assert(all:derives G(All(property K n a fn an y))).
 {apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply result_bounded]]|].
  apply all_intro,imp_intro.
  match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A)end.
  eapply(at_step _ (rename_parameters S K)(rn S n)(rn S a)(rn S da)(rn S fn)(rn S an)(rn S y)(Var 0));
  [lift m mq conditions_rename|lift m arg ArithmeticTypedSourcePackets.read_rename|rewrite <-past_eq;apply here]. }
 pose proof(all_elim _ _ h all)as p;rewrite prop_inst in p;exact(use G K n F df a fn an y h p op whole).
Qed.
End ArithmeticFusedApplicationFiring.
Print Assumptions ArithmeticFusedApplicationFiring.follow.
