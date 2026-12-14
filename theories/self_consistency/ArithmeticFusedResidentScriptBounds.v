(** Assemble an original ReadN or ReadA whose certificate is bounded by
    the physical certificate, component by component. A removed variable
    can become a closed sort, whose leaf certificate is smaller. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors ArithmeticWeakReadbackConstructors
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticStructuralCallBounds ArithmeticSourceModelWitnesses
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticWitnessAssignments
 ArithmeticSuccessorDeductions ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticDomainSyntax.
Module ArithmeticFusedResidentScriptBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op. Local Abbreviation query:=ArithmeticNormalizedProgram.query.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation mono:=ArithmeticStructuralCallBounds.pair_monotone.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Local Abbreviation ct:=ArithmeticReadbackNodeCases.certificate_tag. Local Abbreviation mode:=ArithmeticReadbackNodeCases.normal.
Local Abbreviation left_mode:=ArithmeticReadbackNodeCases.first_normal.
Definition read (b:bool) M n t h y:=ArithmeticNormalizedFacts.fact(normal_table M)(Succ(normal_bound M))(op b)[n;t;h;y].
Definition room b M n t h y:=Le(query(op b)[n;t;h;y])(normal_bound M).
Definition receipt b M n t d y:=ArithmeticBoundedQuantifierBlocks.exists_block 1 d
 (read b(up_parameters 1 M)(up 1 n)(up 1 t)(Var 0)(up 1 y)).
Lemma read_ren b M n t h y g:rename_formula g(read b M n t h y)=read b(rename_parameters g M)(rn g n)(rn g t)(rn g h)(rn g y).
Proof. unfold read;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma read_sub b M n t h y f:subst_formula f(read b M n t h y)=read b(subst_parameters f M)(subst_term f n)(subst_term f t)(subst_term f h)(subst_term f y).
Proof. unfold read,ArithmeticNormalizedFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma room_ren b M n t h y g:rename_formula g(room b M n t h y)=room b(rename_parameters g M)(rn g n)(rn g t)(rn g h)(rn g y).
Proof. unfold room,query;cbn[rename_formula];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma receipt_ren b M n t h y g:rename_formula g(receipt b M n t h y)=receipt b(rename_parameters g M)(rn g n)(rn g t)(rn g h)(rn g y).
Proof. unfold receipt;rewrite ArithmeticBoundedClauseSyntax.block_rename,read_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma receipt_bounded b M n t h y:bounded(receipt b M n t h y).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,fact_bounded. Qed.
Lemma give G b M n t h y e (bound:derives G(Le e h))(rd:derives G(read b M n t e y)):derives G(receipt b M n t h y).
Proof. unfold receipt;eapply(ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>e));[intros;exact bound|].
 rewrite read_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact rd. Qed.
Lemma use G b M n t h y Z (r:derives G(receipt b M n t h y))
 (go:forall J g e,mv G J g->derives J(Le e(rn g h))->derives J(read b(rename_parameters g M)(rn g n)(rn g t)e(rn g y))->derives J(rename_formula g Z)):derives G Z.
Proof. eapply ex_elim;[exact r|]. match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(v:=here C F)end.
 eapply(go _ Datatypes.S(Var 0)m);[exact(and_left _ _ _ v)|exact(and_right _ _ _ v)]. Qed.
Lemma cheaper G b M n t d y e (le0:derives G(Le e d))(cap:derives G(room b M n t d y)):derives G(room b M n t e y).
Proof. eapply transitive;[|exact cap];repeat first[apply reflexive|exact le0|apply mono]. Qed.

Lemma leaf G M n (variable:bool) a d (t:=unary (ArithmeticReadbackConstructors.leaf_tag variable)a)(e:=atom(ArithmeticReadbackConstructors.leaf_tag variable))
 (mm:derives G(conditions M))(sc:derives G(fact(syntax_table M)(Succ(syntax_bound M))Scope[n;t]))
 (bound:derives G(Le e d))(cap:derives G(room false M n t d t)):derives G(receipt false M n t d t).
Proof. apply(give _ _ _ _ _ _ _ e bound);exact(ArithmeticReadbackConstructors.leaf G variable _ _ _ _ n a(normal_model _ _ mm)sc(cheaper _ _ _ _ _ _ _ _ bound cap)). Qed.

Lemma changed_leaf G:derives G(Le(atom TSort)(atom TVar)).
Proof. do 4 apply ArithmeticSuccessorDeductions.successor_monotone;apply zero. Qed.

Lemma promoted G M n t d y (mm:derives G(conditions M))(r:derives G(receipt false M n t d y))
 (cap:derives G(room true M n t(unary CVar d)y)):derives G(receipt true M n t(unary CVar d)y).
Proof.
 eapply(use G false M n t d y _ r);intros J g e m ed rd;rewrite receipt_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ cap)as h;rewrite room_ren,ArithmeticArgumentPruning.unary_rename in h.
 pose(le0:=mono J(atom CVar)e(atom CVar)(rn g d)(reflexive _ _)ed).
 eapply(give _ _ _ _ _ _ _ (unary CVar e)le0).
 exact(ArithmeticReadbackConstructors.atomic J _ _ _ _ (rn g n)(rn g t)e(rn g y)(normal_model _ _ ltac:(lift m mm conditions_rename))rd(cheaper _ _ _ _ _ _ _ _ le0 h)).
Qed.

Lemma pair G q M n a b x y dl dr sl sr (mm:derives G(conditions M))(el:derives G(Le sl dl))(er:derives G(Le sr dr))
 (left:derives G(read(left_mode q)M n a sl x))(right:derives G(read true M(next q n)b sr y))
 (cap:derives G(room(mode q)M n(binary(tag q)a b)(binary(ct q)dl dr)(binary(tag q)x y))):
 derives G(receipt(mode q)M n(binary(tag q)a b)(binary(ct q)dl dr)(binary(tag q)x y)).
Proof.
 pose(le0:=mono G _ _ _ _ (reflexive G(atom(ct q)))(mono _ _ _ _ _ el er)).
 eapply(give _ _ _ _ _ _ _ (binary(ct q)sl sr)le0).
 exact(ArithmeticReadbackConstructors.node G q _ _ _ _ n a b sl sr x y(normal_model _ _ mm)left right(cheaper _ _ _ _ _ _ _ _ le0 cap)).
Qed.

Lemma node G q M n a b x y dl dr (mm:derives G(conditions M))(left:derives G(receipt(left_mode q)M n a dl x))(right:derives G(receipt true M(next q n)b dr y))
 (cap:derives G(room(mode q)M n(binary(tag q)a b)(binary(ct q)dl dr)(binary(tag q)x y))):
 derives G(receipt(mode q)M n(binary(tag q)a b)(binary(ct q)dl dr)(binary(tag q)x y)).
Proof.
 eapply(use _ _ _ _ _ _ _ _ left);intros J g l m bl rl.
 pose proof(m _ right)as r;rewrite receipt_ren,ArithmeticBinaryConstructors.next_rename in r.
 rewrite receipt_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ cap)as h;rewrite room_ren,!ArithmeticBinaryConstructors.binary_rename in h.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 eapply(use _ _ _ _ _ _ _ _ r);intros K f s more bs rs.
 rewrite receipt_ren,!ArithmeticBinaryConstructors.binary_rename.
 rewrite ArithmeticBinaryConstructors.next_rename in rs.
 eapply pair;[lift more cfg conditions_rename|exact(more _ bl)|exact bs|lift more rl read_ren|exact rs|].
 pose proof(more _ h)as cap0;rewrite room_ren,!ArithmeticBinaryConstructors.binary_rename in cap0;exact cap0.
Qed.

Lemma expand G M n t w v d y (mm:derives G(conditions M))(weak:derives G(ArithmeticNormalizedFacts.fact(normal_table M)(Succ(normal_bound M)) ArithmeticNormalizedProgram.WeakTarget[n;t;w;v]))
 (tail:derives G(receipt true M n v d y))(cap:derives G(room true M n t(binary CConversion w d)y)):derives G(receipt true M n t(binary CConversion w d)y).
Proof.
 eapply(use _ _ _ _ _ _ _ _ tail);intros J g e m bd rd;rewrite receipt_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ cap)as h;rewrite room_ren,ArithmeticBinaryConstructors.binary_rename in h.
 pose(le0:=mono J _ _ _ _ (reflexive J(atom CConversion))(mono _ _ _ _ _ (reflexive J(rn g w))bd)).
 eapply(give _ _ _ _ _ _ _ (binary CConversion(rn g w)e)le0).
 eapply ArithmeticWeakReadbackConstructors.expand;[apply normal_model;lift m mm conditions_rename|lift m weak ArithmeticNormalizedFacts.fact_rename|exact rd|exact(cheaper _ _ _ _ _ _ _ _ le0 h)].
Qed.
End ArithmeticFusedResidentScriptBounds.
Print Assumptions ArithmeticFusedResidentScriptBounds.node.
Print Assumptions ArithmeticFusedResidentScriptBounds.expand.
