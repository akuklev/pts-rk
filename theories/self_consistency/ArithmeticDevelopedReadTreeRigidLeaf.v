(** A substitution that leaves a sort or variable at the head supplies
    an atomic read at the original cutoff. Its script is the original tag. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFactTransport ArithmeticReadbackConstructors ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeWitness
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedReadTreeNodes ArithmeticRankedSubstitutionVariable ArithmeticProjectedRawInput ArithmeticModelCarrier ArithmeticSourceModelWitnesses
 ArithmeticFusedResidentScriptBounds ArithmeticArgumentPruning ArithmeticTypedSourcePackets.
Module ArithmeticDevelopedReadTreeRigidLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation it:=iterate. Local Opaque iterate.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation tag:=ArithmeticReadbackConstructors.leaf_tag. Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base.
Local Abbreviation raw K k u t y:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;y]).
Local Abbreviation scope K n t:=(fact(syntax_table K)(Succ(syntax_bound K))Scope[n;t]).
Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Lemma at_shape G K v n k u t y leaf name (mk:derives G(conditions K))(cash:derives G(paid v K))
 (nn:derives G(Le n(base v)))(input:derives G(Le t(base v)))(small:derives G(Le y(base v)))
 (sub:derives G(raw K k u t y))(sc:derives G(scope K n y))(shape:derives G(Eq y(unary(tag leaf)name))):
 derives G(result false K v n k u t).
Proof.
 pose(T:=unary(tag leaf)name);pose(code:=atom(tag leaf)).
 pose(lit:=left_equality _ _ _ _ shape small).
 pose(cs:=transitive G code T _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.left_bound G code name))lit).
 pose(scoped:=(ArithmeticFactTransport.transport G(syntax_table K)(Succ(syntax_bound K))Scope[n;y][n;T]ltac:(eqs)sc)).
 assert(read:derives G(ArithmeticFusedResidentScriptBounds.read false K n T code T)).
 { eapply(ArithmeticReadbackConstructors.leaf G leaf _ _ _ _ n name(normal_model _ _ mk)scoped).
   eapply transitive;[|exact(and_right _ _ _ cash)];eapply ArithmeticDevelopedReadTreeBudget.query;[exact input| | | |].
   all:apply ArithmeticDevelopedReadTreeBudget.leaf;first[exact nn|exact lit|exact cs]. }
 eapply ArithmeticDevelopedReadTreeWitness.pack with(x:=y)(d:=code)(y:=y).
 apply and_intro;[exact sub|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact read];pose(eq0:=symmetry _ _ _ shape);eqs.
 - apply and_intro;[|apply and_intro];apply ArithmeticDevelopedReadTreeBudget.leaf;assumption.
Qed.
Theorem variable G K v n k u c y (mk:derives G(conditions K))(cash:derives G(paid v K))(nn:derives G(Le n v))(small:derives G(Le(unary TVar c)v))
 (data:val G(it 21 v)n k u(unary TVar c)y)(miss:derives G(Not(ArithmeticTypedSourcePackets.nat_value K c k))):
 derives G(result false K v n k u(unary TVar c)).
Proof.
 pose(W:=it 153(it 21 v)). pose(yy:=ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ data).
 assert(wc:derives G(Le W(syntax_bound K)))by(unfold W;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 850);lia|exact(and_left _ _ _ cash)]).
 pose(sub:=ArithmeticModelCarrier.original_fact G W(syntax_bound K)(ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ data)(syntax_table K)Substitute _
 wc(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ data)(original_model _ _ mk)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ data)).
 assert(wb:derives G(Le W(base v)))by(unfold W,base;rewrite <-iterate_add;apply height_monotone;lia).
 assert(depth:derives G(Le n W))by(unfold W;eapply transitive;[exact nn|rewrite <-iterate_add;apply increasing]).
 assert(sc:derives G(scope K n y)).
 { eapply(ArithmeticProjectedRawInput.small G _ _ n y W(original_model _ _ mk)(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ data)
 (successor_right _ _ _ depth)(successor_right _ _ _ yy)).
   eapply transitive;[apply ArithmeticProjectedRawInput.low_cost|].
   unfold W;rewrite <-!iterate_add;eapply transitive;[apply(height_monotone _ 850);lia|exact(and_left _ _ _ cash)]. }
 eapply(ArithmeticRankedSubstitutionVariable.view G(syntax_bound K)(syntax_table K)k u c y _ (original_model _ _ mk)sub).
 - intros J f name more shape;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
   eapply(at_shape J(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f(unary TVar c))(rn f y)true name).
   + pose proof(more _ mk)as m;rewrite conditions_rename in m;exact m.
   + pose proof(more _ cash)as m;rewrite ArithmeticDevelopedCompactPackage.funded_ren in m;exact m.
   + eapply transitive;[exact(more _ nn)|apply increasing].
   + eapply transitive;[exact(more _ small)|apply increasing].
   + pose proof(more _ (transitive _ _ _ _ yy wb))as h;cbn[rename_formula]in h;unfold base in h;rewrite iterate_rename in h;exact h.
   + pose proof(more _ sub)as h;rewrite fact_rename in h;exact h.
   + pose proof(more _ sc)as h;rewrite fact_rename in h;exact h.
   + exact shape.
 - intros J f more index eq0;apply false_elim;eapply imp_elim;[|exact index].
   pose proof(more _ miss)as no;unfold Not,ArithmeticTypedSourcePackets.nat_value in no;cbn[rename_formula]in no;rewrite fact_rename in no;exact no.
Qed.
End ArithmeticDevelopedReadTreeRigidLeaf.
Print Assumptions ArithmeticDevelopedReadTreeRigidLeaf.variable.
