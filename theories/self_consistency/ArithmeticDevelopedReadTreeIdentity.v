(** Rebuild a selected identity application in the fixed destination.  The
    argument keeps its actual readback script, including all its reductions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticCallEnvelope ArithmeticHeadReadbackEnvelope ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticBetaPrefix
 ArithmeticScopeViews ArithmeticSubstitutionConstructors ArithmeticWeakReadbackConstructors ArithmeticTypedSourcePackets
 ArithmeticDevelopedReadTreeHeadBeta ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeWitness
 ArithmeticDevelopedReadTreeNeutralApplication ArithmeticDevelopedCompactPackage.
Module ArithmeticDevelopedReadTreeIdentity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation vt:=(unary TVar).
Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base. Local Abbreviation fits:=ArithmeticDevelopedReadTreeBudget.fits.
Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room. Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record.
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation mark:=ArithmeticBetaPrefix.marker.
Local Abbreviation sub K k u t y:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;y]).
Local Abbreviation sc K n t:=(fact(syntax_table K)(Succ(syntax_bound K))Scope[n;t]).
Local Abbreviation code K t:=(fact(syntax_table K)(Succ(syntax_bound K))Code[t]).
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation nq:=ArithmeticNormalizedProgram.query.
Local Opaque iterate.
Local Ltac child h:=first[exact(and_left _ _ _ h)|exact h|let r:=constr:(and_right _ _ _ h)in child r].
Theorem at_children G K v n k u fn a A b br d y (id0:=lam A(vt b))(source:=app fn a)(raw:=app id0 br)
 (s:room G K v n k u fn a)(operator:derives G(sub K k u fn id0))(right:derives G(rec true K v n k u a br d y))
 (identity:derives G(num K b Zero))(scoped:derives G(sc K n id0))(arg:derives G(And(sc K n br)(code K br)))
 (small:derives G(Le id0(base v)))(bs:derives G(Le br(base v))):
 derives G(result true K v n k u source).
Proof.
 pose(space:=s);destruct s as [mk money size nn kk uu];pose(syn:=original_model _ _ mk).
 pose(syntax_paid:=and_left _ _ _ money).
 assert(body:derives G(Le(vt b)(base v)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact small]).
 assert(contract:derives G(sub K Zero br(vt b)br)).
 { eapply(ArithmeticSubstitutionConstructors.selected G _ _ Zero br b syn(and_right _ _ _ arg)identity).
   eapply transitive;[|exact syntax_paid];eapply ArithmeticDevelopedReadTreeBudget.query;[exact size| | | |].
   all:apply ArithmeticDevelopedReadTreeBudget.leaf;first[apply zero|exact bs|exact body]. }
 eapply(ArithmeticDevelopedReadTreeHeadBeta.at_children G K v n k u fn a A(vt b)br br d y space operator(and_left _ _ _ right)
   scoped(and_left _ _ _ arg)(and_left _ _ _ arg)(and_intro _ _ _ contract(and_left _ _ _ (and_right _ _ _ right)))small bs bs);child right.
Qed.
End ArithmeticDevelopedReadTreeIdentity.
Print Assumptions ArithmeticDevelopedReadTreeIdentity.at_children.
