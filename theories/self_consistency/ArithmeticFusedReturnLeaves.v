(** Type either leaf of any captured callee in the original destination.
    The classifier read of an older variable recovers the parent lookup
    in the same table, at its actual normal result. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticCapturedLowerEntry ArithmeticCapturedDependentApplication ArithmeticCapturedVariableTyping ArithmeticCapturedSortTyping ArithmeticCapturedSourceVariables
 ArithmeticFusedSymbolicDeclarationRead ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticSelectedVariableClassifier ArithmeticVariableIndexObservation ArithmeticTypingContext ArithmeticRankStampNodes ArithmeticFusedHigherReturnCost
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticNeutralClassifierReadback ArithmeticFusedPathDeclarationSquarePrice ArithmeticTermTowerBounds
 ArithmeticParallelPassObservation ArithmeticArgumentPruning ArithmeticScopeConstructors ArithmeticTypedHeadCases ArithmeticTypedSourceLeafPackets ArithmeticFusedCompactVariableOrigin.
Module ArithmeticFusedReturnLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typ:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation raw P op xs:=(fact(syntax_table P)(Succ(syntax_bound P))op xs).
Local Abbreviation pair P:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation cap:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation facts:=ArithmeticCapturedSourceVariables.facts. Local Abbreviation var:=(unary TVar). Local Abbreviation xt:=(binary GExtend).
Local Opaque iterate.
Lemma promote_pair G M N n a t z x h (incl:derives G(inc M N))(p:derives G(pair M n a t z x h)):derives G(pair N n a t z x h).
Proof. apply and_intro;[exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ incl(and_left _ _ _ p))|
 exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ incl(and_right _ _ _ p))]. Qed.
Lemma promote G M N s b x h y j (incl:derives G(inc M N))(p:derives G(row M s b x h y j)):derives G(row N s b x h y j).
Proof.
 unfold row.
 repeat first[solve[eapply ArithmeticCapturedDependentApplication.typed_up;[exact incl|field p]]|
 solve[eapply promote_pair;[exact incl|field p]]|solve[eapply (ArithmeticTypedSourceTransfer.numeric G M N Natural);[exact incl|field p]]|
 solve[eapply (ArithmeticTypedSourceTransfer.auxiliary G M N ArithmeticNormalizedProgram.Normal);[exact incl|field p]]|apply and_intro].
Qed.

Lemma older G Q v s b x h y j a i (f:derives G(facts Q v s b x h y j a))(code:derives G(raw Q Natural[a;Succ i])):
 derives G(ty Q(s 0)(s 1)(s 5)(s 6)).
Proof.
 assert(mq:derives G(conditions Q))by field f. assert(p:derives G(row Q s b x h y j))by field f.
 pose(t:=ArithmeticCapturedVariableTyping.variable G Q s b x h y j a p ltac:(field f)).
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index G Q(Succ(s 0))(xt(s 1)(s 3))a(Succ i)(s 4) mq code t)).
 pose(wf:=ArithmeticTypingContext.typing_context G _ _ _ _ (s 0)(s 1)(s 2)(s 3)(normal_model _ _ mq)(and_left _ _ _ (and_left _ _ _ p))).
 pose(parent:=ArithmeticFusedSymbolicDeclarationRead.older G Q(s 0)(s 1)(s 3)(s 2)i(s 4)y j(s 6)mq wf lk ltac:(field p)).
 pose(cls:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p))))).
 eapply(ArithmeticCapturedVariableTyping.older G Q v s b x h y j a i(s 6));first[field f|exact code|exact parent|exact(and_right _ _ _ cls)].
Qed.
Lemma by_index G Q v s b x h y j a i (f:derives G(facts Q v s b x h y j a))(code:derives G(raw Q Natural[a;i])):
 derives G(ty Q(s 0)(s 1)(s 5)(s 6)).
Proof.
 eapply ArithmeticVariableIndexObservation.split;[exact code| |].
 - intros J g m zero;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
   pose proof(m _ f)as data0;rewrite ArithmeticCapturedSourceVariables.facts_ren in data0.
   eapply(ArithmeticCapturedVariableTyping.zero J(rename_parameters g Q)(rr g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j)(rn g a));
   first[field data0|exact zero].
 - intros J g k m succ;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
   exact(older J(rename_parameters g Q)(rn g v)(rr g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j)(rn g a)k
    ltac:(lift m f ArithmeticCapturedSourceVariables.facts_ren)succ).
Qed.
Lemma variable G Q v s b x h y j a (f:derives G(facts Q v s b x h y j a)):derives G(ty Q(s 0)(s 1)(s 5)(s 6)).
Proof.
 pose(t:=ArithmeticCapturedVariableTyping.variable G Q s b x h y j a ltac:(field f) ltac:(field f)).
 eapply(ArithmeticVariableIndexObservation.observe G Q _ _ a _ _ ltac:(field f)t);intros J g i m code;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 exact(by_index J(rename_parameters g Q)(rn g v)(rr g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j)(rn g a)i ltac:(lift m f ArithmeticCapturedSourceVariables.facts_ren)code).
Qed.

Theorem leaf G M N v s b x h y j kind a (mm:derives G(conditions M))(fund:derives G(room N v))(size:derives G(cap M(iterate 3669 v)))
 (p:derives G(row M s b x h y j))(shape:derives G(Eq b(unary(ArithmeticScopeConstructors.leaf_tag kind)a))):derives G(ty N(s 0)(s 1)(s 5)(s 6)).
Proof.
 pose(mn:=and_left _ _ _ fund). pose(B:=iterate 3669 v).
 pose(top:=height_monotone 3669 10000 ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) G v).
 assert(incl:derives G(inc M N)).
 {apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mm|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|]].
  apply and_intro;eapply transitive;[exact(and_left _ _ _ size)|eapply transitive;[exact top|field fund]|
  exact(and_right _ _ _ size)|eapply transitive;[exact top|field fund]]. }
 pose(old:=promote G M N s b x h y j incl p).
 pose(t:=and_left _ _ _ (and_left _ _ _ p)). pose(input:=fun i=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ i t)(and_right _ _ _ size)).
 assert(sr:derives G(pair M(s 0)(s 2)b(s 5)x h))by field p.
 assert(cr:derives G(pair M(s 0)(s 2)(s 4)(s 6)y j))by field p.
 pose(endpoint:=fun t0 d z (r:derives G(ArithmeticTypedSourcePackets.read M(s 0)t0 d z))=>transitive _ _ _ _
  (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 r)(transitive _ _ _ _ (and_right _ _ _ size)(increasing 301 G B))).
 assert(wide:derives G(Le(iterate 3413 B)(iterate 10000 v)))by(unfold B;rewrite <-iterate_add;apply height_monotone,PeanoNat.Nat.leb_le;vm_compute;reflexivity).
 pose(syn:=transitive _ _ _ _ wide(and_left _ _ _ (and_right _ _ _ fund))).
 pose(nor:=transitive _ _ _ _ wide(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ fund)))).
 destruct kind.
 - eapply(variable G N B s b x h y j a);unfold facts;repeat first[exact mn|exact syn|exact nor|exact(input 0)|exact(input 1)|
   exact(endpoint _ _ _ (and_right _ _ _ cr))|exact shape|exact old|apply and_intro].
 - exact(ArithmeticCapturedSortTyping.sort G N B s b x h y j a mn syn nor(input 0)(input 1)(endpoint _ _ _ (and_right _ _ _ sr))shape old).
Qed.
End ArithmeticFusedReturnLeaves.
Print Assumptions ArithmeticFusedReturnLeaves.leaf.
