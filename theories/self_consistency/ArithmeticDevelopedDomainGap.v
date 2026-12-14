(** Adjacent offsets of a declaration certify the actual weakening gap
    in both components of its product. The codomain cutoff is one higher. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticShiftCancellation
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftZero ArithmeticProjectedBinderBudget ArithmeticFusedPathDeclarationGap ArithmeticFusedSelectedQueryDomain
 ArithmeticTermTowerBounds ArithmeticDevelopedCertifiedShift ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedDomainGap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi).
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation sub:=ArithmeticTypingOffsetParameters.substitutions. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation raw F:=(ArithmeticOffsetSubstitutionSetup.raw_source_bound(sub F)). Local Abbreviation src F:=(ArithmeticOffsetSubstitutionSetup.source_bound(sub F)).
Local Abbreviation table F:=(ArithmeticOffsetSubstitutionSetup.raw_source_table(sub F)).
Local Abbreviation shift W R k t u:=(fact R(Succ W)Shift[k;t;u]).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Lemma identity G F d t u(m:derives G(cfg F))(z:derives G(Eq d Zero))(op:derives G(off F Zero d t u)):derives G(Eq u t).
Proof.
 pose(U:=sub F);pose(Q:=ArithmeticOffsetSubstitutionSetup.coherence U).
 eapply(ArithmeticOffsetShiftZero.zero_identity G Q Zero t u).
 - exact(ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m)).
 - unfold ArithmeticOffsetShiftCoherenceSetup.renamed;eapply ArithmeticFactTransport.transport;[|exact op];eqs.
Qed.
Definition parts W R k A B U V:=And(shift W R k A U)(shift W R(Succ k)B V).
Lemma parts_ren W R k A B U V f:rename_formula f(parts W R k A B U V)=parts(rn f W)(rn f R)(rn f k)(rn f A)(rn f B)(rn f U)(rn f V).
Proof. unfold parts;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma decompose G W R k A B U V(m:derives G(model W R(Succ W)))(op:derives G(shift W R k(pi A B)(pi U V))):derives G(parts W R k A B U V).
Proof.
 eapply(ArithmeticFusedSelectedQueryDomain.shiftback G W R k(pi A B)U V _ m op).
 intros J f a b more same left right;rewrite parts_ren,ArithmeticBinaryConstructors.binary_rename in *.
 pose(ea:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ same));pose(eb:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ same)).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact left| |exact right];eqs.
Qed.
Definition observed G k A B U V result:=forall J f W R,mv G J f->derives J(model W R(Succ W))->
 derives J(parts W R(rn f k)(rn f A)(rn f B)(rn f U)(rn f V))->derives J(rename_formula f result).
Theorem capture G F n k t v u(m:derives G(cfg F))(fit:derives G(Le(Succ k)(src F)))(scope:derives G(sc F n t))
 (lower:derives G(off F Zero k t v))(upper:derives G(off F Zero(Succ k)t u)):
 derives G(ArithmeticDevelopedCertifiedShift.witnessed k v u).
Proof.
 eapply(ArithmeticProjectedBinderBudget.construct G(raw F));intros J f E more allocation.
 pose(P:=rf f F);pose(ee:=and_left _ _ _ allocation).
 assert(p0:derives J(cfg P))by(lift more m ArithmeticTypingOffsetSetup.conditions_rename).
 assert(room:derives J(Le(raw P)(src E))).
 { eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 390)|eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ allocation))|exact(ArithmeticTypingOffsetModels.source_input_bound _ _ ee)]]. }
 pose proof(more _ lower)as lo;rewrite ArithmeticTypingOffsetOrigin.offset_rename in lo.
 pose proof(more _ upper)as hi;rewrite ArithmeticTypingOffsetOrigin.offset_rename in hi.
 pose(edge:=ArithmeticFusedPathDeclarationGap.shift J P E(rn f n)(rn f k)(rn f t)(rn f v)(rn f u)p0 ee room(more _ fit)ltac:(lift more scope ArithmeticTypingOffsetOrigin.type_scope_rename)lo hi).
 pose(syntax:=ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ ee)).
 rewrite ArithmeticDevelopedCertifiedShift.witness_ren;exact(ArithmeticDevelopedCertifiedShift.record J(raw E)(table E)(rn f k)(rn f v)(rn f u)syntax edge).
Qed.
Theorem adjacent G F n k t A B U V result(m:derives G(cfg F))(fit:derives G(Le(Succ k)(src F)))(scope:derives G(sc F n t))
 (lower:derives G(off F Zero k t(pi A B)))(upper:derives G(off F Zero(Succ k)t(pi U V)))(go:observed G k A B U V result):derives G result.
Proof.
 pose(link:=capture G F n k t(pi A B)(pi U V)m fit scope lower upper).
 eapply(ArithmeticDevelopedCertifiedShift.open_witness G k(pi A B)(pi U V)result link);intros J f R more data.
 rewrite !ArithmeticBinaryConstructors.binary_rename in data.
 pose(md:=and_left _ _ _ data).
 exact(go J f _ R more md(decompose J _ R _ _ _ _ _ md(and_right _ _ _ data))).
Qed.
Definition components k A B U V:=And(ArithmeticDevelopedCertifiedShift.witnessed k A U)(ArithmeticDevelopedCertifiedShift.witnessed(Succ k)B V).
Lemma components_ren k A B U V f:rename_formula f(components k A B U V)=components(rn f k)(rn f A)(rn f B)(rn f U)(rn f V).
Proof. unfold components;cbn[rename_formula];rewrite !ArithmeticDevelopedCertifiedShift.witness_ren;reflexivity. Qed.
Theorem identify G k t h A B U V(link:derives G(ArithmeticDevelopedCertifiedShift.witnessed k t h))
 (lower:derives G(Eq t(pi A B)))(upper:derives G(Eq h(pi U V))):derives G(components k A B U V).
Proof.
 eapply(ArithmeticDevelopedCertifiedShift.open_witness G k t h _ link);intros J f R more src;rewrite components_ren.
 pose proof(more _ lower)as lt0;cbn[rename_formula]in lt0;rewrite ArithmeticBinaryConstructors.binary_rename in lt0.
 pose proof(more _ upper)as ht0;cbn[rename_formula]in ht0;rewrite ArithmeticBinaryConstructors.binary_rename in ht0.
 pose(W:=ArithmeticDevelopedCertifiedShift.size(rn f k)(rn f t)(rn f h));pose(md:=and_left _ _ _ src).
 assert(op:derives J(shift W R(rn f k)(pi(rn f A)(rn f B))(pi(rn f U)(rn f V))))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ src)];eqs).
 pose(xs:=decompose J _ _ _ _ _ _ _ md op).
 apply and_intro;eapply ArithmeticDevelopedCertifiedShift.record;[exact md|exact(and_left _ _ _ xs)|exact md|exact(and_right _ _ _ xs)].
Qed.
End ArithmeticDevelopedDomainGap.
Print Assumptions ArithmeticDevelopedDomainGap.adjacent.
