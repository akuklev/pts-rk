(** Locate a copied head by induction on the original signed operator. At a
    capture, the bounded witness carries the original product, its two components
    and both formation judgments at the sort codes of the root declaration. *)
From Stdlib Require Import Lists.List Arith.Compare_dec Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticOffsetContextData
 ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticStampCopyProgram ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteAlternatives
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopySpineLocation ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineLocate
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedOccurrenceCopySpineCapture ArithmeticFusedOccurrenceCopySpineArrival
 ArithmeticRankedLookupInterfaces ArithmeticSelectedProductRoot ArithmeticFusedPrefixFormationVariable ArithmeticFusedFutureEntry ArithmeticTypedOffsetPrefix
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedSpineSyntax ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedVariable ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedSelectedApplication ArithmeticTypingOffsetParameters.
Module ArithmeticFusedGradedSpineArrival.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box. Local Abbreviation pos:=ArithmeticFusedOccurrenceCopySpineLocation.at_node. Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation capture:=ArithmeticFusedOccurrenceCopySpineCapture.point.
Local Abbreviation width:=ArithmeticFusedOccurrenceCopySpineCapture.width.
Local Abbreviation pi:=(binary TPi). Local Abbreviation grade:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation dst X:=(ArithmeticFusedFutureEntry.readout(prefixes X)).
Definition checker(e:fs):=HereditaryNormalParameters (e 20)(e 21)Zero Zero(e 22)(e 23)Zero Zero.
Definition prices(e:fs) A B:=grade(checker e)(e 1)(e 2)A B(e 24)(e 25)(e 26)(e 27).
Definition point(e s:fs):=And(capture e s)(And(Eq(s 10)(pi(s 11)(s 12)))(prices e(s 11)(s 12))).
Definition found e:=exists_block 13(width e)(point(rr(fun i=>13+i)e)Var).
Lemma captured_bounded e s:bounded(capture e s).
Proof. unfold capture,ArithmeticFusedOccurrenceCopySpineCapture.point,cp;repeat first[apply ArithmeticFusedOccurrenceCopySpineLocation.at_bounded|apply ArithmeticOccurrenceRouteAlternatives.branch_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_eq|apply bounded_le|apply bounded_and]. Qed.
Lemma point_ext e z s v(E:forall i,e i=z i)(F:forall i,i<13->s i=v i):point e s=point z v.
Proof. unfold point;rewrite(ArithmeticFusedOccurrenceCopySpineCapture.point_ext e z s v E ltac:(intros;apply F;lia)).
 unfold prices,checker;repeat rewrite E;repeat rewrite F by lia;reflexivity. Qed.
Lemma point_ren e s f:rename_formula f(point e s)=point(rr f e)(rr f s).
Proof. unfold point,prices;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineCapture.point_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren;reflexivity. Qed.
Lemma point_sub e s f:subst_formula f(point e s)=point(ss f e)(ss f s).
Proof. unfold point,prices,grade,ArithmeticRankedLookupInterfaces.grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;
 cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineCapture.point_sub,!ArithmeticTypedEnvironmentSyntax.typing_subst,
 !ArithmeticCheckerFacts.fact_subst,!ArithmeticOffsetContextData.binary_subst,!ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma found_ext e z(E:forall i,e i=z i):found e=found z.
Proof. unfold found,ArithmeticFusedOccurrenceCopySpineCapture.width;rewrite(E 10),(E 17);f_equal;apply point_ext;[intro i;unfold rr;rewrite E;reflexivity|reflexivity]. Qed.
Lemma found_ren e f:rename_formula f(found e)=found(rr f e).
Proof. unfold found;rewrite block_rename,point_ren;f_equal;apply point_ext;[intro i;apply up_rename|intros i I;unfold rr;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact I]. Qed.
Lemma found_sub e f:subst_formula f(found e)=found(ss f e).
Proof. unfold found;rewrite block_subst,point_sub;f_equal;apply point_ext;[intro i;apply lifted_up|intros i I;unfold ss;cbn [subst_term];apply lifts_before;exact I]. Qed.
Lemma found_bounded e:bounded(found e).
Proof.
 apply exists_bounded;unfold point;apply bounded_and.
 - apply captured_bounded.
 - apply bounded_and;[apply bounded_eq|]. unfold prices,ArithmeticRankedLookupInterfaces.grades,ArithmeticWorkerBodyLabelledLambda.sorted,
   ArithmeticWorkerBodyLabelledLambda.number;repeat first[apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and].
Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ _ _ _ _ _=>found e)
 (fun e _ _ _ _ _ _=>found_bounded e)(fun e z _ _ _ _ _ _=>found_ext e z)(fun e _ _ _ _ _ _=>found_ren e)(fun e _ _ _ _ _ _=>found_sub e).
Definition store G e s(room:forall i,i<13->derives G(Le(s i)(width e)))(site:derives G(point e s)):derives G(found e).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 13(width e)_ s);[exact room|rewrite point_sub,(point_ext (ss(assign 13 s)(rr(fun i=>13+i)e))e(ss(assign 13 s)Var)s (fun i=>assign_up 13 s(e i))(fun i I=>assign_before 13 s i I));exact site]. Defined.
Theorem open_site G e B(H:derives G(found e))(go:forall K f s,ext G K f->derives K(point(rr f e)s)->derives K(rename_formula f B)):derives G B.
Proof. eapply eliminate;[|exact H];unfold raise;eapply(go _ (fun i=>13+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
Local Abbreviation agree:=ArithmeticFusedOccurrenceCopySpineArrival.source.
Local Abbreviation data:=ArithmeticFusedOccurrenceCopySpineLocate.resources.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation root:=ArithmeticSelectedProductRoot.root. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Definition destination e X:=checker e=dst X.
Definition collect G X e n D U V c cv (resources:data G e)(src:agree e X)(dest:destination e X)(mx:derives G(ready X))
 (declaration:derives G(root(prefixes X)n D U V c cv(e 24)(e 25)(e 26)(e 27)))
 (prefix:derives G(pre(prefixes X)n D(e 3)(e 2)))(age:derives G(Eq(Add n(e 3))(e 1))):
 ArithmeticFusedOccurrenceCopySpineLocate.captured G motive X e.
Proof.
 intros J g z Y m ez ey f x T o uf ux bl br b frame decl selected at0.
 destruct src as [[hs hb]ht].
 assert(S0:agree z Y)by(unfold agree,ArithmeticFusedOccurrenceCopySpineArrival.source;rewrite(ez 17),(ez 18),(ez 19),hs,hb,ht,ey,ArithmeticFusedSelectedTypedMark.size_ren;repeat split;reflexivity).
 pose(res:=ArithmeticFusedOccurrenceCopySpineLocate.transfer _ _ _ _ _ m ez resources).
 destruct frame as [original left right lcp rcp header joined].
 pose(rooms:=ArithmeticFusedOccurrenceCopySpineArrival.limits J z Y b f x T o uf ux bl br res S0 at0 header left).
 pose(s0:=fun i=>nth i[b;f;x;T;ArithmeticFusedSelectedApplication.label o;uf;ux;bl;br;o 5;pi(o 0)(o 1);o 0;o 1]Zero).
 eapply(store J z s0).
 - destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts J ArithmeticBinaryConstructors.PiNode (o 0)(o 1)(width z)(rooms 10 ltac:(lia)))as [lb rb].
   intros i bound.
   assert(same:forall h,h<11->s0 h=nth h[b;f;x;T;ArithmeticFusedSelectedApplication.label o;uf;ux;bl;br;o 5;pi(o 0)(o 1)]Zero).
   { intros h range;do 11(destruct h as [|h];[reflexivity|]);lia. }
   destruct (lt_dec i 11) as [early|late].
   + rewrite same by exact early;exact(rooms i early).
   + do 11(destruct i as [|i];[lia|]);destruct i as [|[|i]];[exact lb|exact rb|lia].
 - apply and_intro.
   + destruct S0 as [[s17 s18]s19];unfold capture,ArithmeticFusedOccurrenceCopySpineCapture.point.
     rewrite s17,s18,s19;apply and_intro;[exact at0|apply and_intro;[exact header|apply and_intro;[exact joined|exact selected]]].
   + apply and_intro;[apply eq_reflexivity|].
     assert(dest0:destination z Y).
     { subst Y;unfold destination,checker. rewrite(ez 20),(ez 21),(ez 22),(ez 23).
       change (rename_parameters g(checker e)=rename_parameters g(dst X));rewrite dest;reflexivity. }
     unfold prices;rewrite dest0. subst Y;rewrite(ez 1),(ez 2),(ez 24),(ez 25),(ez 26),(ez 27).
     eapply(ArithmeticFusedPrefixFormationVariable.observed_lookup J (ren g X)(rn g n)(rn g D)(rn g U)(rn g V)(rn g c)(rn g cv)
       (rn g(e 24))(rn g(e 25))(rn g(e 26))(rn g(e 27))(rn g(e 3))(rn g(e 2))(rn g(e 1))f(o 0)(o 1)).
     * lift m mx ArithmeticSelectedStampLeaves.ready_ren.
     * lift m declaration ArithmeticSelectedProductRoot.root_ren.
     * lift m prefix ArithmeticTypedOffsetPrefix.state_rename.
     * exact(m _ age).
     * rewrite <-(ez 1),<-(ez 2);field(and_left _ _ _ (and_right _ _ _ original)).
     * rewrite <-(ez 2),<-(ez 3);field selected.
Qed.
Theorem discover G X e n D U V c cv t T l u a b(resources:data G e)(src:agree e X)(dest:destination e X)(mx:derives G(ready X))
 (declaration:derives G(root(prefixes X)n D U V c cv(e 24)(e 25)(e 26)(e 27)))
 (prefix:derives G(pre(prefixes X)n D(e 3)(e 2)))(age:derives G(Eq(Add n(e 3))(e 1)))
 (mark:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (app0:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(old:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a))(at0:derives G(pos e b t l u a)):
 derives G(Or(ArithmeticFusedOccurrenceCopySpineClosed.inert(e 16)u)(found e)).
Proof. exact(ArithmeticFusedOccurrenceCopySpineLocate.locate G motive X e t T l u a b resources mx mark machine
 (collect G X e n D U V c cv resources src dest mx declaration prefix age)app0 old copy at0). Qed.
Definition inputs(e:fs) X ca i cb j k:=
 if Nat.ltb k 20 then e k else nth (k-20) [syntax_bound(dst X);normal_bound(dst X);syntax_table(dst X);normal_table(dst X);ca;i;cb;j] Zero.
Theorem at_prefix G X e n D U V c cv ca i cb j t T l u a b(resources:data G e)(src:agree e X)(mx:derives G(ready X))
 (declaration:derives G(root(prefixes X)n D U V c cv ca i cb j))
 (prefix:derives G(pre(prefixes X)n D(e 3)(e 2)))(age:derives G(Eq(Add n(e 3))(e 1)))
 (mark:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (app0:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(old:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a))(at0:derives G(pos e b t l u a)):
 derives G(Or(ArithmeticFusedOccurrenceCopySpineClosed.inert(e 16)u)(found(inputs e X ca i cb j))).
Proof.
 pose(z:=inputs e X ca i cb j).
 assert(res:data G z).
 { destruct resources as [chart bound cost];constructor;[exact chart| |exact cost].
   intros [|[|[|[|k]]]] h0;[exact(bound 0 h0)|exact(bound 1 h0)|exact(bound 2 h0)|exact(bound 3 h0)|lia]. }
 exact(discover G X z n D U V c cv t T l u a b res src eq_refl mx declaration prefix age mark machine app0 old copy at0).
Qed.
End ArithmeticFusedGradedSpineArrival.
Print Assumptions ArithmeticFusedGradedSpineArrival.discover.
Print Assumptions ArithmeticFusedGradedSpineArrival.open_site.
Print Assumptions ArithmeticFusedGradedSpineArrival.at_prefix.
