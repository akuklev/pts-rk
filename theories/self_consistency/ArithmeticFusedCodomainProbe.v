(** A product with a literal sort as codomain raises the input's formation
    grade by exactly one. Lift an actual substitution/read pair through the
    same constructor, keeping the resulting read script explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticNormalizedProgram ArithmeticFusedZeroSelection ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourcePackets
 ArithmeticProductEndpointTyping ArithmeticFusedWorkerRow ArithmeticFusedSpineSortResult ArithmeticSortEndpointTyping ArithmeticTypedSourceProductGrade ArithmeticTypingLocalConstructors
 ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticSubstitutionConstructors ArithmeticReadbackConstructors ArithmeticBinaryConstructors
 ArithmeticCapturedBinderRows ArithmeticFusedZeroBinderPrice ArithmeticGreedyWalkBudget ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticReplacementCodeBudget
 ArithmeticNumericEnvelopes ArithmeticAffineIterationEnvelope ArithmeticNaturalTotality ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticPolynomialTermEnvelope.
Module ArithmeticFusedCodomainProbe.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation q:=ArithmeticNormalizedProgram.query. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation rd:=ArithmeticNormalizedProgram.ReadN. Local Abbreviation ra:=ArithmeticNormalizedProgram.ReadA.
Local Abbreviation raw M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs).
Local Abbreviation lit:=(srt(nc 0)). Local Abbreviation quote0:=(unary CVar(atom TSort)).
Definition wrap t:=pi t lit. Definition script h:=unary CVar(pi h quote0).
Local Opaque iterate.
Definition form_cost n D t i:=sum[Succ n;xt D t;wrap t;q ArithmeticNormalizedProgram.Wf[Succ n;xt D t];invoke Maximum[Succ i;Zero;Succ i]].
Lemma form_sub n D t i f:subst_term f(form_cost n D t i)=form_cost(subst_term f n)(subst_term f D)(subst_term f t)(subst_term f i).
Proof. unfold form_cost,sum,q;cbn[fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma form_bound G v n D t i (nn:derives G(Le n v))(dd:derives G(Le D v))(tt0:derives G(Le t v))(ii:derives G(Le i v)):
 derives G(Le(form_cost n D t i)(iterate 128 v)).
Proof.
 assert(all:forall j,derives G(Le(nth j[n;D;t;i]Zero)v))by(intros [|[|[|[|j]]]];cbn[nth];try assumption;destruct j;apply zero).
 pose proof(expression_bound(form_cost(Var 0)(Var 1)(Var 2)(Var 3))G _ v all)as bound;rewrite form_sub in bound.
 eapply transitive;[exact bound|apply height_monotone;vm_compute;lia].
Qed.
Local Ltac cost_item h:=eapply transitive;[|exact h];unfold form_cost;ArithmeticFusedZeroSelection.pick.
Theorem formation G M v n D t c i b
 (mm:derives G(conditions M))(bs:derives G(Le(iterate 384 v)(syntax_bound M)))(bn:derives G(Le(iterate 384 v)(normal_bound M)))
 (nn:derives G(Le n v))(dd:derives G(Le D v))(tt0:derives G(Le t v))(ii:derives G(Le i v))(bb:derives G(Le b(iterate 128 v)))
 (orig:derives G(typed M n D t(srt c)))(number:derives G(num M c i))(next:derives G(num M b(Succ i))):
 derives G(typed M n D(wrap t)(srt b)).
Proof.
 pose(w:=iterate 128 v). pose(h:=form_bound G v n D t i nn dd tt0 ii). pose(rm:=original_model _ _ mm). pose(nm:=normal_model _ _ mm).
 assert(ss:derives G(Le(iterate 256 w)(syntax_bound M)))by(unfold w;rewrite <-iterate_add;exact bs).
 assert(sn:derives G(Le(iterate 256 w)(normal_bound M)))by(unfold w;rewrite <-iterate_add;exact bn).
 pose(sw:=transitive _ _ _ _ (increasing 256 G w)ss). pose(nw:=transitive _ _ _ _ (increasing 256 G w)sn).
 pose(zero0:=ArithmeticNumericConstructors.zero _ _ _ rm(and_left _ _ _ (capacities _ _ mm))).
 assert(wf:derives G(ArithmeticFusedWorkerRow.wf M(Succ n)(xt D t))).
 { eapply(ArithmeticTypingLocalConstructors.wf_extension _ _ _ _ _ n D t c i);[exact nm|exact rm|exact(and_left _ _ _ orig)|exact(and_right _ _ _ orig)|exact number|].
   eapply transitive;[cost_item h|exact nw]. }
 assert(ready:derives G(ArithmeticFusedSpineSortResult.room M M(Succ n)(xt D t)(nc 0))).
 { eapply(ArithmeticSortEndpointTyping.funding _ _ _ w);[exact mm|exact mm|exact ss|exact sn|cost_item h|cost_item h|apply zero]. }
 pose(tail0:=ArithmeticFusedSpineSortResult.at_index _ _ _ _ _ _ _ ready wf zero0).
 eapply(ArithmeticProductEndpointTyping.product G M w n D t lit c i(nc 0)Zero b(Succ i)mm ss sn);
 [eapply transitive;[exact nn|apply increasing]|eapply transitive;[exact dd|apply increasing]|cost_item h|exact bb|exact orig|exact tail0|exact number|exact zero0|exact next|].
 eapply(ArithmeticTypedSourceProductGrade.maximum _ false);[exact rm|apply zero|eapply transitive;[cost_item h|exact sw]].
Qed.

Definition read_cost n k y t x h z:=sum[invoke Substitute[k;y;wrap t;wrap x];invoke Scope[Succ n;lit];
 q ra[Succ n;lit;atom TSort;lit];q rd[Succ n;lit;quote0;lit];
 q ra[n;wrap x;pi h quote0;wrap z];q rd[n;wrap x;script h;wrap z]].
Lemma read_sub n k y t x h z f:subst_term f(read_cost n k y t x h z)=
 read_cost(subst_term f n)(subst_term f k)(subst_term f y)(subst_term f t)(subst_term f x)(subst_term f h)(subst_term f z).
Proof. unfold read_cost,sum,q;cbn[fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma read_bound G v n k y t x h z (small:forall j,derives G(Le(nth j[n;k;y;t;x;h;z]Zero)v)):
 derives G(Le(read_cost n k y t x h z)(iterate 192 v)).
Proof.
 pose proof(expression_bound(read_cost(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6))G _ v small)as bound;rewrite read_sub in bound.
 eapply transitive;[exact bound|apply height_monotone;vm_compute;lia].
Qed.
Theorem reading G M v n k y raised t x h z (mm:derives G(conditions M))
 (bs:derives G(Le(iterate 192 v)(syntax_bound M)))(bn:derives G(Le(iterate 192 v)(normal_bound M)))
 (small:forall j,derives G(Le(nth j[n;k;y;t;x;h;z]Zero)v))(sh:derives G(raw M Shift[Zero;y;raised]))
 (tail0:derives G(raw M Substitute[Succ k;raised;lit;lit]))(old:derives G(row M n k y t x h z)):
 derives G(row M n k y(wrap t)(wrap x)(script h)(wrap z)).
Proof.
 pose(hd:=read_bound G v n k y t x h z small). pose(rm:=original_model _ _ mm). pose(nm:=normal_model _ _ mm).
 pose(zero0:=ArithmeticNumericConstructors.zero _ _ _ rm(and_left _ _ _ (capacities _ _ mm))).
 pose(s:=transitive _ _ _ _ hd bs). pose(b:=transitive _ _ _ _ hd bn).
 apply and_intro.
 - eapply(ArithmeticSubstitutionConstructors.node _ ArithmeticBinaryConstructors.PiNode _ _ k y raised);[exact rm|exact sh|exact(and_left _ _ _ old)|exact tail0|].
   eapply transitive;[|exact s];unfold read_cost;ArithmeticFusedZeroSelection.pick.
 - eapply ArithmeticReadbackConstructors.atomic;[exact nm| |eapply transitive;[|exact b];unfold read_cost;ArithmeticFusedZeroSelection.pick].
   eapply(ArithmeticReadbackConstructors.node _ ArithmeticBinaryConstructors.PiNode);[exact nm|exact(and_right _ _ _ old)| |eapply transitive;[|exact b];unfold read_cost;ArithmeticFusedZeroSelection.pick].
   eapply ArithmeticReadbackConstructors.atomic;[exact nm| |eapply transitive;[|exact b];unfold read_cost;ArithmeticFusedZeroSelection.pick].
   eapply(ArithmeticReadbackConstructors.leaf _ false);[exact nm| |eapply transitive;[|exact b];unfold read_cost;ArithmeticFusedZeroSelection.pick].
   eapply(ArithmeticScopeConstructors.leaf _ false);[exact rm|exact zero0|apply eq_reflexivity|eapply transitive;[|exact s];unfold read_cost;ArithmeticFusedZeroSelection.pick].
Qed.
Local Abbreviation region:=ArithmeticGreedyWalkBudget.region.
Local Abbreviation price:=ArithmeticGreedyWalkBudget.price.
Local Abbreviation gain:=ArithmeticReplacementCodeBudget.gain.
Local Abbreviation env:=ArithmeticPairEnvelope.envelope. Local Abbreviation level:=ArithmeticCallEnvelope.level.
Definition built (certificate:bool) x:=if certificate then script x else wrap x.
Lemma next_code G v i x certificate (xx:derives G(Le x(region v i)))(lit0:derives G(Le lit v))
 (qc:derives G(Le quote0 v))(tag0:derives G(Le(atom CVar)v)):derives G(Le(built certificate x)(region v(Succ i))).
Proof.
 pose(e:=gain Zero(price v i)). pose(small:=ArithmeticGreedyWalkBudget.small G v i).
 assert(src:derives G(env e x))by(apply ArithmeticGreedyWalkBudget.padded;assumption).
 assert(fixed:forall t,derives G(Le t v)->derives G(env e t)).
 { intros t h;eapply ArithmeticGreedyWalkBudget.padded;[exact small|apply ArithmeticGreedyWalkBudget.member;exact h]. }
 pose(lo:=transitive _ _ _ _ small(ArithmeticReplacementCodeBudget.input_lower G Zero(price v i))).
 pose(p:=fun t (b:derives G(Le t v))=>ArithmeticGreedyWalkBudget.mixed G e ArithmeticBinaryConstructors.PiNode x t lo src(fixed t b)).
 assert(data:derives G(env(level 4(level 2 e))(built certificate x))).
 { destruct certificate.
   - eapply ArithmeticCallEnvelope.enlarge;[apply(ArithmeticPolynomialTermEnvelope.depth_monotone 1 4);lia|].
     apply ArithmeticPairEnvelope.pair_envelope;[eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.level_increases|exact(fixed _ tag0)]|exact(p _ qc)].
   - eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.level_increases|exact(p _ lit0)]. }
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact data|]].
 apply ArithmeticExponentLaws.monotone,ArithmeticGreedyWalkBudget.reserve,reflexive.
Qed.
Lemma region_sub v i f:subst_term f(region v i)=region(subst_term f v)(subst_term f i).
Proof. unfold region,ArithmeticGreedyWalkBudget.region,price,ArithmeticGreedyWalkBudget.price;cbn[subst_term];
 rewrite ArithmeticAffineIterationEnvelope.value_subst,ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma region_bound G v i (iv:derives G(Le i v)):derives G(Le(region v i)(iterate 128 v)).
Proof.
 eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two region _ region_sub eq_refl G v i v(reflexive _ _)iv)|].
 apply height_monotone;vm_compute;lia.
Qed.
End ArithmeticFusedCodomainProbe.
Print Assumptions ArithmeticFusedCodomainProbe.formation.
Print Assumptions ArithmeticFusedCodomainProbe.reading.
Print Assumptions ArithmeticFusedCodomainProbe.next_code.
