(** Recover the selected index-one declaration and its two sort codes and grades in the independent checker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import
 EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticBinaryConstructors ArithmeticSelectedStampPrefixSupply ArithmeticSelectedProductRoot
 ArithmeticSelectedProductPrefix ArithmeticSelectedDeclarationTransport ArithmeticSelectedDeclarationHead
 ArithmeticTypingOffsetParameters ArithmeticTypedOffsetPrefix ArithmeticFusedPrefixFormationVariable
 ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationRootProduct
 ArithmeticFusedFutureEntry ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticRankStampNodes
 ArithmeticRankedLookupInterfaces ArithmeticHereditaryNormalSetup ArithmeticFreshProductGrades
 ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceTransfer ArithmeticFusedSelectedQueryLambda ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopyChoice ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedQueryDomain ArithmeticFusedSelectedTypedMarkView
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticSelectedVariableClassifier
 ArithmeticLookupViews ArithmeticGreedyClassifierGrades ArithmeticRankStampVariableGrade
 ArithmeticAdditionCancellation ArithmeticNaturalInjectivity ArithmeticCallCongruence.

Module ArithmeticDevelopedEnclosingCutoffPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
 Local Abbreviation one:=(Succ Zero).
Local Abbreviation prod:=(binary TPi). Local Abbreviation ctx:=(binary GExtend).
Local Abbreviation formed:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation bank:=ArithmeticTypedSourceTransfer.models. Local Abbreviation look P E d T:=(ArithmeticCheckerFacts.fact(syntax_table P)(Succ(syntax_bound P))Lookup[E;d;T]).
Local Abbreviation family:=ArithmeticSelectedDeclarationTransport.frame. Local Abbreviation root:=ArithmeticSelectedProductRoot.root.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation dst:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation ins:=ArithmeticSelectedProductRoot.input. Local Abbreviation bind:=ArithmeticFreshProductGrades.ctx.

Local Abbreviation rv:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Ltac lift h m rule:=let a:=fresh in pose proof(m _ h)as a;rewrite rule in a;exact a.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Local Lemma prices_at_prefix G F P n D U V c cv ca i cb j d E m t A B
 (cfg:derives G(conditions P))(fund:derives G(family F P))(decl:derives G(root F n D U V c cv ca i cb j))
 (prefix:derives G(pre F n D d E))(age:derives G(Eq(Add n d)m))
 (body:derives G(ty P m E t(prod A B)))(selected:derives G(look P E d(prod A B))):
 derives G(formed(dst F)m E A B ca i cb j).
Proof.
 pose(mf:=and_left _ _ _ fund).
 assert(depth:derives G(Le d(ArithmeticTypingOffsetParameters.amount F))).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply left_equality;[apply symmetry;exact age|]].
   eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 body)|field fund]. }
 pose(room:=ArithmeticSelectedDeclarationTransport.enough _ _ _ _ fund(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 body)).
 assert(lk:derives G(look P E(Add Zero d)(prod A B))).
 { eapply ArithmeticFactTransport.transport;[|exact selected];repeat first[split|apply eq_reflexivity|apply symmetry,ArithmeticAdditionOrder.left_zero|exact tt]. }
 pose(offset:=ArithmeticFusedPrefixFormationVariable.offset_at_prefix G F(syntax_bound P)(syntax_table P)n D d E Zero U V c(prod A B)
   mf(original_model _ _ cfg)depth room prefix ltac:(field decl) ltac:(field(and_left _ _ _ (and_right _ _ _ decl)))lk).
 eapply ArithmeticFusedPathDeclarationRootProduct.retime;[exact age|].
 exact(ArithmeticFusedPathDeclarationProductTransport.transport G F n D d E U V A B ca i cb j mf prefix depth room ltac:(field decl)offset).
Qed.

Local Lemma one_level G F P Y n D U V c cv ca i cb j a z v t A B da I db J
 (cfg:derives G(conditions P))(fund:derives G(family F P))(decl:derives G(root F n D U V c cv ca i cb j))
 (normal:derives G(nf P n a))(bindsort:derives G(sorted P n D a z v))
 (typed:derives G(ty P(Succ n)(ctx D a)t(prod A B)))(selected:derives G(look P(ctx D a)one(prod A B)))
 (my:derives G(bank Y))(wanted:derives G(formed Y(Succ n)(ctx D a)A B da I db J)):
 derives G(And(Eq i I)(Eq j J)).
Proof.
 pose(eq0:=ltac:(apply arithmetic,addition_zero):derives G(Eq(Add n Zero)n)).
 assert(added:derives G(pre F n D one(ctx D a))).
 { eapply(ArithmeticSelectedProductPrefix.advance G F P n D Zero D U V c cv ca i cb j a z v t(prod A B)fund decl).
   - exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ decl))).
   - eapply ArithmeticFactTransport.transport;[|exact normal];eqs.
   - apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ bindsort)];eqs|exact(and_right _ _ _ bindsort)].
   - eapply ArithmeticFactTransport.transport;[|exact typed];repeat first[split|apply eq_reflexivity|apply successor,symmetry;exact eq0|exact tt]. }
 assert(age:derives G(Eq(Add n one)(Succ n))).
 { eapply transitivity;[apply arithmetic,addition_successor|apply successor;exact eq0]. }
 pose(actual:=prices_at_prefix G F P n D U V c cv ca i cb j one(ctx D a)(Succ n)t A B cfg fund decl added age typed selected).
 pose(mf:=and_left _ _ _ fund).
 exact(ArithmeticFusedPathDeclarationRootProduct.compare G(dst F)Y(Succ n)(ctx D a)A B ca i cb j da I db J
  (and_intro _ _ _ (ArithmeticTypingOffsetModels.target_original _ _ mf)(ArithmeticTypingOffsetSetup.target_auxiliary _ _ mf))my actual wanted).
Qed.

Local Lemma in_frame G S F P Y (p:nat->term) a z v t A B da I db J
 (cfg:derives G(conditions P))(frame:derives G(ArithmeticSelectedDeclarationHead.inputs S F P))
 (fund:derives G(family F P))(decl:derives G(ins P p))
 (n:=Succ(p 0))(D:=bind p)
 (normal:derives G(nf P n a))(bindsort:derives G(sorted P n D a z v))
 (typed:derives G(ty P(Succ n)(ctx D a)t(prod A B)))(selected:derives G(look P(ctx D a)one(prod A B)))
 (my:derives G(bank Y))(wanted:derives G(formed Y(Succ n)(ctx D a)A B da I db J)):
 derives G(And(Eq(p 7)I)(Eq(p 9)J)).
Proof.
 eapply(ArithmeticSelectedProductRoot.initialize G S F P p _ frame decl).
 intros K f U V more rooted;cbn[rename_formula].
 eapply(one_level K(rv f F)(rename_parameters f P)(rename_parameters f Y)(Succ(rn f(p 0)))(bind(rr f p))U V
    (rn f(p 4))(rn f(p 5))(rn f(p 6))(rn f(p 7))(rn f(p 8))(rn f(p 9))(rn f a)(rn f z)(rn f v)(rn f t)(rn f A)(rn f B)(rn f da)(rn f I)(rn f db)(rn f J)).
 - lift cfg more conditions_rename.
 - lift fund more ArithmeticSelectedDeclarationTransport.frame_ren.
 - exact rooted.
 - lift normal more ArithmeticHereditaryNormalSyntax.normal_rename.
 - pose proof(more _ bindsort)as z0;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in z0;unfold D,bind,ArithmeticFreshProductGrades.decl in z0;rewrite !ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
 - pose proof(more _ typed)as z0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in z0;unfold D,bind,ArithmeticFreshProductGrades.decl in z0;rewrite !ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
 - pose proof(more _ selected)as z0;rewrite ArithmeticCheckerFacts.fact_rename in z0;cbn[map]in z0;unfold D,bind,ArithmeticFreshProductGrades.decl in z0;rewrite !ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
 - lift my more ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(more _ wanted)as z0;rewrite ArithmeticRankedLookupInterfaces.grades_ren in z0;unfold D,bind,ArithmeticFreshProductGrades.decl in z0;rewrite !ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
Qed.

Theorem at_selected G P Y box (p:nat->term) a z v c A B da i db j
 (cfg:derives G(conditions P))(decl:derives G(ins P p))
 (n:=Succ(p 0))(D:=bind p)
 (normal:derives G(nf P n a))(bindsort:derives G(sorted P n D a z v))
 (typed:derives G(ty P(Succ n)(ctx D a)c(prod A B)))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models box))(picked:derives G(ArithmeticFusedOccurrenceCopyChoice.picked box one c))
 (my:derives G(bank Y))(wanted:derives G(formed Y(Succ n)(ctx D a)A B da i db j)):
 derives G(And(Eq(p 7)i)(Eq(p 9)j)).
Proof.
 pose(found:=ArithmeticFusedSelectedQueryLambda.at_variable G P box(Succ n)(ctx D a)one c(prod A B)cfg machine picked typed).
 pose(lk:=and_right _ _ _ found).
 eapply(ArithmeticSelectedStampPrefixSupply.supply G P _ cfg).
 intros K f S F more frame fund room;cbn[rename_formula].
 eapply(in_frame K S F(rename_parameters f P)(rename_parameters f Y)(rr f p)(rn f a)(rn f z)(rn f v)(rn f c)(rn f A)(rn f B)(rn f da)(rn f i)(rn f db)(rn f j)).
 - lift cfg more conditions_rename.
 - exact frame.
 - exact fund.
 - lift decl more ArithmeticSelectedProductRoot.input_ren.
 - lift normal more ArithmeticHereditaryNormalSyntax.normal_rename.
 - pose proof(more _ bindsort)as z0;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in z0;unfold D,bind,ArithmeticFreshProductGrades.decl in z0;rewrite !ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
 - pose proof(more _ typed)as z0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in z0;unfold D,bind,ArithmeticFreshProductGrades.decl in z0;rewrite !ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
 - pose proof(more _ lk)as z0;rewrite ArithmeticCheckerFacts.fact_rename in z0;cbn[map]in z0;unfold D,bind,ArithmeticFreshProductGrades.decl in z0;rewrite !ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
 - lift my more ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(more _ wanted)as z0;rewrite ArithmeticRankedLookupInterfaces.grades_ren in z0;unfold D,bind,ArithmeticFreshProductGrades.decl in z0;rewrite !ArithmeticBinaryConstructors.binary_rename in z0;exact z0.
Qed.
End ArithmeticDevelopedEnclosingCutoffPrices.
Print Assumptions ArithmeticDevelopedEnclosingCutoffPrices.at_selected.

Module ArithmeticDevelopedEnclosingCutoffInput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.

Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation pi:=(binary TPi). Local Abbreviation ctx:=(binary GExtend).
Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.

Local Ltac lift h m rule:=let a:=fresh in pose proof(m _ h)as a;rewrite rule in a;exact a.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

Local Abbreviation lookup W R D k T:=(raw R(Succ W)Lookup[D;k;T]).
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation prod_ren:=ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
Local Lemma reflect_product G W R k t u (md:derives G(model W R(Succ W)))(shifted:derives G(raw R(Succ W)Shift[k;t;u]))
 (head:derives G(prod u)):derives G(prod t).
Proof.
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G u _ head);intros J f A B more shape;rewrite prod_ren.
 pose proof(more _ shifted)as old;rewrite ArithmeticCheckerFacts.fact_rename in old.
 assert(new:derives J(raw(rn f R)(Succ(rn f W))Shift[rn f k;rn f t;pi A B]))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 eapply(ArithmeticFusedSelectedQueryDomain.shiftback J(rn f W)(rn f R)(rn f k)(rn f t)A B _
   ltac:(lift md more ArithmeticCheckerFacts.model_rename)new).
 intros K g L H next named _ _;rewrite prod_ren;exact(ArithmeticFusedPathDeclarationRecoveredProduct.put K _ L H named).
Qed.

Lemma from_one G W R D U a A B (machine:derives G(model W R(Succ W)))(found:derives G(lookup W R(ctx(ctx D U)a)one(pi A B))):derives G(prod U).
Proof.
 pose(cases:=ArithmeticLookupViews.lookup_view G W R(ctx D U)a one(pi A B)machine found).
 eapply or_elim;[exact cases|apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply and_left;apply here]|].
 match goal with |- derives (?H::?L) _=>eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(here L H)] end.
 unfold ArithmeticQuantifierBlocks.raise;rewrite prod_ren.
 match goal with |- derives (?H::?L) _=>pose(f:=fun i=>2+i);pose(info:=here L H);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 (ArithmeticLookupViews.successor_view W R(ctx D U)one(pi A B)::G) W H);pose(J:=H::L) end.
 pose(more:=fun F(z:derives G F)=>m F(under _ _ _ z)).
 assert(md:derives J(model(rn f W)(rn f R)(Succ(rn f W))))by(lift machine more ArithmeticCheckerFacts.model_rename).
 pose(ix:=imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _))(and_left _ _ _ info)).
 pose proof(and_left _ _ _ (and_right _ _ _ info))as child;unfold ArithmeticClauseFormula.up in child;rewrite ArithmeticBinaryConstructors.binary_rename in child.
 assert(at_zero:derives J(lookup(rn f W)(rn f R)(ctx(rn f D)(rn f U))Zero(Var 1)))by(eapply ArithmeticFactTransport.transport;[|exact child];eqs).
 pose(first:=ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ md at_zero).
 pose proof(and_right _ _ _ (and_right _ _ _ info))as second;unfold ArithmeticClauseFormula.up in second;rewrite ArithmeticBinaryConstructors.binary_rename in second.
 eapply reflect_product;[exact md|exact first|].
 eapply reflect_product;[exact md|exact second|eapply ArithmeticFusedPathDeclarationRecoveredProduct.put;apply eq_reflexivity].
Qed.
Theorem original_domain G Q box n D U a c A B (mq:derives G(conditions Q))(machine:derives G(cm box))(hit:derives G(picked box one c))
 (typed:derives G(ty Q(Succ(Succ n))(ctx(ctx D U)a)c(pi A B))):derives G(prod U).
Proof.
 exact(from_one G(syntax_bound Q)(syntax_table Q)D U a A B(original_model _ _ mq)
   (and_right _ _ _ (ArithmeticFusedSelectedQueryLambda.at_variable G Q box _ _ one c _ mq machine hit typed))).
Qed.
End ArithmeticDevelopedEnclosingCutoffInput.
Print Assumptions ArithmeticDevelopedEnclosingCutoffInput.original_domain.

Module ArithmeticDevelopedEnclosingCutoffFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.

Local Abbreviation pi:=(binary TPi). Local Abbreviation ctx:=(binary GExtend). Local Abbreviation lam:=(binary TLam).

Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation form:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation bank:=ArithmeticTypedSourceTransfer.models. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation rm:=rename_parameters.

Local Ltac lift h m rule:=let a:=fresh in pose proof(m _ h)as a;rewrite rule in a;exact a.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation hit:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Definition fields n D L H x u da i db j (k:nat):=nth k [n;D;L;H;x;u;da;i;db;j]Zero.
Local Ltac later m src:=let h:=fresh in pose proof(m _ src)as h;
 rewrite ?ArithmeticFusedSelectedTypedMarkTable.model_ren,?ArithmeticFusedSelectedTypedMark.row_ren,
 ?conditions_rename,?ArithmeticTypedSourceTransfer.includes_rename,?ArithmeticTypedSourceTransfer.models_rename,?ArithmeticRankedLookupInterfaces.grades_ren,
 ?ArithmeticHereditaryNormalSyntax.normal_rename,?ArithmeticTypedEnvironmentSyntax.typing_rename,?ArithmeticWorkerBodyLabelledLambda.sorted_rename,
 ?ArithmeticOccurrenceCopyDescent.models_ren,?ArithmeticFusedOccurrenceCopyChoice.picked_ren,
 ?ArithmeticCheckerFacts.fact_rename,?ArithmeticBinaryConstructors.binary_rename in h;exact h.

Local Lemma same_code G P Y x a u i (mp:derives G(bank P))(my:derives G(bank Y))
 (first:derives G(num P x a))(second:derives G(num Y u i))(same:derives G(Eq a i)):derives G(Eq x u).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(Add(ArithmeticGreedyClassifierGrades.footprint P)(ArithmeticGreedyClassifierGrades.footprint Y))).
 intros J f R T V H m _ _ _ _ big.
 pose(ip:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ ltac:(later m mp) big(ArithmeticAdditionCancellation.extend_right J _ _)).
 pose(iy:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ ltac:(later m my) big(ArithmeticDigitBounds.extend_left J _ _)).
 pose(l:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [rn f x;rn f a] ip ltac:(unfold num in first;later m first)).
 pose(r:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [rn f u;rn f i] iy ltac:(unfold num in second;later m second)).
 eapply ArithmeticNaturalInjectivity.natural_injective;[exact(original_model _ _ big)|exact l|].
 eapply ArithmeticFactTransport.transport;[|exact r];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact(m _ same)].
Qed.

Local Lemma align G M Y box n D L H a c A B dc dv ac av ca ci cb cj da i db j
 (cfg:derives G(conditions M))(my:derives G(bank Y))(machine:derives G(cm box))(picked:derives G(hit box(Succ Zero)c))
 (normal:derives G(nf M n(pi L H)))(domain:derives G(sorted M n D(pi L H)dc dv))(formed:derives G(form M n D L H ca ci cb cj))
 (na:derives G(nf M(Succ n)a))(sa:derives G(sorted M(Succ n)(ctx D(pi L H))a ac av))
 (old:derives G(ty M(Succ(Succ n))(ctx(ctx D(pi L H))a)c(pi A B)))
 (asked:derives G(form Y(Succ(Succ n))(ctx(ctx D(pi L H))a)A B da i db j)):
 derives G(form M n D L H da i db j).
Proof.
 pose(prices:=ArithmeticDevelopedEnclosingCutoffPrices.at_selected G M Y box(fields n D L H dc dv ca ci cb cj)a ac av c A B da i db j cfg
   (and_intro _ _ _ normal(and_intro _ _ _ domain formed))na sa old machine picked my asked).
 pose(model0:=ArithmeticTypedSourceTransfer.joint G M cfg).
 pose(dcode:=same_code G M Y ca ci da i model0 my(and_right _ _ _ (and_left _ _ _ formed))(and_right _ _ _ (and_left _ _ _ asked))(and_left _ _ _ prices)).
 pose(ccode:=same_code G M Y cb cj db j model0 my(and_right _ _ _ (and_right _ _ _ formed))(and_right _ _ _ (and_right _ _ _ asked))(and_right _ _ _ prices)).
 pose(same:=and_intro _ _ _ (and_left _ _ _ prices)(and_right _ _ _ prices)).
 apply and_intro;apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ formed))];eqs;unfold unary;apply ArithmeticCallCongruence.pair_equal;eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ formed))];eqs;exact(and_left _ _ _ same).
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ formed))];eqs;unfold unary;apply ArithmeticCallCongruence.pair_equal;eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ formed))];eqs;exact(and_right _ _ _ same).
Qed.

Local Lemma at_sorts G M Y box n D L H a c A B dc dv ac av da i db j
 (cfg:derives G(conditions M))(my:derives G(bank Y))(machine:derives G(cm box))(picked:derives G(hit box(Succ Zero)c))
 (normal:derives G(nf M n(pi L H)))(domain:derives G(sorted M n D(pi L H)dc dv))
 (na:derives G(nf M(Succ n)a))(sa:derives G(sorted M(Succ n)(ctx D(pi L H))a ac av))
 (old:derives G(ty M(Succ(Succ n))(ctx(ctx D(pi L H))a)c(pi A B)))
 (asked:derives G(form Y(Succ(Succ n))(ctx(ctx D(pi L H))a)A B da i db j)):
 derives G(form M n D L H da i db j).
Proof.
 eapply(ArithmeticFusedPathDeclarationRootProduct.members G M n D L H(unary TSort dc)_ (ArithmeticTypedSourceTransfer.joint _ _ cfg)normal(and_left _ _ _ domain)).
 intros J f ca ci cb cj m formation;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 eapply(align J(rm f M)(rm f Y)(rr f box)(rn f n)(rn f D)(rn f L)(rn f H)(rn f a)(rn f c)(rn f A)(rn f B)(rn f dc)(rn f dv)(rn f ac)(rn f av)ca ci cb cj(rn f da)(rn f i)(rn f db)(rn f j));try exact formation;
 first[later m cfg|later m my|later m machine|later m picked|later m normal|later m domain|later m na|later m sa|later m old|later m asked].
Qed.
Local Lemma sorted_in G P M n D t c i (incl:derives G(inc P M))(h:derives G(sorted P n D t c i)):derives G(sorted M n D t c i).
Proof. apply and_intro;[eapply ArithmeticTypedSourceTransfer.auxiliary;[exact incl|exact(and_left _ _ _ h)]|
 eapply ArithmeticTypedSourceTransfer.numeric;[exact incl|exact(and_right _ _ _ h)]]. Qed.
Local Lemma at_body G X Z M Y box n D L H a c A B U label dc dv da i db j
 (cfg:derives G(conditions M))(incl:derives G(inc(obs X)M))(my:derives G(bank Y))(machine:derives G(cm box))(picked:derives G(hit box(Succ Zero)c))
 (normal:derives G(nf M n(pi L H)))(na:derives G(nf M(Succ n)a))(dom:derives G(sorted M n D(pi L H)dc dv))
 (chart0:derives G(chart X Z))(row:derives G(node X Z(Succ n)(ctx D(pi L H))(lam a c)U label))
 (old:derives G(ty M(Succ(Succ n))(ctx(ctx D(pi L H))a)c(pi A B)))
 (asked:derives G(form Y(Succ(Succ n))(ctx(ctx D(pi L H))a)A B da i db j)):
 derives G(form M n D L H da i db j).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.binder G X Z true(Succ n)(ctx D(pi L H))a c U label _ chart0 row).
 intros J f ac av price W left right m mark ann body al bl;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose proof( sorted_in _ _ (rm f M) _ _ _ _ _ ltac:(later m incl) ann)as sa.
 rewrite !ArithmeticBinaryConstructors.binary_rename in sa.
 eapply(at_sorts J(rm f M)(rm f Y)(rr f box)(rn f n)(rn f D)(rn f L)(rn f H)(rn f a)(rn f c)(rn f A)(rn f B)(rn f dc)(rn f dv)ac av(rn f da)(rn f i)(rn f db)(rn f j));try exact sa;
 first[later m cfg|later m my|later m machine|later m picked|later m normal|later m dom|later m na|later m old|later m asked].
Qed.
Theorem from_operator G X Z M Y box n D L H a c A B U label da i db j
 (cfg:derives G(conditions M))(incl:derives G(inc(obs X)M))(my:derives G(bank Y))(machine:derives G(cm box))(picked:derives G(hit box(Succ Zero)c))
 (normal:derives G(nf M n(pi L H)))(na:derives G(nf M(Succ n)a))
 (chart0:derives G(chart X Z))(row:derives G(node X Z n D(lam(pi L H)(lam a c))U label))
 (old:derives G(ty M(Succ(Succ n))(ctx(ctx D(pi L H))a)c(pi A B)))
 (asked:derives G(form Y(Succ(Succ n))(ctx(ctx D(pi L H))a)A B da i db j)):
 derives G(form M n D L H da i db j).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.binder G X Z true n D(pi L H)(lam a c)U label _ chart0 row).
 intros J f dc dv price W left right m mark ann body al bl;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose proof(sorted_in _ _ (rm f M) _ _ _ _ _ ltac:(later m incl) ann)as dom.
 rewrite !ArithmeticBinaryConstructors.binary_rename in dom,bl.
 eapply(at_body J(ren f X)(rn f Z)(rm f M)(rm f Y)(rr f box)(rn f n)(rn f D)(rn f L)(rn f H)(rn f a)(rn f c)(rn f A)(rn f B)W right dc dv(rn f da)(rn f i)(rn f db)(rn f j));try exact dom;try exact bl;
 first[later m cfg|later m incl|later m my|later m machine|later m picked|later m normal|later m na|later m chart0|later m old|later m asked].
Qed.
End ArithmeticDevelopedEnclosingCutoffFormation.
Print Assumptions ArithmeticDevelopedEnclosingCutoffFormation.from_operator.
