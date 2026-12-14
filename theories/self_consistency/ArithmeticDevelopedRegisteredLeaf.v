(** Read the two grades of a nonapplication source child on its own
    marked sweep, using its registered source declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticOccurrenceRouteAlternatives
 ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedLambdaComparison
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticLiftedPassConstructors ArithmeticOccurrenceCopyDescent ArithmeticDevelopedSourcePolicy
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkWitness ArithmeticLiftedPassFunctionality ArithmeticDevelopedNormalArgument ArithmeticProjectedRawInput ArithmeticHereditaryNormalSyntax ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSelectedStampLeaves ArithmeticDevelopedDeclarationLink ArithmeticDevelopedSelectedLeafClassifier ArithmeticTreeDeductions
 ArithmeticDevelopedRootOperand ArithmeticDevelopedOperandHeadCases ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedSelectedLeafPrices
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedPathStart.
Module ArithmeticDevelopedRegisteredLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation cfg:=ArithmeticHereditaryNormalSetup.conditions.
Local Abbreviation sig0:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation prices:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation register:=ArithmeticFusedSelectedIndexedQuery.contents.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation edge:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant.
Local Ltac part H := ea_project H.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Lemma at_index G p k k' t (act:derives G(picked p k t))(same:derives G(Eq k k')):derives G(picked p k' t).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true p k t Zero Zero Zero _ act).
 intros J f v more fit data;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren.
 eapply(ArithmeticFusedOccurrenceCopyChoice.select J _ _ _ (v 0));[exact(and_left _ _ _ data)|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ data)];repeat first[split|apply eq_reflexivity|exact(more _ same)|exact tt].
Qed.
Lemma literal G X Z n E t l U A B a i b j (check:derives G(cfg(obs X)))(table:derives G(chart X Z))
 (node:derives G(sig0 X Z n E t U l))(ty:derives G(Eq U(pi A B)))(grade:derives G(prices(obs X)n E A B a i b j))
 (head:derives G(shape true t)):derives G(rd(src X)n t l i j).
Proof.
 unfold shape in head;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact head].
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedPathDeclarationNestedLambda.read_ren.
 match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(f:=fun i=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G t F)end.
 pose(Y:=ArithmeticSelectedStampWitness.ren f X).
 assert(tt0:derives J(Eq(rn f t)(lam(Var 1)(Var 0))))by apply here.
 pose proof(m _ ty)as u0;cbn[rename_formula]in u0;rewrite ArithmeticBinaryConstructors.binary_rename in u0.
 pose proof(m _ node)as entry;rewrite ArithmeticFusedSelectedTypedMark.row_ren in entry.
 assert(signed:derives J(sig0 Y(rn f Z)(rn f n)(rn f E)(lam(Var 1)(Var 0))(pi(rn f A)(rn f B))(rn f l)))by(eapply ArithmeticFactTransport.transport;[|exact entry];eqs).
 pose(read:=ArithmeticFusedPathDeclarationNestedLambda.reading J Y(rn f Z)(rn f n)(rn f E)(Var 1)(Var 0)(rn f A)(rn f B)(rn f a)(rn f i)(rn f b)(rn f j)(rn f l)
 ltac:(lift m check ArithmeticHereditaryNormalSetup.conditions_rename)ltac:(lift m table ArithmeticFusedSelectedTypedMarkTable.model_ren)signed ltac:(lift m grade ArithmeticRankedLookupInterfaces.grades_ren)).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point J(src Y)(rn f n)(lam(Var 1)(Var 0))(rn f l)(rn f t)(rn f l)(rn f i)(rn f j)tt0(eq_reflexivity _ _)read).
Qed.
Lemma split_head G bit t target (h:derives G(shape bit t))
 (go:forall J f x y,mv G J f->derives J(Eq(rn f t)(binary(ArithmeticFusedOccurrenceCopyHead.kind bit)x y))->derives J(rename_formula f target)):derives G target.
Proof.
 unfold shape in h;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact h].
 unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.
Lemma app_normal G X Z n D t T l (table:derives G(chart X Z))(node:derives G(sig0 X Z n D t T l))(app:derives G(shape false t)):
 derives G(ArithmeticHereditaryNormalSyntax.normal(obs X)n t).
Proof.
 eapply(split_head G false t _ app);intros J f fn x more form;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose(Y:=ArithmeticSelectedStampWitness.ren f X).
 pose proof(more _ node)as old;rewrite ArithmeticFusedSelectedTypedMark.row_ren in old.
 assert(row:derives J(sig0 Y(rn f Z)(rn f n)(rn f D)(binary TApp fn x)(rn f T)(rn f l)))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 eapply(ArithmeticFusedSelectedTypedMarkView.application J Y(rn f Z)(rn f n)(rn f D)fn x(rn f T)(rn f l)_ ltac:(lift more table ArithmeticFusedSelectedTypedMarkTable.model_ren)row).
 intros K g o ext _ origin _ _;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof(ext _ form)as same;cbn[rename_formula]in same;rewrite ArithmeticBinaryConstructors.binary_rename in same;pose(back:=symmetry _ _ _ same).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ origin))];eqs.
Qed.
(** An application in the signed chart is normal. A sweep of that entry
    cannot be the first place where the replacement becomes a lambda. *)
Lemma replacement_head G X Z n D t T l q y c A B (check:derives G(cfg(obs X)))(table:derives G(chart X Z))
 (node:derives G(sig0 X Z n D t T l))(sc:ArithmeticProjectedRawInput.scoped G n t)
 (tables:derives G(grid q))(syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3))))
 (pass:derives G(edge q n t l y c))(end0:derives G(Eq y(lam A B))):derives G(shape true t).
Proof.
 eapply or_elim;[exact(ArithmeticDevelopedOperandHeadCases.sweep G q n t l y c A B tables pass end0)|apply here|].
 pose(norm:=app_normal _ X Z n D t T l(under _ _ _ table)(under _ _ _ node)(here G(shape false t))).
 destruct sc as [W [R [mr ss]]].
 assert(sc1:ArithmeticProjectedRawInput.scoped (shape false t::G)n t)by(exists W,R;split;apply under;assumption).
 pose(fix0:=ArithmeticDevelopedNormalArgument.swept _ (obs X)q n t l y c(under _ _ _ check)(under _ _ _ tables)(under _ _ _ syntax)(under _ _ _ pass)sc1 norm).
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;eapply transitivity;[exact fix0|apply under;exact end0].
Qed.
Lemma at_replacement G X Z P w Q U0 D V C oh th q n raw label y c A B
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (point:derives G(And(Eq raw(w 5))(Eq label(w 6))))(tables:derives G(grid q))
 (syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3))))(seen:derives G(edge q n raw label y c))(fired:derives G(Eq y(lam A B))):
 derives G(shape true(w 5)).
Proof.
 pose(bank:=iv _ _ _ _ _ _ _ _ _ _ _ _ auth).
 assert(record:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by part auth.
 assert(edge0:derives G(edge q(w 3)(w 5)(w 6)y c))by(eapply ArithmeticFactTransport.transport;[|exact seen];repeat first[split|apply eq_reflexivity|exact(and_left _ _ _ point)|exact(and_right _ _ _ point)|exact level|exact tt]).
 assert(sc:ArithmeticProjectedRawInput.scoped G(w 3)(w 5)).
 { eexists;eexists;split;[exact(ArithmeticDevelopedRegisteredOperandCopy.scope_model bank)|exact(ArithmeticDevelopedRegisteredOperandCopy.scoped bank)]. }
 exact(replacement_head G X Z(w 3)D(w 5)V(w 6)q y c A B ltac:(part auth)ltac:(part auth)(and_right _ _ _ record)sc tables syntax edge0 fired).
Qed.
Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Lemma lambda_product G X Z n E t T l (chart0:derives G(chart X Z))(row0:derives G(sig0 X Z n E t T l))(lambda:derives G(shape true t)):derives G(prod T).
Proof.
 eapply(split_head G true t _ lambda);intros J f A body more eq;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
 pose(Y:=ArithmeticSelectedStampWitness.ren f X);pose proof(more _ row0)as row;rewrite ArithmeticFusedSelectedTypedMark.row_ren in row.
 assert(at_lam:derives J(sig0 Y(rn f Z)(rn f n)(rn f E)(lam A body)(rn f T)(rn f l)))by(eapply ArithmeticFactTransport.transport;[|exact row];eqs).
 eapply(ArithmeticFusedSelectedTypedMarkView.invert J Y(rn f Z)(rn f n)(rn f E)(lam A body)(rn f T)(rn f l)_ ltac:(lift more chart0 ArithmeticFusedSelectedTypedMarkTable.model_ren) at_lam).
 intros K g r s ext en ed subj typ lab data kids;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren,ArithmeticBinaryConstructors.binary_rename in *.
 destruct r as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 eapply ArithmeticFusedPathDeclarationRecoveredProduct.put;eapply transitivity;[exact typ|eapply and_left;eapply and_right;exact data].
Qed.
Theorem at_prices G X Z P w Q U0 D V C oh th (s:fs) p n t U l u m g h raw label q y c Aout Bout A B a i b j
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (reg:derives G(register X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)t l u m U g h))
 (first:bd G p(s 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(s 4)u m)(key n raw label)))
 (nonapp:derives G(Not(shape false t)))(tables:derives G(grid q))(seen:derives G(edge q n raw label y c))(fired:derives G(Eq y(lam Aout Bout)))
 (machine:derives G(ArithmeticUniformStampObservers.models p))(paid:derives G(keeps p n raw label y c))
 (product:derives G(Eq U(pi A B)))(gr:derives G(prices(obs X)(s 0)(s 1)A B a i b j))
 (syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3)))):derives G(rd(pars p)n y c i j).
Proof.
 pose(in0:=iv _ _ _ _ _ _ _ _ _ _ _ _ auth).
 assert(off:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))by(pose proof(ltac:(part auth):derives G(ArithmeticFusedSelectedPathStart.funded X P w))as fund;exact(and_left _ _ _ fund)).
 pose(mc:=ArithmeticDevelopedRegisteredOperandCopy.copies in0).
 pose(physical:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p s t U l u m g h n raw label off level reg first last past).
 pose(index0:=and_left _ _ _ (and_right _ _ _ physical)).
 pose(cp:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ physical))).
 pose(ch:=ArithmeticDevelopedOperandHeadCases.at_root G X Z P w s t U l u m g h p n raw label q y c Aout Bout off level mc reg first last past nonapp tables seen fired).
 pose(pos:=and_right _ _ _ (and_left _ _ _ reg));pose(loc:=and_left _ _ _ pos).
 pose(sel0:=and_left _ _ _ (and_right _ _ _ pos));pose(node:=and_left _ _ _ (and_right _ _ _ reg));pose(type0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ reg))).
 assert(select:derives G(ArithmeticSelectedStampStorage.sel(obs X)(ArithmeticSelectedStampWitness.selections X)(s 0)(w 4)t l(w 7)))by(eapply ArithmeticFactTransport.transport;[|exact sel0];eqs).
 assert(typed:derives G(ArithmeticTypedEnvironmentSyntax.typing(obs X)(s 0)(s 1)t(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact type0];eqs).
 eapply or_elim;[exact ch| |].
 - pose(auth1:=under _ (shape true t) _ auth);pose(bank:=iv _ _ _ _ _ _ _ _ _ _ _ _ auth1).
   eapply ArithmeticDevelopedRegisteredOperandCopy.through;[exact bank|exact(ArithmeticDevelopedRegisteredOperandCopy.price_model bank)|apply under;exact machine| |apply under;exact cp|apply under;exact select|apply under;exact paid].
   eapply(literal _ X Z(s 0)(s 1)t l U A B a i b j);[part auth1|part auth1|apply under;exact node|apply under;exact product|apply under;exact gr|apply here].
 - match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(facts:=here K H);pose(auth1:=under K H _ auth)end.
   pose(bank:=iv _ _ _ _ _ _ _ _ _ _ _ _ auth1).
   pose(ix:=at_index J(box w)(w 4)(s 3)t(and_left _ _ _ facts)(under _ _ _ (symmetry _ _ _ index0))).
   pose(eqs0:=and_right _ _ _ facts).
   pose(replacement:=at_replacement J X Z P w Q U0 D V C oh th q n raw label y c Aout Bout auth1(under _ _ _ level)eqs0(under _ _ _ tables)(under _ _ _ syntax)(under _ _ _ seen)(under _ _ _ fired)).
   pose(read:=ArithmeticDevelopedSelectedLeafPrices.source J X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)t A B a i b j
    ltac:(part auth1)(ArithmeticDevelopedRegisteredOperandCopy.copies bank)(and_left _ _ _ auth1)(under _ _ _ loc)ix(under _ _ _ typed)(under _ _ _ gr)replacement).
   pose(phys:=ArithmeticFusedOccurrenceCopyInterfaceUse.point J(src X)(w 3)(w 5)(w 6)raw label i j(and_left _ _ _ eqs0)(and_right _ _ _ eqs0)read).
   exact(ArithmeticFusedOccurrenceCopyInterface.sweep J(src X)p(w 3)n raw label y c i j(ArithmeticDevelopedRegisteredOperandCopy.price_model bank)(under _ _ _ machine)phys(under _ _ _ paid)).
Qed.
Theorem classifier G X Z P w Q U0 D V C oh th (s:fs) p n t U l u m g h raw label q y c Aout Bout
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (reg:derives G(register X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)t l u m U g h))
 (first:bd G p(s 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(s 4)u m)(key n raw label)))
 (nonapp:derives G(Not(shape false t)))(tables:derives G(grid q))(seen:derives G(edge q n raw label y c))(fired:derives G(Eq y(lam Aout Bout)))
 (syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3))))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (link:derives G(ArithmeticDevelopedDeclarationLink.declared(obs X)(w 3)(w 4)(w 1)V)):derives G(prod U).
Proof.
 pose(in0:=iv _ _ _ _ _ _ _ _ _ _ _ _ auth).
 assert(off:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))by(pose proof(ltac:(part auth):derives G(ArithmeticFusedSelectedPathStart.funded X P w))as fund;exact(and_left _ _ _ fund)).
 pose(mc:=ArithmeticDevelopedRegisteredOperandCopy.copies in0).
 pose(physical:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p s t U l u m g h n raw label off level reg first last past).
 pose(index0:=and_left _ _ _ (and_right _ _ _ physical)).

 pose(ch:=ArithmeticDevelopedOperandHeadCases.at_root G X Z P w s t U l u m g h p n raw label q y c Aout Bout off level mc reg first last past nonapp tables seen fired).
 pose(pos:=and_right _ _ _ (and_left _ _ _ reg));pose(loc:=and_left _ _ _ pos).
 pose(node:=and_left _ _ _ (and_right _ _ _ reg));pose(type0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ reg))).
 eapply or_elim;[exact ch| |].
 - exact(lambda_product _ X Z(s 0)(s 1)t U l ltac:(apply under;part auth)(under _ _ _ node)(here G(shape true t))).
 - match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(facts:=here K H);pose(auth1:=under K H _ auth)end.
   pose(ix:=at_index J(box w)(w 4)(s 3)t(and_left _ _ _ facts)(under _ _ _ (symmetry _ _ _ index0))).
   pose(lm:=at_replacement J X Z P w Q U0 D V C oh th q n raw label y c Aout Bout auth1(under _ _ _ level)(and_right _ _ _ facts)(under _ _ _ tables)(under _ _ _ syntax)(under _ _ _ seen)(under _ _ _ fired)).
   assert(record:derives J(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by part auth1.
   pose(root_type:=lambda_product J X Z(w 3)D(w 5)V(w 6)ltac:(part auth1)(and_right _ _ _ record)lm).
   exact(ArithmeticDevelopedSelectedLeafClassifier.selected J X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)t U V(under _ _ _ ready)(under _ _ _ root)(under _ _ _ link)root_type(under _ _ _ loc)(under _ _ _ mc)ix(under _ _ _ type0)).
Qed.
End ArithmeticDevelopedRegisteredLeaf.
Print Assumptions ArithmeticDevelopedRegisteredLeaf.at_prices.
Print Assumptions ArithmeticDevelopedRegisteredLeaf.classifier.
