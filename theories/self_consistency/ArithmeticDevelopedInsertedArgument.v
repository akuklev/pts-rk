(** The actual marked offset selects the argument image. At a subsequent
    physical sweep the transported classifier can spend its original read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticProjectedRawInput
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticStandardChainSyntax ArithmeticStandardProgram
 ArithmeticDevelopedInsertionModels ArithmeticDevelopedCallerScopes ArithmeticDevelopedCallerSweep ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicResidualProduct
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedQueryPath
 ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetParameters ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedInsertedArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation packet:=ArithmeticDevelopedInsertionModels.packet.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation pi:=(binary TPi).
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation walk:=ArithmeticStandardProgram.fact.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation mark:=ArithmeticDevelopedQueryPath.shift.
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Definition moved G n arg cod total l b j J f (m:mv G J f)(P:packet G n arg cod total l b j):
 packet J(rn f n)(rn f arg)(rn f cod)(rn f total)(rn f l)(rn f b)(rn f j).
Proof.
 destruct P as [sa sb ss sv sub A B C D R N H T models path].
 refine(ArithmeticDevelopedInsertionModels.Packet _ _ _ _ _ _ _ _ (sc _ _ _ _ _ m sa)(sc _ _ _ _ _ m sb)(sc _ _ _ _ _ m ss)_
 (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m sub)(rn f A)(rn f B)(rn f C)(rn f D)(rn f R)(rn f N)(rn f H)(rn f T)_ _).
 - pose(v:=sc _ _ _ _ _ m sv);clearbody v;rewrite ArithmeticBinaryConstructors.binary_rename in v;exact v.
 - lift m models ArithmeticStandardChainSyntax.chain_rename.
 - pose proof(m _ path)as v;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in v;exact v.
Defined.
Definition at_sweep G p n arg cod total l b j h tag v a target
 (P:packet G n arg cod total l b j)(cost:derives G(Le j h))(mt:derives G(tables p))(mr:derives G(model(p 3)(p 2)(Succ(p 3))))
 (op:derives G(seen p n arg tag v a))
 (go:forall J f next,mv G J f->advance J(rn f n)(rn f cod)(rn f v)(rn f total)next->
 exposed J(rn f n)(rn f total)next(rn f l)(rn f b)(rn f h)->derives J(rename_formula f target)):derives G target.
Proof. destruct P as [sa sb ss sv sub A B C D R N H T models path].
 exact(ArithmeticDevelopedCallerSweep.at_argument G p n arg tag v a cod total l b h A B C D R N H T j target mt mr op sa sb sub models cost path go). Qed.
Definition seed G n arg cod total l b j A B C D R N H T target
 (supply:ArithmeticDevelopedCallerScopes.supply G n arg cod)(prod:ArithmeticProjectedRawInput.scoped G n(pi l b))
 (raw:wit G Substitute[Zero;arg;cod;total])(models:derives G(chain A B C D R N H T))(path:derives G(walk D T n total j(pi l b)))
 (go:forall J f,mv G J f->packet J(rn f n)(rn f arg)(rn f cod)(rn f total)(rn f l)(rn f b)(rn f j)->derives J(rename_formula f target)):derives G target.
Proof.
 eapply(supply target);intros J f m sa sb.
 destruct raw as [W [X [mw sub]]].
 pose proof(m _ mw)as mr;rewrite model_rename in mr.
 pose proof(m _ sub)as row;rewrite fact_rename in row.
 eapply(ArithmeticFusedSymbolicClassifierAdvance.scope_of J(rn f W)(rn f X)(rn f n)(rn f cod)(rn f arg)(rn f total)_ mr row sa sb).
 intros K g more ss;rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(fg:=fun i=>g(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 eapply(go K fg both).
 refine(ArithmeticDevelopedInsertionModels.Packet _ _ _ _ _ _ _ _ _ _ _ _ _ (rn fg A)(rn fg B)(rn fg C)(rn fg D)(rn fg R)(rn fg N)(rn fg H)(rn fg T)_ _).
 - pose(a:=sc _ _ _ _ _ more sa);clearbody a;rewrite !rename_term_comp in a;exact a.
 - pose(a:=sc _ _ _ _ _ more sb);clearbody a;cbn[rename_term]in a;rewrite !rename_term_comp in a;exact a.
 - rewrite !rename_term_comp in ss;exact ss.
 - pose(a:=sc _ _ _ _ _ both prod);clearbody a;rewrite ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - exists(rn fg W),(rn fg X);split;[lift both mw model_rename|lift both sub fact_rename].
 - lift both models ArithmeticStandardChainSyntax.chain_rename.
 - pose proof(both _ path)as a;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in a;exact a.
Qed.
Theorem at_registered G p (s:nat->term) cod total l b j target
 (P:packet G(s 0)(s 1)cod total l b j)(hit:derives G(mark p s))
 (go:forall J f q h x y z,mv G J f->derives J(cfg q)->amt q=rn f(s 6)->
 derives J(Eq(rn f(s 3))(Add(rn f(s 0))(rn f(s 6))))->
 packet J(Add(rn f(s 0))(rn f(s 6)))(rn f(s 4))h x y z(rn f j)->
 derives J(off q(Succ(rn f(s 5)))(rn f(s 6))(rn f cod)h)->derives J(off q(rn f(s 5))(rn f(s 6))(rn f l)y)->
 derives J(off q(Succ(rn f(s 5)))(rn f(s 6))(rn f b)z)->derives J(rename_formula f target)):derives G target.
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p target);intros J f R Z Y U T m bank;pose(P1:=ren f p).
 pose proof(m _ hit)as src;rewrite ArithmeticDevelopedQueryPath.shift_ren in src.
 destruct bank as [_ _ mr mt bound_y bu _];pose(k:=and_right _ _ _ src).
 pose(row:=ArithmeticFusedOccurrenceCopyOffsetEdge.read J P1(rn f(s 5))(rn f(s 6))(rn f(s 1))(rn f(s 4))Y U bound_y bu mr mt(and_left _ _ _ (and_right _ _ _ k))).
 eapply(ArithmeticDevelopedInsertionModels.at_named J _ Y U(rn f(s 0))(rn f(s 5))(rn f(s 6))(rn f(s 1))(rn f cod)(rn f total)(rn f l)(rn f b)(rn f j)(rn f(s 4))_
 mr mt(and_left _ _ _ k)row(moved _ _ _ _ _ _ _ _ _ _ m P)).
 intros K g q h x y z more mq e sq ch dl db;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in e;repeat rewrite rename_term_comp in sq;repeat rewrite rename_term_comp in ch;repeat rewrite rename_term_comp in dl;repeat rewrite rename_term_comp in db.
 exact(go K _ q h x y z(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)mq e
 ((ArithmeticSourceStageSelection.compose _ _ _ _ _ m more) _ (and_left _ _ _ hit))sq ch dl db).
Qed.
End ArithmeticDevelopedInsertedArgument.
Print Assumptions ArithmeticDevelopedInsertedArgument.seed.
Print Assumptions ArithmeticDevelopedInsertedArgument.at_registered.
Print Assumptions ArithmeticDevelopedInsertedArgument.at_sweep.
