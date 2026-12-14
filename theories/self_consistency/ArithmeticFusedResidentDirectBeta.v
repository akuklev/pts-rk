(** Close direct resident beta firings for sort and variable bodies, and
    exclude abstraction bodies, at the literal classifier of the source. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticNeutralClassifierReadback
 ArithmeticCapturedBinderRows ArithmeticFusedResidentBodyRules ArithmeticFusedResidentSortReturn ArithmeticFusedResidentProjection
 ArithmeticFusedPathDeclarationVariableChild ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedResidentStamp
 ArithmeticFusedHiddenSweepWindow ArithmeticSourceLocations ArithmeticFusedOperandBranches ArithmeticTypingRowDescent ArithmeticRankStampNodes
 ArithmeticCapturedInnerReadCases ArithmeticCallBounds ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticSourceModelWitnesses
 ArithmeticFusedOperandDigitBudget ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticFusedResidentDirectBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num M a i:=(fact(syntax_table M)(Succ(syntax_bound M))Natural[a;i]).
Local Abbreviation raw M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation room:=ArithmeticFusedPathDeclarationVariableChild.budget. Local Abbreviation data:=ArithmeticFusedResidentSortReturn.result.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation site:=ArithmeticFusedOperandScene.scene.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source.
Local Abbreviation stamp:=ArithmeticFusedResidentStamp.row. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Opaque iterate.

Inductive form:=SortBody|VariableBody|LambdaBody.
Definition term_at mode a b:=match mode with SortBody=>srt a|VariableBody=>var a|LambdaBody=>lam a b end.
Definition answer mode M n D a y c:=match mode with VariableBody=>Or(num M a Zero)(ty M n D y(srt c))|_=>ty M n D y(srt c)end.
Lemma answer_ren mode M n D a y c g:rename_formula g(answer mode M n D a y c)=answer mode(rename_parameters g M)(rn g n)(rn g D)(rn g a)(rn g y)(rn g c).
Proof. destruct mode;cbn[answer rename_formula];rewrite ?fact_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma term_ren mode a b g:rn g(term_at mode a b)=term_at mode(rn g a)(rn g b).
Proof. destruct mode;unfold term_at;first[apply ArithmeticArgumentPruning.unary_rename|apply ArithmeticBinaryConstructors.binary_rename]. Qed.

Lemma partial G mode M v L n D ar ann t ca av cb bv c x h y a b
 (mm:derives G(conditions M))(pay:derives G(room M L))(nn:derives G(Le n L))(dd:derives G(Le D L))(yy:derives G(Le y L))(cc:derives G(Le(srt c)L))
 (matched:derives G(data M v n D ar ann t ca av cb bv c))(subject:derives G(row M n Zero ar t x h y))(shape:derives G(Eq t(term_at mode a b))):
 derives G(answer mode M n D a y c).
Proof.
 pose(first:=ArithmeticNeutralClassifierReadback.close G _ _ _ _ n ar t y x h(and_left _ _ _ subject)(and_right _ _ _ subject)).
 eapply ArithmeticFusedResidentSortReturn.use;[exact matched|].
 intros J g B m cal rd;rewrite answer_ren.
 pose(M1:=rename_parameters g M). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite term_ren in sh.
 destruct mode.
 - exact(ArithmeticFusedResidentBodyRules.sort J M1(rn g L)(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g t)B(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g c)(rn g y)(rn g a)cfg
   ltac:(lift m pay ArithmeticFusedPathDeclarationVariableChild.budget_ren)(m _ nn)(m _ dd)(m _ yy)cal ltac:(lift m first ArithmeticFusedResidentSortReturn.receipt_ren)rd sh).
 - pose proof(m _ cc)as cap;cbn[rename_formula]in cap;rewrite ArithmeticArgumentPruning.unary_rename in cap.
   exact(ArithmeticFusedResidentBodyRules.variable J M1(rn g L)(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g t)B(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g c)(rn g x)(rn g h)(rn g y)(rn g a)
   cfg ltac:(lift m pay ArithmeticFusedPathDeclarationVariableChild.budget_ren)(m _ nn)(m _ dd)(m _ yy)cap cal ltac:(lift m subject ArithmeticCapturedBinderRows.row_ren)rd sh).
 - apply false_elim;exact(ArithmeticFusedResidentBodyRules.lambda J M1(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g t)B(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g c)(rn g a)(rn g b)cfg cal rd sh).
Qed.

Lemma priced G mode e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w name other (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (fnraw:derives G(raw M k u f fr))(argraw:derives G(raw M k u a ar))(edge:derives G(beta M n fr ar h y w))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))
 (shape:derives G(Eq(w 3)(term_at mode name other)))(script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):
 derives G(ty M n D y(srt c)).
Proof.
 pose(pair:=ArithmeticFusedResidentSortReturn.at_firing G e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w
 window rs loc fit seed normal src fnraw argraw edge bs).
 pose(actual:=and_right _ _ _ pair). pose(cal:=and_right _ _ _ (and_right _ _ _ actual)).
 pose(arg:=and_left _ _ _ (and_right _ _ _ src)). pose(old:=and_left _ _ _ (and_left _ _ _ arg)).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)qb)).
 pose(dd:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ loc)(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 old)(transitive _ _ _ _ qb(increasing 1150 G v)))).
 pose(formed:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))))).
 pose(cc:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 formed)qb).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(tail:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))).
 pose(choices:=partial G mode M v(iterate 1200 v)n D ar(w 2)(w 3)ca av cb bv c(w 4)(w 1)y name other mm
 (ArithmeticFusedPathDeclarationVariableChild.room _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.paid rs)(reflexive _ _))
 (transitive _ _ _ _ nn(increasing 1200 G v))dd(transitive _ _ _ _ value(height_monotone 652 1200 ltac:(lia)G v))
 (transitive _ _ _ _ cc(increasing 1200 G v))cal tail shape).
 destruct mode;[exact choices| |exact choices].
 pose(srcU:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ src)))).
 eapply or_elim;[exact choices| |apply here].
 match goal with |-derives (?H::?E) _=>pose(rs1:=ArithmeticFusedOperandBranches.under_resources _ H _ _ _ _ _ _ _ _ _ rs);
 pose(origin:=ArithmeticFusedResidentProjection.domain (H::E) Q K M n C D k u U(srt ca)ar(w 2)(w 3)ca av cb bv c name v
 (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs1))(ArithmeticFusedPathDeclarationProductRanks.compact rs1)(ArithmeticFusedPathDeclarationProductRanks.normal rs1)
 (under _ H _ srcU)(under _ H _ actual)(under _ H _ shape)(here E H))end.
 eapply(ArithmeticFusedResidentProjection.at_source _ Q K F T R budget v r j n k C D u a U c fr ar h y w name rs1);
 first[apply under;assumption|exact origin|apply here].
Qed.

Lemma beta_ren M n fr ar h y w g:rename_formula g(beta M n fr ar h y w)=beta(rename_parameters g M)(rn g n)(rn g fr)(rn g ar)(rn g h)(rn g y)(rr g w).
Proof. unfold beta,ArithmeticCapturedInnerReadCases.result;cbn[rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename,fact_rename,ArithmeticTypedSourcePackets.read_rename;reflexivity. Qed.
Local Ltac cost m v:=let z:=fresh in pose proof(m _ v)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Theorem at_firing G mode e mid stop grade v q K F T R budget r j n k C D u f a c U V ca av cb bv tr hc ha fr ar h y w name other (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q M F v r j))(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(normal:derives G(nf M(Succ n)(app f a)))(src:derives G(mix Q M j(Succ n)C f a(srt c)U V ca av cb bv tr hc ha))
 (fnraw:derives G(raw M k u f fr))(argraw:derives G(raw M k u a ar))(edge:derives G(beta M n fr ar h y w))
 (shape:derives G(Eq(w 3)(term_at mode name other)))(script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):
 derives G(ty M n D y(srt c)).
Proof.
 eapply(ArithmeticFusedOperandDigitBudget.choose G v _);intros J g P m mp cap bs bn.
 pose(old:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 pose(L:=rn g v).
 assert(lim:derives J(ArithmeticFusedPathDeclarationSquarePrice.bounds P(iterate 1150 L))).
 {apply and_intro;eapply transitive;[exact(and_left _ _ _ cap)|apply height_monotone;lia|exact(and_right _ _ _ cap)|apply height_monotone;lia]. }
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.Resources _ _ P _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready old)
 (ArithmeticFusedPathDeclarationProductRanks.incl old)(ArithmeticFusedPathDeclarationProductRanks.paid old)(ArithmeticFusedPathDeclarationProductRanks.qsize old)mp lim
 (ArithmeticFusedPathDeclarationProductRanks.normal old)(ArithmeticFusedPathDeclarationProductRanks.credit old)).
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ normal)as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf0.
 pose proof(m _ src)as src0;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren,ArithmeticArgumentPruning.unary_rename in src0.
 pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite term_ren in sh.
 exact(priced J mode(rr g e)(moved g mid)(moved g stop)(rn g grade)L(rr g q)P(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)(rn g j)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g a)(rn g c)(rn g U)(rn g V)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)(rn g fr)(rn g ar)(rn g h)(rn g y)(rr g w)(rn g name)(rn g other)
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window)rs1 ltac:(lift m prev ArithmeticFusedResidentStamp.row_ren)
 ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)(m _ fit)ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)nf0 src0
 ltac:(lift m fnraw fact_rename)ltac:(lift m argraw fact_rename)ltac:(lift m edge beta_ren)bs sh ltac:(cost m script)ltac:(cost m value)).
Qed.
End ArithmeticFusedResidentDirectBeta.
Print Assumptions ArithmeticFusedResidentDirectBeta.at_firing.
