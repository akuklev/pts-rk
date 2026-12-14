(** Recover the caller classifier from the original application read and
    the read after its outer substitution. The prefix count is charged
    to the former script, independently of the size of the common chart. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedSourcePackets ArithmeticProjectedRawInput
 ArithmeticFusedPathDeclarationReadCut ArithmeticDevelopedClassifierPrefix ArithmeticSeededGreedyReadback ArithmeticFusedReadPrefix ArithmeticFusedInterchangePrice
 ArithmeticFusedCompressedRead ArithmeticFusedPricedInterchange ArithmeticFusedFixedStandardRead ArithmeticFusedPathDeclarationSquare ArithmeticFusedCopiedClassifierSquare
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticStandardChainSyntax ArithmeticStandardProgram.
Module ArithmeticFusedCopiedClassifierRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation diag:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation got:=ArithmeticFusedPricedInterchange.observed.
Local Abbreviation prefix:=ArithmeticSeededGreedyReadback.start. Local Abbreviation rows:=ArithmeticFusedReadPrefix.slots.
Local Abbreviation sub W R k u t x:=(fact R(Succ W)Substitute[k;u;t;x]).
Local Opaque iterate.

Definition bounds v n y d z h:=And(Le n(iterate 1451 v))(And(Le y(iterate 1451 v))
 (And(Le d(iterate 1451 v))(And(Le z(iterate 1451 v))(Le h(iterate 1500 v))))).
Lemma bounds_ren v n y d z h f:rename_formula f(bounds v n y d z h)=bounds(rn f v)(rn f n)(rn f y)(rn f d)(rn f z)(rn f h).
Proof. unfold bounds;cbn[rename_formula];rewrite !iterate_rename;reflexivity. Qed.

Lemma append G P p v n t j y d z h X (mp:derives G(conditions P))(start:derives G(prefix p n t j y))
 (finish:derives G(read P n y d z))(before:derives G(Le j h))(room:derives G(bounds v n y d z h))(go:got G v n t z X):derives G X.
Proof.
 eapply(ArithmeticFusedReadPrefix.from_read_counted G P p n t j y d z X mp finish start).
 intros J f i move cost pack. pose(s:=rows Zero Zero Zero Zero Zero(rn f n)(rn f y)i(rn f z)).
 pose proof(move _ room)as limits;rewrite bounds_ren in limits.
 eapply(go J f (ArithmeticFusedCompressedRead.chart s(rn f(p 0))(rn f t)(rn f j))(ArithmeticFusedInterchangePrice.cost(rn f n)(rn f y)i(rn f z)(rn f j))move).
 - eapply ArithmeticFusedInterchangePrice.counted;[field limits|field limits|eapply transitive;[exact cost|field limits]|field limits|eapply transitive;[exact(move _ before)|field limits]].
 - exact pack.
Qed.

Lemma carry G v n t z X J f (m:mv G J f)(go:got G v n t z X):got J(rn f v)(rn f n)(rn f t)(rn f z)(rename_formula f X).
Proof.
 intros K g B c more cost pack;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite rename_term_comp in cost;repeat rewrite rename_term_comp in pack;exact(go K _ B c(join _ _ _ _ _ m more)cost pack).
Qed.

Lemma at_scope G Q P W R n k u s h T total raw d z v X
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(depth:derives G(Le k n))(su:sc G n u)(st:sc G n total)
 (mr:derives G(model W R(Succ W)))(src:derives G(read Q(Succ n)s h T))(orig:derives G(sub W R k u s total))
 (image:derives G(sub(syntax_bound P)(syntax_table P)k u T raw))(target:derives G(read P n raw d z))
 (room:derives G(bounds v n raw d z h))(go:got G v n total z X):derives G X.
Proof.
 destruct st as [V [F [mm sc0]]].
 eapply(ArithmeticFusedPathDeclarationReadCut.named G Q n k u s h T W R(syntax_bound P)(syntax_table P)total raw X mq depth src su mr orig(original_model _ _ mp)image).
 intros J f A B C D L N H S i move models cost path.
 eapply(ArithmeticDevelopedClassifierPrefix.seed J(rn f V)(rn f F)A B C D L N H S(rn f n)(rn f total)i(rn f raw)_ ltac:(lift move mm model_rename) ltac:(lift move sc0 fact_rename)models path).
 intros K g p more start. pose(both:=join _ _ _ _ _ move more).
 pose(fg:=fun l=>g(f l)). rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in start.
 pose proof(more _ cost)as fee;cbn[rename_formula]in fee;rewrite rename_term_comp in fee.
 eapply(append K(rename_parameters fg P)p(rn fg v)(rn fg n)(rn fg total)(rn g i)(rn fg raw)(rn fg d)(rn fg z)(rn fg h)_
 ltac:(lift both mp conditions_rename)start ltac:(lift both target ArithmeticTypedSourcePackets.read_rename) fee ltac:(lift both room bounds_ren)).
 exact(carry _ _ _ _ _ _ _ _ both go).
Qed.

Theorem at_source G Q P W R n k u a B s ar br ur total h T raw d z v X
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(data:derives G(diag W R n k u a B s ar br ur total))
 (source:derives G(read Q(Succ n)s h T))(image:derives G(sub(syntax_bound P)(syntax_table P)k u T raw))(target:derives G(read P n raw d z))
 (room:derives G(bounds v n raw d z h))(go:got G v n total z X):derives G X.
Proof.
 eapply(ArithmeticFusedCopiedClassifierSquare.total_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ data).
 intros J f m st. pose proof(m _ data)as info;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in info.
 assert(su:sc J(rn f n)(rn f u))by(exists(rn f W),(rn f R);split;field info).
 eapply(at_scope J(rename_parameters f Q)(rename_parameters f P)(rn f W)(rn f R)(rn f n)(rn f k)(rn f u)(rn f s)(rn f h)(rn f T)(rn f total)(rn f raw)(rn f d)(rn f z)(rn f v)_);
 [lift m mq conditions_rename|lift m mp conditions_rename|field info|exact su|exact st|field info|lift m source ArithmeticTypedSourcePackets.read_rename|
 field info|lift m image fact_rename|lift m target ArithmeticTypedSourcePackets.read_rename|lift m room bounds_ren|exact(carry _ _ _ _ _ _ _ _ m go)].
Qed.
End ArithmeticFusedCopiedClassifierRead.
Print Assumptions ArithmeticFusedCopiedClassifierRead.at_source.
