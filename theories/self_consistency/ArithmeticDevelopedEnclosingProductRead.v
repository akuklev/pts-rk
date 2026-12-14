(** Recover the counted physical product and its two component scripts in
    the payer's own checker at the first enclosing application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses
 ArithmeticDevelopedEnclosingCodomain ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedSignedEnclosingReturn
 ArithmeticDevelopedPhysicalOperandTransport ArithmeticFusedFixedHeadRead ArithmeticFusedReturnedProductHead ArithmeticFusedCalleeReturnedScripts
 ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticHeadPathProgram
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticFusedFixedStandardRead ArithmeticTermTowerBounds
 ArithmeticRankedRedexProgram ArithmeticSubstitutionCrossModel ArithmeticLiftedPassAgreementEffects ArithmeticWorkerBodyParallelProgram ArithmeticNormalizedApplicationOrigin ArithmeticCapturedBinderRows
 ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticFusedHigherCalleeHistory
 ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticDevelopedRootProductSquare ArithmeticDevelopedNormalArgument ArithmeticFusedZeroHead ArithmeticLiftedPassFunctionality
 ArithmeticProjectedRawInput ArithmeticNeutralRawResult ArithmeticReadbackScopeBounds ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticTypedSourceProductGrade ArithmeticCallSyntax ArithmeticMaximumFunctionality ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticTypedSourceProductTyping ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax ArithmeticLiftedPassConstructors ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedEnclosingProductRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation fixed:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation paid:=ArithmeticDevelopedPhysicalOperandTransport.receipt.
Local Abbreviation packet:=ArithmeticFusedCalleeReturnedScripts.packet. Local Abbreviation fields:=ArithmeticFusedCalleeReturnedScripts.fields.
Local Abbreviation parts:=ArithmeticFusedHigherCalleeHistory.observed_components.
Local Abbreviation place:=ArithmeticDevelopedSignedEnclosingReturn.placement.
Local Abbreviation kept:=(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead).
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation standard:=ArithmeticStandardProgram.fact. Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation raw W R a C v:=(fact R(Succ W)Substitute[Zero;a;C;v]).
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

(** The original registered rule contains the two source grades, independently
    of which checker supplied the physical component scripts. *)
Lemma signed_fields G X Q n D fn z T o L H cnt d da db Z
 (M:=obs X)(mq:derives G(conditions Q))(mm:derives G(conditions M))
 (source:derives G(orig X n D fn z T o))(norm:derives G(ArithmeticHereditaryNormalSyntax.normal M n(pi(o 0)(o 1))))
 (data:derives G(fields Q n L H(o 0)(o 1)cnt d da db))
 (go:forall J f Y,mv G J f->derives J(conditions Y)->
  derives J(parts Y(rn f n)(rn f D)(rn f(o 9))(rn f L)(rn f H)(rn f(o 0))(rn f(o 1))
   (rn f da)(rn f db)(rn f(o 2))(rn f(o 3))(rn f(o 4))(rn f(o 5)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(i:=Succ(o 3));pose(j:=o 5).
 pose(left:=invoke Maximum[i;j;i]);pose(right:=invoke Maximum[i;j;j]).
 pose(cap:=ArithmeticFusedZeroSelection.sum[syntax_bound M;normal_bound M;syntax_bound Q;normal_bound Q;left;right]).
 eapply(ArithmeticSourceModelWitnesses.with_model G cap Z);intros J f R N T1 A more _ _ _ _ my.
 pose(Y:=ArithmeticTypedModelSyntax.instance(rn f cap)R N T1 A).
 assert(incl:forall P,derives G(conditions P)->derives G(Le(syntax_bound P)cap)->derives G(Le(normal_bound P)cap)->
   derives J(ArithmeticTypedSourceTransfer.includes(rename_parameters f P)Y)).
 { intros P cfg bs bn;apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift more cfg conditions_rename|
   apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ my)|apply and_intro]];
   eapply transitive;[exact(more _ bs)|apply ArithmeticTypedModelSyntax.syntax_cover|exact(more _ bn)|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose(im:=incl M mm ltac:(unfold cap;ArithmeticFusedZeroSelection.pick)ltac:(unfold cap;ArithmeticFusedZeroSelection.pick)).
 pose(iq:=incl Q mq ltac:(unfold cap;ArithmeticFusedZeroSelection.pick)ltac:(unfold cap;ArithmeticFusedZeroSelection.pick)).
 pose(ren_data:=ltac:(lift more data ArithmeticFusedCalleeReturnedScripts.fields_ren):
   derives J(fields(rename_parameters f Q)(rn f n)(rn f L)(rn f H)(rn f(o 0))(rn f(o 1))(rn f cnt)(rn f d)(rn f da)(rn f db))).
 pose proof(more _ source)as ren_src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in ren_src.
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ ren_src).
 pose(kids:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mm norm).
 assert(nA:derives G(ArithmeticHereditaryNormalSyntax.normal M n(o 0)))by exact(and_left _ _ _ kids).
 pose proof(more _ nA)as na;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in na.
 assert(nB:derives G(ArithmeticHereditaryNormalSyntax.normal M(Succ n)(o 1)))by exact(and_right _ _ _ kids).
 pose proof(more _ nB)as nb;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nb.
 pose(stamp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ren_src))).
 assert(mx:derives J(fact(syntax_table Y)(Succ(syntax_bound Y))Maximum[Succ(rn f(o 3));rn f(o 5);rn f(o 9)])).
 { pose(sl:=ltac:(unfold cap;ArithmeticFusedZeroSelection.pick):derives G(Le left cap)).
   pose(sr:=ltac:(unfold cap;ArithmeticFusedZeroSelection.pick):derives G(Le right cap)).
   pose(lc:=transitive _ _ _ _ (more _ sl)(ArithmeticTypedModelSyntax.syntax_cover J(rn f cap))).
   pose(rc:=transitive _ _ _ _ (more _ sr)(ArithmeticTypedModelSyntax.syntax_cover J(rn f cap))).
   unfold left,i,j in lc;cbn[rename_formula]in lc;rewrite ArithmeticCallSyntax.invoke_rename in lc.
   unfold right,i,j in rc;cbn[rename_formula]in rc;rewrite ArithmeticCallSyntax.invoke_rename in rc.
   eapply or_elim;[exact(and_right _ _ _ (and_right _ _ _ stamp))| |].
   - eapply ArithmeticFactTransport.transport;[|eapply(ArithmeticTypedSourceProductGrade.maximum _ false);[apply under;exact(original_model _ _ my)| |apply under;exact lc]].
     + repeat first[split|apply eq_reflexivity|apply symmetry;apply here|exact tt].
     + eapply ArithmeticOrderDeductions.right_equality;[apply here|apply under;field(and_right _ _ _ stamp)].
   - eapply ArithmeticFactTransport.transport;[|eapply(ArithmeticTypedSourceProductGrade.maximum _ true);[apply under;exact(original_model _ _ my)| |apply under;exact rc]].
     + repeat first[split|apply eq_reflexivity|apply symmetry;apply here|exact tt].
     + eapply ArithmeticOrderDeductions.right_equality;[apply here|apply under;field stamp]. }
 eapply(go J f Y more my).
 unfold parts;apply and_intro;[eapply ArithmeticTypedSourceTransfer.auxiliary;[exact iq|field ren_data]|apply and_intro].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact iq|field ren_data].
 - unfold ArithmeticTypedSourceProductTyping.components.
   do 6 (apply and_intro;[shelve|]);shelve. Unshelve.
   + exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [rn f(o 2);rn f(o 3)] im ltac:(field rule)).
   + exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [rn f(o 4);rn f(o 5)] im ltac:(field rule)).
   + exact mx.
   + exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ im na).
   + exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ im nb).
   + exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing [rn f n;rn f D;rn f(o 0);unary TSort(rn f(o 2))] im ltac:(field rule)).
   + exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing [Succ(rn f n);binary GExtend(rn f D)(rn f(o 0));rn f(o 1);unary TSort(rn f(o 4))] im ltac:(field rule)).
Qed.

Definition deliver G Q n D raw0 a b ca i cb j grade d Z:=forall J f W N P S0 R T H Std L B ct l r da db,
 mv G J f->derives J(chain W N P S0 R T H Std)->
 derives J(hp P H(rn f n)(rn f raw0)ct(pi L B))->
 derives J(Le(Add ct(Add l r))(rn f d))->derives J(standard S0 Std(rn f n)L l(rn f a))->
 derives J(standard S0 Std(Succ(rn f n))B r(rn f b))->
 derives J(fields(rename_parameters f Q)(rn f n)L B(rn f a)(rn f b)ct(rn f d)da db)->
 forall K g Y,mv J K g->derives K(conditions Y)->
 derives K(parts Y(rn g(rn f n))(rn g(rn f D))(rn g(rn f grade))(rn g L)(rn g B)(rn g(rn f a))(rn g(rn f b))
  (rn g da)(rn g db)(rn g(rn f ca))(rn g(rn f i))(rn g(rn f cb))(rn g(rn f j)))->
 derives K(rename_formula g(rename_formula f Z)).

Lemma open_fields G Q n L B a b ct d Z (p:derives G(packet Q n L B a b ct d))
 (go:forall J f da db,mv G J f->derives J(fields(rename_parameters f Q)(rn f n)(rn f L)(rn f B)
  (rn f a)(rn f b)(rn f ct)(rn f d)da db)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 d);[|exact p];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?K) _=>eapply(go _ (fun i:nat=>2+i)(Var 1)(Var 0));
 [apply ArithmeticSourceModelWitnesses.under_block|exact(here K A)]end.
Qed.

(** Work from one concrete physical classifier read. The caller's own typing
    identifies its registered product. The path, standard costs, bounded
    component reads in Q and original numerical grades are all outputs. *)
Theorem at_read G X Q n D fn z sibling C T r o phys d Z
 (M:=obs X)(mm:derives G(conditions M))(mq:derives G(conditions Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (physical:derives G(read Q n phys d C))
 (go:deliver G Q n D phys(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 9)d Z):derives G Z.
Proof.
 pose(reg:=ArithmeticDevelopedEnclosingCodomain.nested_row G X n D fn z sibling C T r o mm inner outer).
 pose(eq:=and_left _ _ _ reg).
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 assert(norm:derives G(ArithmeticHereditaryNormalSyntax.normal M n(pi(o 0)(o 1)))).
 { eapply ArithmeticFactTransport.transport;[|exact(ltac:(field rule):derives G(ArithmeticHereditaryNormalSyntax.normal M n C))];eqs. }
 assert(rd:derives G(read Q n phys d(pi(o 0)(o 1))))by(eapply ArithmeticFactTransport.transport;[|exact physical];eqs).
 eapply(ArithmeticFusedReturnedProductHead.from_read G Q n phys d(o 0)(o 1)Z mq rd).
 intros J f W N P S0 R T1 H Std L B ct l b more tr bill path le re pk.
 eapply(open_fields J(rename_parameters f Q)(rn f n)L B(rn f(o 0))(rn f(o 1))ct(rn f d)(rename_formula f Z)pk).
 intros K g da db ext data.
 pose(fg:=fun i=>g(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more ext).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(ext _ tr)as tr1;rewrite ArithmeticStandardChainSyntax.chain_rename in tr1.
 pose proof(ext _ path)as path1;rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in path1.
 pose proof(ext _ bill)as bill1;cbn[rename_formula rename_term]in bill1;rewrite !rename_term_comp in bill1.
 pose proof(ext _ le)as le1;rewrite ArithmeticStandardProgram.fact_rename,!rename_term_comp in le1.
 pose proof(ext _ re)as re1;rewrite ArithmeticStandardProgram.fact_rename in re1;cbn[rename_term]in re1;rewrite !rename_term_comp in re1.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in data.
 pose proof(both _ outer)as parent;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in parent.
 pose proof(both _ norm)as nf1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf1.
 eapply(signed_fields K(ArithmeticSelectedStampWitness.ren fg X)(rename_parameters fg Q)(rn fg n)(rn fg D)(app(rn fg fn)(rn fg z))
  (rn fg sibling)(rn fg T)(fun i=>rn fg(o i))(rn g L)(rn g B)(rn g ct)(rn fg d)da db(rename_formula fg Z)
  ltac:(lift both mq conditions_rename)ltac:(lift both mm conditions_rename)parent nf1 data).
 exact(go K fg(rn g W)(rn g N)(rn g P)(rn g S0)(rn g R)(rn g T1)(rn g H)(rn g Std)(rn g L)(rn g B)(rn g ct)(rn g l)(rn g b)
   da db both tr1 path1 bill1 le1 re1 data).
Qed.

Definition bounded G Q n D (o:nat->term) phys lim Z:=forall J f d,mv G J f->derives J(Le d(rn f lim))->
 deliver J(rename_parameters f Q)(rn f n)(rn f D)(rn f phys)(rn f(o 0))(rn f(o 1))(rn f(o 2))(rn f(o 3))
 (rn f(o 4))(rn f(o 5))(rn f(o 9))d(rename_formula f Z).

Theorem at_charge G X Q n D fn z sibling C T r o phys lim Z
 (mm:derives G(conditions(obs X)))(mq:derives G(conditions Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (charge:derives G(fixed Q lim n phys C))(go:bounded G Q n D o phys lim Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G Q lim n phys C Z charge).
 intros J f d more fee rd.
 pose proof(more _ outer)as parent;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in parent.
 eapply(at_read J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f Q)(rn f n)(rn f D)(rn f fn)(rn f z)
   (rn f sibling)(rn f C)(rn f T)(fun i=>rn f(r i))(fun i=>rn f(o i))(rn f phys)d(rename_formula f Z)
   ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)
   parent rd(go J f d more fee)).
Qed.

(** The registered normal sibling's actual sweep fixes its term. This is
    enough to identify the raw substitution when the codomain is literal. *)
Lemma sibling_value G X q n D fn z T r out label
 (mm:derives G(conditions(obs X)))(src:derives G(orig X n D fn z T r))(ok:derives G(valid q))
 (seen:derives G(ArithmeticLiftedPassConstructors.seen q n z(r 12)out label)):derives G(Eq z out).
Proof.
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ src).
 pose(nz:=ArithmeticFusedZeroHead.second G(obs X)ArithmeticBinaryConstructors.AppNode n fn z mm(and_left _ _ _ (and_left _ _ _ src))).
 eapply(ArithmeticDevelopedRootProductSquare.with_scopes G(obs X)_ mm);intros J f more take.
 pose proof(more _ ok)as tab;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in tab.
 eapply(ArithmeticDevelopedNormalArgument.swept J(rename_parameters f(obs X))(ArithmeticSuperdevelopmentSubstitutionInduction.ren f q)
  (rn f n)(rn f z)(rn f(r 12))(rn f out)(rn f label)).
 - lift more mm conditions_rename.
 - exact(and_left _ _ _ tab).
 - exact(and_left _ _ _ (and_right _ _ _ tab)).
 - lift more seen ArithmeticLiftedPassFunctionality.seen_ren.
 - apply(take n D z(r 0));field rule.
 - lift more nz ArithmeticHereditaryNormalSyntax.normal_rename.
Qed.

Theorem at_original G X q v n D child mark z phys mark1 whole mark2 fn sibling C T r o Z
 (M:=obs X)(mm:derives G(conditions M))(ok:derives G(valid q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)
 (go:derives G(raw(syntax_bound M)(syntax_table M)(v 8)(r 1)(r 6))->
  deliver G M n D(r 6)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 9)(r 7)Z):derives G Z.
Proof.
 pose(same:=sibling_value G X q n D fn z C r(v 8)(v 10)mm inner ok
   (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 assert(sub:derives G(raw(syntax_bound M)(syntax_table M)z(r 1)(r 6)))by(field rule).
 assert(run:derives G(raw(syntax_bound M)(syntax_table M)(v 8)(r 1)(r 6)))by(eapply ArithmeticFactTransport.transport;[|exact sub];eqs).
 exact(at_read G X M n D fn z sibling C T r o(r 6)(r 7)Z mm mm inner outer ltac:(field rule)(go run)).
Qed.

(** For a changing codomain the physical step only needs its actual
    substitution. The two registered rows buy its read and product path. *)
Theorem at_substitution G X Q q v n D child mark z phys mark1 whole mark2 fn sibling C T r o
 W R H db value cap Z (M:=obs X)
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(ok:derives G(valid q))
 (size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds M(it 1150 cap)))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius cap Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)
 (cod:derives G(read M(Succ n)H db(r 1)))(mr:derives G(model W R(Succ W)))(sub:derives G(raw W R(v 8)H value))
 (go:bounded G Q n D o value(it 2202 cap)Z):derives G Z.
Proof.
 pose(arg:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D fn z C r(v 8)(v 10)mm inner ok
   (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 assert(row:derives G(ArithmeticCapturedBinderRows.row M n Zero z(r 1)(r 6)(r 7)C))by(apply and_intro;field rule).
 pose(rc:=ArithmeticDevelopedPhysicalOperandTransport.component G M M Q W R cap n(v 8)z(r 8)H(r 1)db value(r 6)(r 7)C mm mm mq size
   (transitive _ _ _ _ (and_right _ _ _ size)(ArithmeticTermTowerBounds.height_monotone 1150 1451 ltac:(lia) G cap))room arg cod mr sub row).
 exact(at_charge G X Q n D fn z sibling C T r o value(it 2202 cap)Z mm mq inner outer(and_right _ _ _ rc)go).
Qed.
(** An independently paid lower classifier may give its endpoint a different
    name. Identify it by the two substitutions and the registered inner row. *)
Theorem at_lower G X P Q n D fn z sibling C T r o a H phys V h db cap Z
 (M:=obs X)(mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (arg:derives G(read P n a h z))(cod:derives G(read P(Succ n)H db(r 1)))
 (charge:derives G(paid Q cap n a H phys V))
 (go:bounded G Q n D o phys(it 2202 cap)Z):derives G Z.
Proof.
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 assert(bank:derives G(ArithmeticCapturedBinderRows.row M n Zero z(r 1)(r 6)(r 7)C))by(apply and_intro;field rule).
 pose(eq:=ArithmeticDevelopedEnclosingCodomain.at_rows G P M Q n a z h H(r 1)db phys(r 6)(r 7)C V cap mp mm mq arg cod bank charge).
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G Q(it 2202 cap)n phys V Z(and_right _ _ _ charge)).
 intros J f d more bill rd.
 assert(read1:derives J(read(rename_parameters f Q)(rn f n)(rn f phys)d(rn f C))).
 { pose(e:=more _ eq);cbn[rename_formula]in e;eapply ArithmeticFactTransport.transport;[|exact rd];eqs. }
 pose proof(more _ outer)as parent;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in parent.
 exact(at_read J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f Q)(rn f n)(rn f D)(rn f fn)(rn f z)
   (rn f sibling)(rn f C)(rn f T)(fun i=>rn f(r i))(fun i=>rn f(o i))(rn f phys)d(rename_formula f Z)
   ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)
   parent read1(go J f d more bill)).
Qed.
Lemma project G P n x z t h dx c X (M:derives G (conditions P))(B:derives G (read P (Succ n) t h c))(A:derives G (read P n x dx z))
 (go:forall J g y,mv G J g->ArithmeticProjectedRawInput.value J (rn g (normal_bound P))(rn g n) Zero (rn g x)(rn g t) y->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticProjectedRawInput.fresh G (ArithmeticReadbackScopeBounds.limit (syntax_bound P)(normal_bound P)));intros J g R mv mr;rewrite ArithmeticReadbackScopeBounds.limit_rename in mr.
 pose proof (mv _ M) as m;rewrite conditions_rename in m;pose proof (mv _ B) as b;rewrite ArithmeticTypedSourcePackets.read_rename in b;pose proof (mv _ A) as a;rewrite ArithmeticTypedSourcePackets.read_rename in a.
 eapply (ArithmeticProjectedRawInput.observe J (rn g (normal_bound P))(rn g n) Zero (rn g x)(rn g t));[eapply ArithmeticNeutralRawResult.read_scoped;[exact m|exact mr|apply reflexive|exact a]|eapply ArithmeticNeutralRawResult.read_scoped;[exact m|exact mr|apply reflexive|exact b]|apply zero| | | |].
 - exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 a).
 - exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 a).
 - exact (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 b).
 - intros K f y mk val;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite ArithmeticEquality.rename_term_comp in val;exact (go _ _ y (ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mk) val).
Qed.
(** ReadN supplies both input scopes, even when the sibling changes on the
    way to its registered endpoint. Build and price the physical substitution
    once. Retain its raw value, scope and source bound for the next frame. *)
Theorem at_components G X P Q n D fn z sibling C T r o a H h db cap Z
 (M:=obs X)(mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds P(it 1150 cap)))
 (suffix:derives G(Le(normal_bound M)(it 1451 cap)))(room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius cap Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (arg:derives G(read P n a h z))(cod:derives G(read P(Succ n)H db(r 1)))
 (go:forall J f value,mv G J f->ArithmeticProjectedRawInput.value J(rn f(normal_bound P))(rn f n)Zero(rn f a)(rn f H)value->
  derives J(fixed(rename_parameters f Q)(it 2202(rn f cap))(rn f n)value(rn f C))->
  bounded J(rename_parameters f Q)(rn f n)(rn f D)(fun i=>rn f(o i))value(it 2202(rn f cap))(rename_formula f Z)):derives G Z.
Proof.
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ inner).
 assert(bank:derives G(ArithmeticCapturedBinderRows.row M n Zero z(r 1)(r 6)(r 7)C))by(apply and_intro;field rule).
 eapply(project G P n a z H db h(r 1)Z mp cod arg);intros J f value more val.
 pose proof(more _ size)as fit;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in fit.
 pose proof(more _ suffix)as lim;cbn[rename_formula]in lim;rewrite ArithmeticTermTowerBounds.iterate_rename in lim.
 destruct val as [table model0 sub scope bound0].
 pose(value0:=ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ table model0 sub scope bound0).
 pose(rc:=ArithmeticDevelopedPhysicalOperandTransport.component J(rename_parameters f P)(rename_parameters f M)(rename_parameters f Q)
   _ table(rn f cap)(rn f n)(rn f a)(rn f z)(rn f h)(rn f H)(rn f(r 1))(rn f db)value(rn f(r 6))(rn f(r 7))(rn f C)
   ltac:(lift more mp conditions_rename)ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)
   fit lim ltac:(lift more room ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
   ltac:(lift more arg ArithmeticTypedSourcePackets.read_rename)ltac:(lift more cod ArithmeticTypedSourcePackets.read_rename)
   model0 sub ltac:(lift more bank ArithmeticCapturedBinderRows.row_ren)).
 pose proof(more _ outer)as parent;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in parent.
 eapply(at_charge J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f Q)(rn f n)(rn f D)(rn f fn)(rn f z)(rn f sibling)
  (rn f C)(rn f T)(fun i=>rn f(r i))(fun i=>rn f(o i))value(it 2202(rn f cap))(rename_formula f Z)
  ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)
  parent(and_right _ _ _ rc)(go J f value more value0(and_right _ _ _ rc))).
Qed.

Theorem at_stored G X Q q v n D child mark z phys mark1 whole mark2 fn sibling C T r o H db cap Z
 (M:=obs X)(mm:derives G(conditions M))(mq:derives G(conditions Q))(ok:derives G(valid q))
 (size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds M(it 1150 cap)))(room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius cap Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)(cod:derives G(read M(Succ n)H db(r 1)))
 (go:forall J f value,mv G J f->ArithmeticProjectedRawInput.value J(rn f(normal_bound M))(rn f n)Zero(rn f(v 8))(rn f H)value->
  derives J(fixed(rename_parameters f Q)(it 2202(rn f cap))(rn f n)value(rn f C))->
  bounded J(rename_parameters f Q)(rn f n)(rn f D)(fun i=>rn f(o i))value(it 2202(rn f cap))(rename_formula f Z)):derives G Z.
Proof.
 pose(arg:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D fn z C r(v 8)(v 10)mm inner ok
   (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 exact(at_components G X M Q n D fn z sibling C T r o(v 8)H(r 8)db cap Z mm mm mq size
   (transitive _ _ _ _ (and_right _ _ _ size)(ArithmeticTermTowerBounds.height_monotone 1150 1451 ltac:(lia) G cap))room inner outer arg cod go).
Qed.
Definition reader M K:=ArithmeticFusedZeroSelection.sum[syntax_bound M;normal_bound M;syntax_bound K;normal_bound K].
Definition budget M K:=ArithmeticFusedZeroSelection.sum[ArithmeticTypedModelSyntax.syntax_limit(reader M K);
 ArithmeticTypedModelSyntax.normal_limit(reader M K);normal_bound M].

(** The right read delivered at the preceding terminal can remain in its
    paying checker. Build a common input checker and transport the two
    actual reads there. Only the next destination's numeric radius is needed. *)
Definition step G Q n D a H C (o:nat->term) cap Z:=forall J f P,mv G J f->derives J(conditions P)->
  forall L g value,mv J L g->ArithmeticProjectedRawInput.value L(rn g(normal_bound P))(rn g(rn f n))Zero(rn g(rn f a))(rn g(rn f H))value->
  derives L(fixed(rename_parameters g(rename_parameters f Q))(it 2202(rn g(rn f cap)))(rn g(rn f n))value(rn g(rn f C)))->
  bounded L(rename_parameters g(rename_parameters f Q))(rn g(rn f n))(rn g(rn f D))(fun i=>rn g(rn f(o i)))value
   (it 2202(rn g(rn f cap)))(rename_formula g(rename_formula f Z)).

Lemma at_arguments G X K Q n D a z fn sibling C T r o H db Z
 (M:=obs X)(cap:=budget M K)
 (mm:derives G(conditions M))(mk:derives G(conditions K))(mq:derives G(conditions Q))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius cap Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (arg:derives G(read M n a(r 8)z))(cod:derives G(read K(Succ n)H db(r 1)))
 (go:step G Q n D a H C o cap Z):derives G Z.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(reader M K)Z);intros J f R N T1 A more _ _ _ _ mp.
 pose(P:=ArithmeticTypedModelSyntax.instance(rn f(reader M K))R N T1 A).
 assert(incl:forall U,derives G(conditions U)->derives G(Le(syntax_bound U)(reader M K))->derives G(Le(normal_bound U)(reader M K))->
    derives J(ArithmeticTypedSourceTransfer.includes(rename_parameters f U)P)).
 { intros U mu su nu;apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift more mu conditions_rename|apply and_intro;
   [exact(ArithmeticTypedSourceTransfer.joint _ _ mp)|apply and_intro]];eapply transitive;
   [exact(more _ su)|apply ArithmeticTypedModelSyntax.syntax_cover|exact(more _ nu)|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose(im:=incl M mm ltac:(unfold reader;ArithmeticFusedZeroSelection.pick)ltac:(unfold reader;ArithmeticFusedZeroSelection.pick)).
 pose(ik:=incl K mk ltac:(unfold reader;ArithmeticFusedZeroSelection.pick)ltac:(unfold reader;ArithmeticFusedZeroSelection.pick)).
 pose proof(more _ arg)as a0;rewrite ArithmeticTypedSourcePackets.read_rename in a0.
 pose(ar:=ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ im a0).
 pose proof(more _ cod)as c0;rewrite ArithmeticTypedSourcePackets.read_rename in c0.
 pose(cr:=ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ ik c0).
 assert(sz:derives J(ArithmeticFusedPathDeclarationSquarePrice.bounds P(it 1150(rn f cap)))).
 { apply and_intro;eapply transitive;[|apply ArithmeticTermTowerBounds.increasing| |apply ArithmeticTermTowerBounds.increasing].
   - pose(h:=ltac:(unfold cap,budget;ArithmeticFusedZeroSelection.pick):derives G(Le(ArithmeticTypedModelSyntax.syntax_limit(reader M K))cap)).
     pose proof(more _ h)as h1;cbn[rename_formula]in h1;rewrite ArithmeticTypedModelSyntax.syntax_limit_rename in h1;exact h1.
   - pose(h:=ltac:(unfold cap,budget;ArithmeticFusedZeroSelection.pick):derives G(Le(ArithmeticTypedModelSyntax.normal_limit(reader M K))cap)).
     pose proof(more _ h)as h1;cbn[rename_formula]in h1;rewrite ArithmeticTypedModelSyntax.normal_limit_rename in h1;exact h1. }
 assert(suffix:derives J(Le(rn f(normal_bound M))(it 1451(rn f cap)))).
 { eapply transitive;[|apply ArithmeticTermTowerBounds.increasing];pose(h:=ltac:(unfold cap,budget;ArithmeticFusedZeroSelection.pick):derives G(Le(normal_bound M)cap));exact(more _ h). }
 pose proof(more _ outer)as parent;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in parent.
 exact(at_components J(ArithmeticSelectedStampWitness.ren f X)P(rename_parameters f Q)(rn f n)(rn f D)(rn f fn)(rn f z)(rn f sibling)
   (rn f C)(rn f T)(fun i=>rn f(r i))(fun i=>rn f(o i))(rn f a)(rn f H)(rn f(r 8))(rn f db)(rn f cap)(rename_formula f Z)
   ltac:(lift more mm conditions_rename)mp ltac:(lift more mq conditions_rename)sz suffix ltac:(lift more room ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
   ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)parent ar cr(go J f P more mp)).
Qed.

Theorem at_next G X K Q q v n D child mark z phys mark1 whole mark2 fn sibling C T r o H db Z
 (M:=obs X)(cap:=budget M K)
 (mm:derives G(conditions M))(mk:derives G(conditions K))(mq:derives G(conditions Q))(ok:derives G(valid q))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius cap Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)(cod:derives G(read K(Succ n)H db(r 1)))
 (go:step G Q n D(v 8)H C o cap Z):derives G Z.
Proof.
 pose(arg:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D fn z C r(v 8)(v 10)mm inner ok
   (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 exact(at_arguments G X K Q n D(v 8)z fn sibling C T r o H db Z mm mk mq room inner outer arg cod go).
Qed.
Lemma budget_ren M K f:rn f(budget M K)=budget(rename_parameters f M)(rename_parameters f K).
Proof. unfold budget;cbn[ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticTypedModelSyntax.syntax_limit_rename,
 ArithmeticTypedModelSyntax.normal_limit_rename;reflexivity. Qed.

Definition after_fields G K Q n D a L H A B cnt d C o cap Z:=forall J f dl dr,mv G J f->
 derives J(fields(rename_parameters f K)(rn f n)(rn f L)(rn f H)(rn f A)(rn f B)(rn f cnt)(rn f d)dl dr)->
 step J(rename_parameters f Q)(rn f n)(rn f D)(rn f a)(rn f H)(rn f C)(fun i=>rn f(o i))(rn f cap)(rename_formula f Z).

Lemma spend_fields G X K Q n D a fn z sibling C T r o L H cnt d Z
 (M:=obs X)(cap:=budget M K)(mm:derives G(conditions M))(mk:derives G(conditions K))(mq:derives G(conditions Q))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius cap Q))
 (inner:derives G(orig X n D fn z C r))(outer:derives G(orig X n D(app fn z)sibling T o))
 (arg:derives G(read M n a(r 8)z))(pk:derives G(packet K n L H(r 0)(r 1)cnt d))
 (go:after_fields G K Q n D a L H(r 0)(r 1)cnt d C o cap Z):derives G Z.
Proof.
 eapply(open_fields G K n L H(r 0)(r 1)cnt d Z pk);intros J f dl dr more fs.
 pose proof(more _ outer)as app1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in app1.
 pose proof(more _ room)as fit;unfold cap in fit;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren,budget_ren in fit.
 pose(next:=go J f dl dr more fs);unfold cap in next;rewrite budget_ren in next.
 exact(at_arguments J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f K)(rename_parameters f Q)(rn f n)(rn f D)
  (rn f a)(rn f z)(rn f fn)(rn f sibling)(rn f C)(rn f T)(fun i=>rn f(r i))(fun i=>rn f(o i))(rn f H)dr(rename_formula f Z)
  ltac:(lift more mm conditions_rename)ltac:(lift more mk conditions_rename)ltac:(lift more mq conditions_rename)fit
  ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)app1 ltac:(lift more arg ArithmeticTypedSourcePackets.read_rename)ltac:(field fs)next).
Qed.

(** Start with the preceding classifier's own read at its registered result.
    Consume the actual product head which the stored suffix uses. The right
    subscript is strictly earlier than that read and pays the next frame. *)
Theorem at_pair G X K Q q v n D child mark z phys mark1 whole mark2 fn x B C sibling T s r o
 W R N A P Hp prev d cnt L H Z (M:=obs X)(cap:=budget M K)
 (mm:derives G(conditions M))(mk:derives G(conditions K))(mq:derives G(conditions Q))(ok:derives G(valid q))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius cap Q))
 (first:derives G(orig X n D fn x B s))(middle:derives G(orig X n D(app fn x)z C r))
 (outer:derives G(orig X n D(app(app fn x)z)sibling T o))
 (actual:place G q kept v n child mark z(r 12)phys mark1 whole mark2)
 (mr:derives G(model W R(Succ W)))(mn:derives G(ArithmeticNormalizedFacts.model N R(Succ W)A(Succ N)))
 (mh:derives G(ArithmeticHeadPathProgram.model P A(Succ N)Hp))
 (path:derives G(hp P Hp n prev cnt(pi L H)))(rd:derives G(read K n prev d B))
 (go:after_fields G K Q n D(v 8)L H(r 0)(r 1)cnt d C o cap Z):derives G Z.
Proof.
 pose(eq:=and_left _ _ _ (ArithmeticDevelopedEnclosingCodomain.nested_row G X n D fn x z B C s r mm first middle)).
 assert(prev_read:derives G(read K n prev d(pi(r 0)(r 1))))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 pose(child_reads:=ArithmeticFusedFixedHeadRead.at_path G K W R N A P Hp n prev cnt L H d(r 0)(r 1)mk mr mn mh path prev_read).
 pose(arg:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z C r(v 8)(v 10)mm middle ok
   (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ actual)).
 exact(spend_fields G X K Q n D(v 8)(app fn x)z sibling C T r o L H cnt d Z mm mk mq room middle outer arg child_reads go).
Qed.
(** Two adjacent stored applications with a literal first codomain. Recover
    the preceding read at the named physical substitution, using the original
    script. Expose its product and spend its right subscript at the next
    stored sibling. The first frame's actual output term and mark are the
    second frame's physical operator. *)
Theorem at_first G X Q q0 v0 q v n D t0 m0 x in0 mi0 out0 mo0 k z whole mark2 fn B C sibling T s r o
 W R prev Z (M:=obs X)(cap:=budget M M)
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(ok0:derives G(valid q0))(ok:derives G(valid q))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius cap Q))
 (first:derives G(orig X n D fn x B s))(middle:derives G(orig X n D(app fn x)z C r))
 (outer:derives G(orig X n D(app(app fn x)z)sibling T o))
 (earlier:place G q0 kept v0 n t0 m0 x(s 12)in0 mi0 out0 mo0)
 (later:place G q kept v n(app t0 x)(ArithmeticRankedRedexProgram.app_stamp k m0(s 12))z(r 12)out0 mo0 whole mark2)
 (mr:derives G(model W R(Succ W)))(raw0:derives G(raw W R(v0 8)(s 1)prev))
 (go:forall J f W1 N1 P1 S1 R1 T1 H1 Std L H ct l b,mv G J f->derives J(chain W1 N1 P1 S1 R1 T1 H1 Std)->
  derives J(hp P1 H1(rn f n)(rn f prev)ct(pi L H))->derives J(Le(Add ct(Add l b))(rn f(s 7)))->
  derives J(standard S1 Std(rn f n)L l(rn f(r 0)))->derives J(standard S1 Std(Succ(rn f n))H b(rn f(r 1)))->
  after_fields J(rename_parameters f M)(rename_parameters f Q)(rn f n)(rn f D)(rn f(v 8))L H(rn f(r 0))(rn f(r 1))
    ct(rn f(s 7))(rn f C)(fun i=>rn f(o i))(rn f cap)(rename_formula f Z)):derives G Z.
Proof.
 pose(fixed_arg:=sibling_value G X q0 n D fn x B s(v0 8)(v0 10)mm first ok0
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ earlier)).
 pose(rule:=ArithmeticDevelopedEnclosingPayment.registered_rule _ _ _ _ _ _ _ _ first).
 assert(sub:derives G(raw(syntax_bound M)(syntax_table M)x(s 1)(s 6)))by(field rule).
 assert(stored:derives G(raw(syntax_bound M)(syntax_table M)(v0 8)(s 1)(s 6)))by(eapply ArithmeticFactTransport.transport;[|exact sub];eqs).
 pose(value:=ArithmeticSubstitutionCrossModel.unique G _ _ W R Zero(v0 8)(s 1)(s 6)prev(original_model _ _ mm)mr stored raw0).
 pose(pair:=ArithmeticDevelopedEnclosingCodomain.nested_row G X n D fn x z B C s r mm first middle).
 pose(refread:=and_right _ _ _ (and_right _ _ _ pair)).
 assert(rd:derives G(read M n prev(s 7)(pi(r 0)(r 1))))by(eapply ArithmeticFactTransport.transport;[|exact refread];eqs).
 pose(arg:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z C r(v 8)(v 10)mm middle ok
   (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ later)).
 eapply(ArithmeticFusedReturnedProductHead.from_read G M n prev(s 7)(r 0)(r 1)Z mm rd).
 intros J f W1 N1 P1 S1 R1 T1 H1 Std L H ct l b more tr bill path left right pk.
 pose proof(more _ middle)as app0;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in app0.
 pose proof(more _ outer)as app1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,!ArithmeticBinaryConstructors.binary_rename in app1.
 pose proof(more _ room)as fit;unfold cap in fit;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren,budget_ren in fit.
 pose(next:=go J f W1 N1 P1 S1 R1 T1 H1 Std L H ct l b more tr path bill left right).
 unfold cap in next;rewrite budget_ren in next.
 exact(spend_fields J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f M)(rename_parameters f Q)(rn f n)(rn f D)(rn f(v 8))
  (app(rn f fn)(rn f x))(rn f z)(rn f sibling)(rn f C)(rn f T)(fun i=>rn f(r i))(fun i=>rn f(o i))L H ct(rn f(s 7))(rename_formula f Z)
  ltac:(lift more mm conditions_rename)ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)fit app0 app1
  ltac:(lift more arg ArithmeticTypedSourcePackets.read_rename)pk next).
Qed.
End ArithmeticDevelopedEnclosingProductRead.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.signed_fields.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_read.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_charge.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_original.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_substitution.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_lower.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_components.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_stored.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_next.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_pair.
Print Assumptions ArithmeticDevelopedEnclosingProductRead.at_first.
