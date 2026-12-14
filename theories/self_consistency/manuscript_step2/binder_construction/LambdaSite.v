(** Use the original tag-13 guards and physical child codes for its right
    body, signed body and classifier formation under the changed domain. *)
From SubstitutionBinders Require Import Ops.
From BinderConstruction Require Sites Geometry Induction ProductSite.
From SignedPacket Require Graft Packet Conversion.
From RetainedCut Require Seed Cut.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticFiniteSetActions ArithmeticCallBounds
 ArithmeticCallSyntax ArithmeticMultiplicationLaws ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation dom:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation row R Q := (fact R (Succ Q)).
Local Opaque Seed.pad Sites.booked.
Inductive part := family | right_body | comparison.
Definition signed p:=match p with comparison=>true|_=>false end.
Definition fields p (z:nat->term) := match p with
 |family => [z 6;z 6;U(z 10)] |right_body=>[z 8;z 8;z 6] |comparison=>[z 7;z 8;z 6] end.
Definition slots p (z:nat->term) r edge body := SubstRules.assign
 ([z 2;z 0;z 3;Zero;z 1;z 4;z 5;z 9;z 11;z 9;z 11;Zero;Zero] ++ fields p z ++
 [Zero;Zero;Zero;r;edge;body]).
Definition label p z D := let xs:=fields p z in CutConversion.Children.label (signed p)(z 3) D (nth 0 xs Zero)(nth 1 xs Zero)(nth 2 xs Zero).
Definition guards R Q z:=values (predicate R (Succ Q)) (map(subst_term z)(ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_lambda_equality)).
Definition levels:=(601+ProductSite.levels)%nat.
Lemma width G Q : derives G(Le(Induction.output_width(Sites.booked(Seed.pad Q)))(iterate levels Q)).
Proof.
 eapply transitive;[|unfold levels;rewrite iterate_add;apply monotone,ProductSite.cap].
 eapply transitive;[|apply Induction.table_price].
 unfold ArithmeticFiniteSetActions.capacity. eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,reflexive|].
 eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticMultiplicationLaws.successor_left|apply ArithmeticDigitBounds.extend_left].
Qed.
Lemma original G R Q z (h:derives G(guards R Q z)):derives G(Geometry.all_rows R Q
 [(Natural,[z 0;z 2]);(Context,[z 2;z 1]);(Scope,[z 2;z 4]);(Scope,[z 2;z 5]);(Scope,[Succ(z 2);z 6]);
 (Scope,[Succ(z 2);z 7]);(Scope,[Succ(z 2);z 8]);(Natural,[z 9;z 11]);(Natural,[z 10;z 12]);(Natural,[z 3;Succ(z 2)])]).
Proof. unfold guards in h;cbn [ArithmeticCheckerRules.rule_lambda_equality ArithmeticCheckerProgram.make ArithmeticHornProofs.premises map] in h.
 unfold Geometry.all_rows;cbn[map fst snd formulas]. unfold values in h;cbn [formulas map] in h.
 rewrite !ArithmeticCallSyntax.invoke_subst,!predicate_inst in h;exact h.
Qed.
Lemma roots G Q R T z p r e b (sm:derives G(model Q R (Succ Q))) (mid:derives G(model(Seed.pad Q)T(Succ(Seed.pad Q))))
 (h:derives G(guards R Q z)):derives G(Geometry.depths T (Seed.pad Q)(slots p z r e b)).
Proof.
 pose(obs:=original _ _ _ _ h). pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (Graft.width _ _) sm mid).
 assert(sg:derives G(row T (Seed.pad Q) Scope[Succ(z 2);U(z 10)])).
 { eapply (Seed.leaf _ _ _ _ _ (z 12));[exact mid|apply copy;slot 8 obs|exact(Graft.field _ _ _ _ _ 1 ltac:(slot 9 obs))|
      exact(Graft.field _ _ _ _ _ 0 ltac:(slot 8 obs))]. }
 unfold Geometry.depths,Geometry.roots,Geometry.all_rows;cbn [map fst snd formulas].
 destruct p;do 10 (apply and_intro;[first[exact sg|apply copy;first[slot 0 obs|slot 1 obs|slot 2 obs|slot 3 obs|slot 4 obs|slot 5 obs|slot 6 obs|slot 7 obs|slot 9 obs]]|]);apply eq_reflexivity.
Qed.
Lemma label_ren p z D f : rename_term f(label p z D)=label p (acted f z)(rn f D).
Proof. destruct p;unfold label;cbn [fields nth];rewrite CutConversion.Children.label_ren;cbn [acted];rewrite ?ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Theorem from_rows G Q R W S z p r e b (sm:derives G(model Q R(Succ Q))) (dest:derives G(model W S(Succ W)))
 (price:derives G(Le(iterate levels Q)W)) (h:derives G(guards R Q z))
 (right:derives G(row R Q Tree[r;tj(z 0)(z 1)(z 5)(U(z 9))]))
 (edge:derives G(row R Q Tree[e;ej(z 0)(z 1)(z 4)(z 5)(U(z 9))]))
 (kid:derives G(row R Q Tree[b;label p z (dom(z 1)(z 4))])) :
 derives G(Induction.actual W S (label p z (dom(z 1)(z 5)))).
Proof.
 eapply (Cut.open_model G (Seed.pad Q));intros J f T mv mid;rewrite Seed.pad_ren in mid.
 rewrite Induction.actual_ren,label_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ sm) as small;rewrite model_rename in small.
 pose proof(mv _ dest) as dm;rewrite model_rename in dm.
 pose proof(mv _ price) as fit;cbn[rename_formula] in fit;rewrite iterate_rename in fit.
 pose(z':=acted f z).
 pose proof(mv _ (original _ _ _ _ h)) as gg;unfold Geometry.all_rows in gg;cbn[map formulas fst snd rename_formula] in gg;rewrite !fact_rename in gg.
 assert(guard:derives J(guards (rn f R)(rn f Q) z')).
 { unfold guards;cbn [ArithmeticCheckerRules.rule_lambda_equality ArithmeticCheckerProgram.make ArithmeticHornProofs.premises map values formulas].
   rewrite !ArithmeticCallSyntax.invoke_subst,!predicate_inst;exact gg. }
 pose(v:=slots p z' (rn f r)(rn f e)(rn f b)).
 assert(eqs:derives J(Sites.trees (signed p) T (Seed.pad(rn f Q)) v)).
 { pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (Graft.width _ _) small mid).
   pose proof(mv _ right) as rr;rewrite fact_rename in rr;cbn[map]in rr;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in rr.
   pose proof(mv _ edge) as re;rewrite fact_rename in re;cbn[map]in re;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename in re.
   pose proof(mv _ kid) as rb;rewrite fact_rename in rb;cbn[map]in rb;rewrite label_ren,ArithmeticBinaryConstructors.binary_rename in rb.
   unfold Sites.trees;cbn [formulas];destruct p;
   do 3(apply and_intro;[first[exact(copy _ _ rr)|exact(copy _ _ re)|exact(copy _ _ rb)]|]);apply eq_reflexivity. }
 pose(result:=Sites.construct J (signed p) (Seed.pad(rn f Q)) T v mid (roots _ _ _ _ z' p _ _ _ small mid guard) eqs).
 pose(out:=Induction.use_output _ _ _ _ _ _ result dm (transitive _ _ _ _ (width _ _) fit)).
 destruct p;exact out.
Qed.
Print Assumptions width.
Print Assumptions from_rows.

(** The source has three ordered children. The first two signed packets
    carry the originals and right typings; the third is a typing tree. *)
Theorem from_packets G Q R W S z Vd Vb hd hb pd pb c
 (sm:derives G(model Q R(Succ Q))) (dest:derives G(model W S(Succ W)))
 (room:derives G(Le(iterate levels Q)W)) (h:derives G(guards R Q z))
 (dfit:derives G(Le Vd Q)) (bfit:derives G(Le Vb Q))
 (domain:derives G(Packet.saved Vd(Conversion.claims (z 0)(z 1)(z 4)(z 5)(U(z 9))hd pd)))
 (body:derives G(Packet.saved Vb(Conversion.claims (z 3)(dom(z 1)(z 4))(z 7)(z 8)(z 6)hb pb)))
 (form:derives G(row R Q Tree[c;tj(z 3)(dom(z 1)(z 4))(z 6)(U(z 10))])) :
 let D:=dom(z 1)(z 5) in
 derives G(formulas [Induction.actual W S (tj(z 3)D(z 6)(U(z 10)));
    Induction.actual W S (tj(z 3)D(z 8)(z 6)); Induction.actual W S(ej(z 3)D(z 7)(z 8)(z 6))]).
Proof.
 pose(dp:=Packet.read_packet _ _ _ _ _ dfit sm domain).
 pose(bp:=Packet.read_packet _ _ _ _ _ bfit sm body).
 pose(go:=fun part code=>from_rows G Q R W S z part (pd 2)(pd 0)code sm dest room h
    ltac:(slot 2 dp) ltac:(slot 0 dp)).
 cbn [formulas];apply and_intro;[exact(go family c form)|].
 apply and_intro;[exact(go right_body (pb 2) ltac:(slot 2 bp))|].
 apply and_intro;[exact(go comparison (pb 0) ltac:(slot 0 bp))|apply eq_reflexivity].
Qed.
Print Assumptions from_packets.
