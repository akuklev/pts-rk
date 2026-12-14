(** Rule 12 supplies both inputs to the changed-binder tree builder.
    The domain packet owns the right declaration formation and the signed
    edge. The codomain packet owns the old-context right codomain formation. *)
From SubstitutionBinders Require Import Ops.
From SignedPacket Require Packet Conversion.
From BinderConstruction Require SourceTree PhysicalCut Induction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation dom := (binary GExtend).
Local Abbreviation U := (unary TSort).

Section Product.
Variables n d ds dd D A N a av X Y L K b K1 : term.
Variables pd pb : nat -> term.
Definition slots := SubstRules.assign [n;d;ds;dd;D;A;N;a;av;a;av;X;Y;K;K;U b;K1;K1;U b;pd 2;pd 0;pb 2].

Theorem from_packets G Q R Vd Vb hd hb W S
 (model0:derives G(model Q R (Succ Q)))
 (syntax:derives G(SourceTree.rows slots R Q))
 (cancellation:derives G(PhysicalCut.guards R Q (SourceTree.cut_slots slots)))
 (dfit:derives G(Le Vd Q)) (bfit:derives G(Le Vb Q))
 (domains:derives G(Packet.saved Vd (Conversion.claims d D A N (U a) hd pd)))
 (families:derives G(Packet.saved Vb (Conversion.claims ds (dom D A) L K (U b) hb pb)))
 (consumer:derives G(model W S (Succ W))) (fits:derives G(Le (Induction.output_width Q) W)):
 derives G (Induction.actual W S (tj ds (dom D N) K (U b))).
Proof.
 pose(first:=Packet.read_packet _ _ _ _ _ dfit model0 domains).
 pose(second:=Packet.read_packet _ _ _ _ _ bfit model0 families).
 apply (Induction.use_output G Q false slots W S);[|exact consumer|exact fits].
 eapply (SourceTree.construct _ _ _ false slots model0).
 unfold SourceTree.evidence;cbn [formulas].
 apply and_intro;[exact syntax|apply and_intro;[exact cancellation|]].
 apply and_intro;[slot 2 first|apply and_intro;[slot 0 first|]].
 apply and_intro;[slot 2 second|apply eq_reflexivity].
Qed.
End Product.
Print Assumptions from_packets.

From SignedPacket Require Graft.
From RetainedCut Require Seed.
From OriginalCutAllocation Require Price.
From TreePilot Require Complete.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation
 ArithmeticFormulaActions.
Import ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation atR R Q := (fact R (Succ Q)).
Local Abbreviation rn := rename_term.
Local Opaque Seed.pad.

Lemma product_rule G W R T d D n ds N K a b av bv m mv
 (md:derives G(model W R (Succ W))) (mid:derives G(model(Seed.pad W) T (Succ(Seed.pad W))))
 (dn:derives G(atR R W Natural[d;n])) (ctx:derives G(atR R W Context[n;D]))
 (sn:derives G(atR R W Scope[n;N])) (sk:derives G(atR R W Scope[Succ n;K]))
 (na:derives G(atR R W Natural[a;av])) (nb:derives G(atR R W Natural[b;bv]))
 (depth:derives G(atR R W Natural[ds;Succ n])) (maximum:derives G(atR R W Maximum[Succ av;bv;mv]))
 (rank:derives G(atR R W Natural[m;mv])) :
 let key:=pair_term (nc 4)(codes[d;D;N;K;a;b]) in
 derives G(atR T (Seed.pad W) Rule[key;tj d D (binary TPi N K)(U m);codes[tj d D N (U a);tj ds (dom D N) K (U b)]]).
Proof.
 cbv zeta.
 eapply (Graft.rule_row G W R T ArithmeticCheckerRules.rule_product 69
   (SubstRules.assign [d;D;n;ds;N;K;a;b;av;bv;mv;m]));
   [apply nth_error_In with 4;reflexivity|reflexivity|reflexivity|exact md|exact mid| |apply eq_reflexivity|].
 - intros ix;do 12 (destruct ix as [|ix];[unfold SubstRules.assign;cbn [nth];multimatch goal with
     | h:derives _ (fact _ _ _ _) |- _ => first[exact(Graft.field _ _ _ _ _ 0 h)|exact(Graft.field _ _ _ _ _ 1 h)] end|]);
   destruct ix;apply zero.
 - change (derives G(values(predicate R (Succ W))[invoke Natural[d;n];invoke Context[n;D];invoke Scope[n;N];
   invoke Scope[Succ n;K];invoke Natural[a;av];invoke Natural[b;bv];invoke Natural[ds;Succ n];
   invoke Maximum[Succ av;bv;mv];invoke Natural[m;mv]])).
   cbn [values formulas map];rewrite !predicate_inst;repeat first[assumption|apply and_intro|apply eq_reflexivity].
Qed.

Lemma finish G W R T S r j j1 j2 c
 (md:derives G(model W R (Succ W))) (mid:derives G(model(Seed.pad W) T (Succ(Seed.pad W))))
 (big:derives G(model(Seed.pad(Seed.pad W)) S (Succ(Seed.pad(Seed.pad W)))))
 (clause:derives G(atR T (Seed.pad W) Rule[r;j;codes[j1;j2]]))
 (left:derives G(atR R W Tree[c;j1])) (right:derives G(Induction.actual W R j2)) :
 derives G(Induction.actual (Seed.pad(Seed.pad W)) S j).
Proof.
 eapply ex_elim;[exact right|]. unfold shift_formula;rewrite Induction.actual_ren,!Seed.pad_ren.
 match goal with |-derives (?H::?C) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G H);
   pose (input:=and_right _ _ _ (here C H)) end.
 pose proof(mv _ md) as src;rewrite model_rename in src.
 pose proof(mv _ mid) as m1;rewrite model_rename in m1;cbn [rename_term] in m1;rewrite !Seed.pad_ren in m1.
 pose proof(mv _ big) as m2;rewrite model_rename in m2;cbn [rename_term] in m2;rewrite !Seed.pad_ren in m2.
 pose proof(mv _ clause) as ru;rewrite fact_rename in ru;cbn [map rename_term] in ru;
   rewrite Seed.pad_ren,ArithmeticTypedSourceApplicationRules.codes_rename in ru.
 pose proof(mv _ left) as l;rewrite fact_rename in l;cbn [map] in l.
 pose(copy:=fun xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ Tree xs (Graft.width _ _) src m1).
 eapply Induction.enter.
 eapply Graft.binary_node;[exact m1|exact m2|exact ru|exact(copy _ l)|exact(copy _ input)].
Qed.

Theorem product_endpoint G Q R qT Vd Vb W T S n d ds dd D A N a av X Y L K b bv K1 m mv hd hb pd pb
 (v:=slots n d ds dd D A N a av X Y K b K1 pd pb)
 (model0:derives G(model Q R (Succ Q))) (syntax:derives G(SourceTree.rows v R Q))
 (cancel:derives G(PhysicalCut.guards R Q (SourceTree.cut_slots v)))
 (dfit:derives G(Le Vd Q)) (bfit:derives G(Le Vb Q))
 (domains:derives G(Packet.saved Vd (Conversion.claims d D A N (U a) hd pd)))
 (families:derives G(Packet.saved Vb (Conversion.claims ds (dom D A) L K (U b) hb pb)))
 (consumer:derives G(model W qT (Succ W))) (fits:derives G(Le (Induction.output_width Q) W))
 (mid:derives G(model(Seed.pad W) T (Succ(Seed.pad W))))
 (big:derives G(model(Seed.pad(Seed.pad W)) S (Succ(Seed.pad(Seed.pad W)))))
 (nb:derives G(atR qT W Natural[b;bv])) (max:derives G(atR qT W Maximum[Succ av;bv;mv]))
 (rank:derives G(atR qT W Natural[m;mv])) :
 derives G (Induction.actual (Seed.pad(Seed.pad W)) S (tj d D (binary TPi N K) (U m))).
Proof.
 assert (qw:derives G (Le Q W)).
 { eapply transitive;[|exact fits]. unfold Induction.output_width.
   eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   eapply transitive;[|unfold Price.destination,Price.budget; eapply transitive;apply increasing].
   eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   unfold Price.destination,Price.budget;eapply transitive;apply increasing. }
 pose(arg:=from_packets n d ds dd D A N a av X Y L K b K1 pd pb G Q R Vd Vb hd hb W qT
  model0 syntax cancel dfit bfit domains families consumer fits).
 pose(toW:=fun op xs=>ArithmeticModelCarrier.original_fact G Q W R qT op xs qw model0 consumer).
 pose(left:=Packet.read_packet _ _ _ _ _ (transitive _ _ _ _ dfit qw) consumer domains).
 eapply finish;[exact consumer|exact mid|exact big| |slot 2 left|exact arg].
 apply (product_rule G W qT T d D n ds N K a b av bv m mv consumer mid).
 all:first[exact nb|exact max|exact rank|apply toW;first[slot 0 syntax|slot 2 syntax|slot 5 syntax|
   slot 13 syntax|slot 6 syntax|slot 1 syntax]].
Qed.
Print Assumptions product_endpoint.
