(** Read the literal pair of signed tag-12 children and use the verified
    changed-binder transformer for the right endpoint. *)
From SourceInduction Require Export SortRows.
From BinderConstruction Require RightCodomain Induction SourceTree PhysicalCut.
From SignedPacket Require Packet Conversion Graft SourceRule.
From RetainedCut Require Seed.
From ProjectedWF Require Labels.
From OriginalCutAllocation Require Price.
From TreePilot Require Complete.
From PTSrk.SelfConsistency Require Import ArithmeticHornProofs ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation U := (unary TSort).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation pi := (binary TPi).
Local Abbreviation status := Induction.actual.
Local Abbreviation rr R Q op xs := (fact R (Succ Q) op xs).
Lemma width_ren Q f : rn f (Induction.output_width Q)=Induction.output_width (rn f Q).
Proof. unfold Induction.output_width; rewrite Complete.carrier_ren,Price.dest_ren,Complete.carrier_ren,Price.dest_ren; reflexivity. Qed.
Local Opaque Seed.pad Induction.output_width fact.
Lemma save_rows G V R xs (M:derives G (model V R (Succ V))) (rows0:derives G (Packet.rows R V xs)) :
 derives G (Packet.saved V xs).
Proof. apply Packet.save; intros J f S mv dest. moved mv M sm. pose proof (mv _ rows0) as got; rewrite Packet.rows_ren in got.
 exact (Packet.copy_rows _ _ _ _ _ _ (reflexive _ _) sm dest got).
Qed.

(** The three shift results and depth code are the raw-site frontier.
    Proof-code slots 19..21 are filled by the two completed source packets. *)
Definition layout n d ds dd D A N a av X Y K b K1 :=
 RightCodomain.slots n d ds dd D A N a av X Y K b K1 (fun _=>Zero) (fun _=>Zero).
Definition site Q R n d ds dd D A N a av X Y K b K1 :=
 let v:=layout n d ds dd D A N a av X Y K b K1 in
 And (SourceTree.rows v R Q) (PhysicalCut.guards R Q (SourceTree.cut_slots v)).
Lemma site_ren Q R n d ds dd D A N a av X Y K b K1 f :
 rename_formula f (site Q R n d ds dd D A N a av X Y K b K1) =
 site (rn f Q) (rn f R) (rn f n) (rn f d) (rn f ds) (rn f dd) (rn f D) (rn f A) (rn f N) (rn f a) (rn f av)
  (rn f X) (rn f Y) (rn f K) (rn f b) (rn f K1).
Proof. unfold site; cbn [rename_formula]; rewrite SourceTree.rows_ren,PhysicalCut.guards_ren.
 unfold SourceTree.rows,PhysicalCut.guards,SourceTree.cut_slots; cbn [map SourceTree.syntax_rows PhysicalCut.sites fst snd].
 repeat rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename; reflexivity.
Qed.
Definition endpoint_data Q R n d ds dd D A N a av X Y (L:term) K b bv K1 m mv :=
 And (site Q R n d ds dd D A N a av X Y K b K1)
 (And (rr R Q Natural [b;bv]) (And (rr R Q Maximum [Succ av;bv;mv]) (rr R Q Natural [m;mv]))).
Lemma data_ren Q R n d ds dd D A N a av X Y L K b bv K1 m mv f :
 rename_formula f (endpoint_data Q R n d ds dd D A N a av X Y L K b bv K1 m mv) =
 endpoint_data (rn f Q) (rn f R) (rn f n) (rn f d) (rn f ds) (rn f dd) (rn f D) (rn f A) (rn f N)
 (rn f a) (rn f av) (rn f X) (rn f Y) (rn f L) (rn f K) (rn f b) (rn f bv) (rn f K1) (rn f m) (rn f mv).
Proof. unfold endpoint_data; cbn [rename_formula]; rewrite site_ren,!fact_rename; reflexivity. Qed.

(** Direct output in a caller-supplied checker. Both physical proof codes
    come from the scheduler's ordered premise list. *)
Theorem right_at G Q R W T W1 W2 n d ds dd D A N a av X Y L K b bv K1 m mv
 (M:derives G (model Q R (Succ Q))) (site0:derives G (endpoint_data Q R n d ds dd D A N a av X Y L K b bv K1 m mv))
 (domains:derives G (signed Q R d D A N (U a))) (families:derives G (signed Q R ds (ext D A) L K (U b)))
 (ready:derives G (model W T (Succ W))) (fits:derives G (Le (Induction.output_width Q) W)) (grow:derives G (Le Q W))
 (mid:derives G (model (Seed.pad W) W1 (Succ (Seed.pad W))))
 (dest:derives G (model (Seed.pad (Seed.pad W)) W2 (Succ (Seed.pad (Seed.pad W))))):
 derives G (status (Seed.pad (Seed.pad W)) W2 (tj d D (pi N K) (U m))).
Proof.
 eapply (open_signed _ _ _ _ _ _ _ _ _ domains); intros J f mf hd pd dom; rewrite Induction.actual_ren,!Seed.pad_ren.
 pose proof (mf _ families) as fam; rewrite signed_ren in fam.
 eapply (open_signed _ _ _ _ _ _ _ _ _ fam); intros H g mg hb pb cod; rewrite Induction.actual_ren,!Seed.pad_ren.
 pose proof (mg _ dom) as dom'; rewrite Packet.rows_ren,SourceRule.claims_ren in dom'.
 moved mf M m0. moved mg m0 sm. moved mf ready w0. moved mg w0 wm.
 moved mf mid w1. rewrite Seed.pad_ren in w1. moved mg w1 m1. rewrite Seed.pad_ren in m1.
 moved mf dest w2. rewrite !Seed.pad_ren in w2. moved mg w2 m2. rewrite !Seed.pad_ren in m2.
 pose proof (mg _ (mf _ grow)) as qw. pose proof (mf _ fits) as fs; cbn [rename_formula] in fs.
 pose proof (mf _ site0) as data; rewrite data_ren in data. pose proof (mg _ data) as z;rewrite data_ren in z.
 pose (h:=fun x=>rn g (rn f x)).
 pose (copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs qw sm wm).
 eapply (RightCodomain.product_endpoint H (h Q) (h R) (h T) (h Q) (h Q) (h W) (rn g (rn f W1)) (rn g (rn f W2))
  (h n) (h d) (h ds) (h dd) (h D) (h A) (h N) (h a) (h av) (h X) (h Y) (h L) (h K) (h b) (h bv) (h K1) (h m) (h mv)
  (rn g hd) hb (fun i=>rn g (pd i)) pb).
 - exact sm.
 - exact (and_left _ _ _ (and_left _ _ _ z)).
 - exact (and_right _ _ _ (and_left _ _ _ z)).
 - apply reflexive.
 - apply reflexive.
 - eapply save_rows; [exact sm|exact dom'].
 - eapply save_rows; [exact sm|exact cod].
 - exact wm.
 - rewrite width_ren in fs. moved mg fs w. rewrite width_ren in w; exact w.
 - exact m1.
 - exact m2.
 - apply copy; exact (and_left _ _ _ (and_right _ _ _ z)).
 - apply copy; exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ z))).
 - apply copy; exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ z))).
Qed.

Definition product_guards (v:nat->term) R Q :=
 ArithmeticClauseInvariant.formulas
 [rr R Q Natural [v 0;v 2];rr R Q Context [v 2;v 1];rr R Q Scope [v 2;v 4];rr R Q Scope [v 2;v 5];
 rr R Q Scope [Succ (v 2);v 6];rr R Q Scope [Succ (v 2);v 7];rr R Q Natural [v 8;v 10];rr R Q Natural [v 9;v 11];
 rr R Q Natural [v 3;Succ (v 2)];rr R Q Maximum [Succ (v 10);v 11;v 12];rr R Q Natural [v 13;v 12]].
Definition action f (v:nat->term) i := rn f (v i).
Lemma product_guards_ren v R Q f : rename_formula f (product_guards v R Q)=product_guards (action f v) (rn f R) (rn f Q).
Proof. unfold product_guards;cbn [ArithmeticClauseInvariant.formulas rename_formula];rewrite !fact_rename;reflexivity. Qed.
Local Abbreviation jj v := (ej (v 0) (v 1) (pi (v 4) (v 6)) (pi (v 5) (v 7)) (U (v 13))).
Local Abbreviation domain Q R v := (signed Q R (v 0) (v 1) (v 4) (v 5) (U (v 8))).
Local Abbreviation family Q R v := (signed Q R (v 3) (ext (v 1) (v 4)) (v 6) (v 7) (U (v 9))).
Local Abbreviation prepared Q R v dd X Y K1 := (site Q R (v 2) (v 0) (v 3) dd (v 1) (v 4) (v 5) (v 8) (v 10) X Y (v 7) (v 9) K1).
Local Abbreviation tree V R c j := (rr R V Tree [c;j]).

Lemma left_at G Q R W T S1 S2 v (sm:derives G (model Q R (Succ Q)))
 (M:derives G (model W T (Succ W))) (grow:derives G (Le Q W))
 (mid:derives G (model (Seed.pad W) S1 (Succ (Seed.pad W)))) (big:derives G (model (Seed.pad (Seed.pad W)) S2 (Succ (Seed.pad (Seed.pad W)))))
 (gd:derives G (product_guards v R Q)) (ds:derives G (domain Q R v)) (fs:derives G (family Q R v)):
 derives G (status (Seed.pad (Seed.pad W)) S2 (tj (v 0) (v 1) (pi (v 4) (v 6)) (U (v 13)))).
Proof.
 eapply (open_signed _ _ _ _ _ _ _ _ _ ds); intros J f mf h1 p1 rows1. rewrite Induction.actual_ren,!Seed.pad_ren.
 pose proof (mf _ fs) as fam;rewrite signed_ren in fam.
 eapply (open_signed _ _ _ _ _ _ _ _ _ fam); intros K h mh h2 p2 rows2. rewrite Induction.actual_ren,!Seed.pad_ren.
 pose (v':=action h (action f v)).
 moved mf sm sm1. moved mh sm1 sm2. moved mf M m0. moved mh m0 m.
 moved mf mid m1. rewrite Seed.pad_ren in m1. moved mh m1 wm1. rewrite Seed.pad_ren in wm1.
 moved mf big m2. rewrite !Seed.pad_ren in m2. moved mh m2 wm2. rewrite !Seed.pad_ren in wm2.
 pose proof (mh _ (mf _ grow)) as inc. pose (cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs inc sm2 m).
 pose proof (mf _ gd) as gd1;rewrite product_guards_ren in gd1. pose proof (mh _ gd1) as guards; rewrite product_guards_ren in guards.
 pose proof (mh _ rows1) as rows1';rewrite Packet.rows_ren,SourceRule.claims_ren in rows1'.
 eapply RightCodomain.finish; [exact m|exact wm1|exact wm2| |apply cp;exact (and_left _ _ _ (and_right _ _ _ rows1'))|
 eapply Induction.enter,cp;exact (and_left _ _ _ (and_right _ _ _ rows2))].
 eapply (RightCodomain.product_rule _ _ _ _ (v' 0) (v' 1) (v' 2) (v' 3) (v' 4) (v' 6) (v' 8) (v' 9) (v' 10) (v' 11) (v' 13) (v' 12));
 [exact m|exact wm1|..];apply cp;pull guards.
Qed.

Definition landing Q := it 601 Q.
Lemma landing_ren Q f : rn f (landing Q)=landing (rn f Q).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Local Opaque landing.
Lemma landing_width G Q : derives G (Le (Induction.output_width Q) (landing Q)).
Proof. eapply transitive; [apply store_floor|apply Induction.table_price]. Qed.
Lemma landing_space G Q : derives G (Le (capacity (Conversion.price (landing Q))) (it 635 Q)).
Proof. change 635 with (34+601);rewrite ArithmeticTermTowerBounds.iterate_add. apply SourceRule.storage_price. Qed.

Theorem joined G Q R v c out dd X Y K1
 (M:derives G (model Q R (Succ Q))) (src:derives G (tree Q R c (jj v))) (gd:derives G (product_guards v R Q))
 (ready:derives G (prepared Q R v dd X Y K1)) (ds:derives G (domain Q R v)) (fs:derives G (family Q R v))
 (room:derives G (Le (it 635 Q) out)):derives G (completed out c (jj v)).
Proof.
 eapply (at_model G (landing Q)); intros J f T mf _ wm. rewrite completed_ren,landing_ren in *.
 eapply (pads J (landing (rn f Q))); intros K h T1 T2 mh m1 bound m2. rewrite completed_ren,?landing_ren in *.
 pose (v':=action h (action f v)). pose (Q':=rn h (rn f Q)). pose (R':=rn h (rn f R)).
 moved mf M sm1. moved mh sm1 sm. moved mh wm work. rewrite landing_ren in work.
 moved mf src raw1. moved mh raw1 origin. moved mf room b1. moved mh b1 cost.
 pose proof (mf _ gd) as g1;rewrite product_guards_ren in g1. pose proof (mh _ g1) as guards;rewrite product_guards_ren in guards.
 pose proof (mf _ ready) as s1;rewrite site_ren in s1. pose proof (mh _ s1) as input;rewrite site_ren in input.
 pose proof (mf _ ds) as d1;rewrite signed_ren in d1. pose proof (mh _ d1) as dom;rewrite signed_ren in dom.
 pose proof (mf _ fs) as f1;rewrite signed_ren in f1. pose proof (mh _ f1) as fam;rewrite signed_ren in fam.
 assert (grow:derives K (Le Q' (landing Q'))) by apply (ArithmeticTermTowerBounds.increasing 601).
 pose (cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs grow sm work).
 pose proof (cp _ _ origin) as base.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (widen_price _ _) work m2 base) as parent.
 pose proof (transitive _ _ _ _ (landing_space K Q') cost) as space.
 eapply (from_decoded true _ _ T2);[eapply transitive;[apply store_floor|exact space]|exact (transitive _ _ _ _ bound space)|exact space|exact m2|exact parent|].
 eapply (actual_rows _ _ _ _ _ _ _ _ (nc 0)).
 - exact (left_at _ Q' R' _ _ _ _ v' sm work grow m1 m2 guards dom fam).
 - eapply (right_at _ Q' R' _ _ _ _ (v' 2) (v' 0) (v' 3) _ (v' 1) (v' 4) (v' 5) (v' 8) (v' 10) _ _ (v' 6) (v' 7) (v' 9) (v' 11) _ (v' 13) (v' 12));
   [exact sm| |exact dom|exact fam|exact work|apply landing_width|exact grow|exact m1|exact m2].
   unfold endpoint_data;apply and_intro;[exact input|]. repeat (apply and_intro; [pull guards|]);pull guards.
 - eapply (classify_sort _ _ _ _ _ (Labels.equality (pair_term (pi (v' 4) (v' 6)) (pair_term (pi (v' 5) (v' 7)) (U (v' 13))))) _ _ _ (v' 2) _ (v' 12));
   [exact work|exact m1|exact m2|exact base|apply cp;pull guards|apply cp;pull guards|apply cp;pull guards].
Qed.
Print Assumptions right_at.
Print Assumptions joined.

Definition shape12 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts)))))))))))).
(** A collector returns just the four syntax registers. Its conclusion contains
    only checker relations on syntax, without a Tree row or completed packet. *)
Definition collector s := forall G Q R W T v Z,
 derives G (model Q R (Succ Q)) -> derives G (product_guards v R Q) ->
 derives G (model W T (Succ W)) -> derives G (Le (it s Q) W) ->
 (forall J f dd X Y K1, extends G J f ->
   derives J (prepared (rn f W) (rn f T) (action f v) dd X Y K1) -> derives J (rename_formula f Z)) -> derives G Z.

Lemma at_pick G q Q R d D t u A (M:derives G (model Q R (Succ Q))) (inc:derives G (Le q Q))
 (p:derives G (pick q (ej d D t u A))): derives G (signed Q R d D t u A).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact p]. unfold ArithmeticQuantifierBlocks.raise; rewrite signed_ren.
 let H:=top_h in pose proof H as child. match goal with |-derives (?H::?C) _=>pose (mf:=under_block 1 G q H) end.
 moved mf M sm. pose proof (read_root _ _ _ _ _ _ child (mf _ inc) sm) as src.
 pose proof (read true _ _ _ (up 1 d) (up 1 D) (up 1 t) (up 1 u) (up 1 A) _ _ child (mf _ inc) sm) as dec.
 eapply (with_rows _ _ _ _ _ _ _ _ _ dec); intros J f mv g reg x y rows0. rewrite signed_ren.
 eapply save_signed; [moved mv src org;exact org|exact rows0].
Qed.
Lemma guard_copy G Q R W T v (M:derives G (model Q R (Succ Q))) (N:derives G (model W T (Succ W)))
 (inc:derives G (Le Q W)) (guards:derives G (product_guards v R Q)):derives G (product_guards v T W).
Proof. unfold product_guards;cbn [ArithmeticClauseInvariant.formulas];repeat (apply and_intro;[apply (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc M N);pull guards|]);apply eq_reflexivity. Qed.

Theorem product_equality_builder k s (wide:635+s<=k) (prepare:collector s):builder k original _ shape12.
Proof.
 open_rule shape12. pick_at f fits kids shape12 0 pd. pick_at f fits kids shape12 1 pb.
 local_guards ArithmeticCheckerRules.rule_product_equality raw f V R guard0.
 pose (a:=fun i=>Var (f i)).
 change (derives G (product_guards a (rn f R) (rn f V))) in guard0.
 (* Prepare at the source carrier. Enlarge once to hold both children and
    the site collector, then pay the changed-binder and storage charge. *)
 eapply (at_model G (it s q));intros J h T mh _ work;rewrite completed_ren.
 rewrite ArithmeticTermTowerBounds.iterate_rename in work.
 moved mh M sm. moved mh root org. moved mh fits vq. moved mh budget cost.
 pose proof (mh _ guard0) as gg;rewrite product_guards_ren in gg.
 pose proof (ArithmeticTermTowerBounds.increasing s J (rn h q)) as qw.
 pose proof (transitive _ _ _ _ vq qw) as inc.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc sm work org) as parent.
 pose proof (guard_copy _ _ _ _ _ _ sm work inc gg) as guards.
 pose (v:=action h a).
 assert (dom:derives J (domain (it s (rn h q)) T v)).
 { eapply at_pick;[exact work|exact qw|pose proof (mh _ pd) as kid;rewrite pick_ren in kid;exact kid]. }
 assert (fam:derives J (family (it s (rn h q)) T v)).
 { eapply at_pick;[exact work|exact qw|pose proof (mh _ pb) as kid;rewrite pick_ren in kid;exact kid]. }
 assert (room:derives J (Le (it 635 (it s (rn h q))) (rn h out))).
 { rewrite <-ArithmeticTermTowerBounds.iterate_add. eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact wide|exact cost]. }
 eapply (prepare J _ _ _ _ v _ sm gg work (ArithmeticTermTowerBounds.monotone s _ _ _ vq)).
 intros K j dd X Y K1 mj syntax. rewrite completed_ren.
 moved mj work ready. moved mj parent src. moved mj room allowance.
 pose proof (mj _ guards) as gd;rewrite product_guards_ren in gd. pose proof (mj _ dom) as domain0;rewrite signed_ren in domain0.
 pose proof (mj _ fam) as family0;rewrite signed_ren in family0.
 repeat rewrite (ArithmeticTermTowerBounds.iterate_rename s (rn h q) j) in gd.
 repeat rewrite (ArithmeticTermTowerBounds.iterate_rename s (rn h q) j) in domain0.
 repeat rewrite (ArithmeticTermTowerBounds.iterate_rename s (rn h q) j) in family0.
 repeat rewrite (ArithmeticTermTowerBounds.iterate_rename s (rn h q) j) in syntax.
 repeat rewrite (ArithmeticTermTowerBounds.iterate_rename s (rn h q) j) in ready.
 repeat rewrite (ArithmeticTermTowerBounds.iterate_rename s (rn h q) j) in src.
 repeat rewrite (ArithmeticTermTowerBounds.iterate_rename s (rn h q) j) in allowance.
 eapply (joined _ (it s (rn j (rn h q))) _ (action j v));[exact ready|exact src|exact gd|exact syntax|exact domain0|exact family0|exact allowance].
Qed.
Print Assumptions product_equality_builder.
