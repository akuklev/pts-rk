(** A single positive degree on a symbolic initial width.  No tower
    segment is involved: the next receiver is an ordinary EA term. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassRounds Require RoundTransition RoundBudget.
From ManuscriptRoundPropagation Require Actions Bank Payload Receiver Room.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptArithmeticPass Require RawViews Workspace.
From ManuscriptFixedPass Require Allocation Resources.
From ManuscriptOuterPass Require Endpoint.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticTreeCodes.
From ManuscriptSeedEntry Require OpenState.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require GradeInduction HeadFacts StoppedHead.
From ManuscriptRoundTerminal Require ProbeIndex.
From ManuscriptTerminalSeparation Require StoppedContradiction.


Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation num := ArithmeticTreeCodes.numeral.
Local Abbreviation rn := rename_term.
Local Abbreviation L := and_left.
Local Abbreviation R := and_right.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Opaque Resources.service Resources.store Room.raw Room.six Room.marks.

Record state G (p b : env) v q s h k := {
  sizes : Bank.small G b v;
  models : derives G (Bank.models b);
  rows : derives G (Bank.evidence p b q s h k);
  full_scope : derives G (RawViews.sc (b 0) (b 1) (p 0) s);
  marks_scope : derives G (RawViews.sc (b 0) (b 1) (p 0) h)
}.

Lemma move G J f p b v q s h k (m : ArithmeticSourceModelWitnesses.extends G J f)
 (src : state G p b v q s h k) :
 state J (mapped (rn f) p) (mapped (rn f) b) (rn f v) (rn f q) (rn f s) (rn f h) (rn f k).
Proof.
 destruct src as [W M E F H]; constructor.
 - intros i fit;exact (m _ (W i fit)).
 - rewrite <-Actions.models_ren;exact (m _ M).
 - rewrite <-Actions.evidence_ren;exact (m _ E).
 - pose proof (m _ F) as frow; rewrite RawViews.sc_ren in frow; exact frow.
 - pose proof (m _ H) as hrow; rewrite RawViews.sc_ren in hrow; exact hrow.
Qed.

Definition next v := it 2048 v.

(** Transfer both real occurrences and the same pass to the scheduled
    receiver before invoking the sealed preservation and descent theorems. *)
Lemma receive G p v q k s h x y count R0 tabs
 (old : Actions.prior G p v q k s h x y count)
 (dst : derives G (Receiver.installed v R0 tabs))
 (limit : derives G (Le (Succ k) (p 5))) :
 let b := Room.records v R0 tabs in
 derives G (Actions.consequence p b x y k).
Proof.
 destruct old as [a models0 fits evidence w raw service history cover original scs sch actual].
 pose (b := Room.records v R0 tabs).
 pose (copy := Room.raw_fund G w v cover).
 pose (service_room := transitive _ _ _ _ (Resources.pass_room G w) copy).
 pose (receiver := L _ _ _ dst).
 pose (physical := L _ _ _ actual).
 pose (selected := Bank.move_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ copy service_room
   (L _ _ _ physical) (L _ _ _ receiver) (R _ _ _ physical) (R _ _ _ dst) (L _ _ _ (R _ _ _ actual))).
 assert (paid : derives G (Bank.evidence p b q s h (Succ k))).
 { eapply (ManuscriptRoundPropagation.Bank.move _ _ a b); [exact models0|exact receiver| | | | |exact evidence].
   - exact (transitive _ _ _ _ (L _ _ _ fits) (ArithmeticTermTowerBounds.increasing 1280 G v)).
   - exact (transitive _ _ _ _ (L _ _ _ (R _ _ _ fits)) (ArithmeticTermTowerBounds.increasing 1536 G v)).
   - exact (transitive _ _ _ _ (L _ _ _ (R _ _ _ (R _ _ _ fits))) (ArithmeticTermTowerBounds.increasing 1792 G v)).
   - exact (transitive _ _ _ _ (R _ _ _ (R _ _ _ (R _ _ _ fits))) (ArithmeticTermTowerBounds.increasing 1792 G v)). }
 eapply (Actions.positive Endpoint.preserve Endpoint.lower _ _ _ b (tabs 3) q).
 - exact (Actions.Build_prior _ _ _ _ _ _ _ _ _ _ a models0 fits evidence w raw service history cover original scs sch actual).
 - apply and_intro;[unfold Actions.fixed;repeat apply and_intro;apply eq_reflexivity|].
   exact (and_intro _ _ _ receiver (and_intro _ _ _ (R _ _ _ dst)
     (and_intro _ _ _ selected (and_intro _ _ _ limit paid)))).
Qed.

Definition probe (p : env) := forall i, i < 5 -> p i = OpenState.params Zero i.
Lemma probe_move f p (P : probe p) : probe (mapped (rn f) p).
Proof.
 intros i lt;unfold mapped;rewrite P by exact lt.
 destruct i as [|[|[|[|[|i]]]]];try lia;reflexivity.
Qed.

(** The meta-index counts only the passes still needed. The terms, table
    widths, and the two physical codes remain object-language parameters. *)
Fixpoint budget k v := match k with
 | O => v | S j => budget j (next v) end.

Lemma budget_ren k v f : rn f (budget k v) = budget k (rn f v).
Proof. revert v;induction k;intro v;[reflexivity|].
 cbn [budget];rewrite IHk;unfold next;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity.
Qed.

Lemma budget_height k v : budget k v = it (k * 2048) v.
Proof. revert v;induction k;intro v;[reflexivity|].
 cbn [budget];rewrite IHk;replace (S k * 2048) with (k * 2048 + 2048) by lia.
 apply eq_sym,ArithmeticTermTowerBounds.iterate_add.
Qed.

Definition terminal (p b : env) q s h := And (Bank.models b)
 (And (Bank.evidence p b q s h Zero) (StoppedHead.stopped (b 2)(b 3)s)).
Definition terminal_code := terminal (fun i => Var (11+i)) Var (Var 8)(Var 9)(Var 10).
Definition normal p v := locals 11 v terminal_code [] p.
Lemma normal_bounded p v : bounded (normal p v).
Proof. apply locals_bounded,bounded_and;[apply Bank.models_small|].
 apply bounded_and;[apply Bank.evidence_small|apply StoppedHead.small].
Qed.
Lemma normal_ren p v f : rename_formula f (normal p v) = normal (mapped (rn f) p) (rn f v).
Proof. unfold normal;rewrite locals_ren;reflexivity. Qed.
Lemma terminal_at a p : call terminal_code (front 11 a) p = terminal p a (a 8)(a 9)(a 10).
Proof.
 unfold call,terminal_code,terminal;cbn [subst_formula];rewrite Bank.models_sub,Bank.evidence_sub,StoppedHead.stop_sub.
 reflexivity.
Qed.

Definition normalizes k := forall G p b v q s h,
 derives G (Le (num k) (p 5)) -> state G p b v q s h (num k) ->
 derives G (normal p (budget k v)).

Lemma stop : normalizes 0.
Proof.
 intros G p b v q s h limit [sizes M E F H].
 pose (keys := L _ _ _ (L _ _ _ E)). pose (degree := R _ _ _ E).
 pose (a := fields (front 8 b ++ [q;s;h]) (fun _ => Zero)).
 apply (introduce _ 11 _ _ [] p a).
 - intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] lt;try lia;
   first [apply sizes;lia|exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 keys) (sizes 2 ltac:(lia)))|
     exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 degree) (sizes 6 ltac:(lia)))|
     exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 degree) (sizes 6 ltac:(lia)))].
 - rewrite app_nil_r,terminal_at.
   exact (and_intro _ _ _ M (and_intro _ _ _ E (Bank.stopped _ _ _ _ _ _ M E))).
Qed.

Lemma finish k (ih : normalizes k) G p v q s h x y count R0 tabs
 (limit : derives G (Le (Succ (num k)) (p 5)))
 (previous : Actions.prior G p v q (num k) s h x y count)
 (dst : derives G (Receiver.installed v R0 tabs))
 (sizes : Bank.small G (Room.records v R0 tabs) (next v)) : derives G (normal p (budget (S k) v)).
Proof.
 pose (b := Room.records v R0 tabs).
 pose (out := receive _ _ _ _ _ _ _ _ _ _ _ _ previous dst limit).
 destruct previous as [a bm bw be w raw service history cover original scs sch actual].
 pose (space := transitive _ _ _ _ (Resources.pass_room G w) (Room.raw_fund G w v cover)).
 pose (physical := L _ _ _ (L _ _ _ actual)).
 pose (scopes := R _ _ _ (R _ _ _ actual)).
 pose (M := L _ _ _ dst).
 pose (scx := ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ space physical
    (L _ _ _ M) (L _ _ _ scopes)).
 pose (scy := ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ space physical
    (L _ _ _ M) (L _ _ _ (R _ _ _ scopes))).
 pose (bound := transitive _ _ _ _ (successor_right G _ _ (reflexive G (num k))) limit).
 pose (cap := R _ _ _ out).
 eapply (Actions.open_output G p b x y _ (L _ _ _ out)).
 intros J f mv key pair.
 rewrite normal_ren;cbn [budget];rewrite budget_ren.
 eapply (ih J (mapped (rn f) p) (mapped (rn f) b) (rn f (next v)) key (rn f x) (rn f y)).
 - pose proof (mv _ bound) as lim;cbn [rename_formula] in lim;rewrite ArithmeticCallSyntax.numeral_rename in lim;exact lim.
 - constructor.
   + intros i lt;exact (mv _ (sizes i lt)).
   + pose proof (mv _ M) as mm;rewrite Actions.models_ren in mm;exact mm.
   + apply and_intro;[exact pair|].
     pose proof (mv _ cap) as c; unfold DegreeCaps.cap in c;rewrite ArithmeticCheckerFacts.fact_rename in c.
     cbn [map] in c;rewrite ArithmeticCallSyntax.numeral_rename in c;exact c.
   + pose proof (mv _ scx) as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc;exact sc.
   + pose proof (mv _ scy) as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc;exact sc.
Qed.

Lemma allocate k (ih : normalizes k) G p v q s h x y count
 (limit : derives G (Le (Succ (num k)) (p 5)))
 (previous : Actions.prior G p v q (num k) s h x y count) : derives G (normal p (budget (S k) v)).
Proof.
 eapply (Receiver.with_bank G v _);intros J f mv raw tabs dst sizes.
 pose proof (Actions.lift_prior _ _ _ _ _ _ _ _ _ _ _ _ mv previous) as prior.
 rewrite ArithmeticCallSyntax.numeral_rename in prior.
 rewrite normal_ren,budget_ren.
 eapply (finish k ih J (mapped (rn f) p) _ _ _ _ _ _ _ _ _);[|exact prior|exact dst|exact sizes].
 pose proof (mv _ limit) as lim;cbn [rename_formula rename_term] in lim;
 rewrite ArithmeticCallSyntax.numeral_rename in lim;exact lim.
Qed.

Lemma physical k (ih : normalizes k) G p b v q s h raw
 (limit : derives G (Le (Succ (num k)) (p 5)))
 (src : state G p b v q s h (Succ (num k)))
 (orig : derives G (RawViews.old v raw)) : derives G (normal p (budget (S k) v)).
Proof.
 destruct src as [size bm evidence full marks].
 assert (fits : derives G (Payload.fits b v)).
 { unfold Payload.fits;repeat apply and_intro;apply size;lia. }
 pose (X := ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (L _ _ _ fits) (L _ _ _ bm) orig full).
 pose (Y := ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (L _ _ _ fits) (L _ _ _ bm) orig marks).
 pose (D := transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 (R _ _ _ evidence)) (R _ _ _ (R _ _ _ (R _ _ _ fits)))).
 pose (input := and_intro _ _ _ D (and_intro _ _ _ orig (and_intro _ _ _ X Y))).
 pose (room := transitive _ _ _ _ (Resources.pass_room G v) (Room.raw_fund G v v (reflexive G v))).
 pose (fund := RoundTransition.construct G (next v) v raw (p 0) (Succ (num k)) s h input
    (transitive _ _ _ _ room (ArithmeticTermTowerBounds.height_monotone 1280 2048 ltac:(lia) G v))
    (transitive _ _ _ _ (RoundBudget.tables G v v (reflexive G v))
       (ArithmeticTermTowerBounds.height_monotone 1024 2048 ltac:(lia) G v))).
 eapply (RoundTransition.read _ _ _ _ _ _ _ _ fund);intros J f mv a bills pass.
 rewrite normal_ren,budget_ren.
 cbn [rename_term] in pass;rewrite ArithmeticCallSyntax.numeral_rename in pass.
 eapply (allocate k ih J (mapped (rn f) p) (rn f v) (rn f q) (rn f s) (rn f h) (a 2) (a 3) (a 4)).
 - pose proof (mv _ limit) as l;cbn [rename_formula rename_term] in l;rewrite ArithmeticCallSyntax.numeral_rename in l;exact l.
 - refine (Actions.Build_prior _ _ _ _ _ _ _ _ _ _ (mapped (rn f) b) _ (mv _ fits) _
    (rn f v) (rn f raw) (a 0) (a 1) (reflexive _ _) _ _ _ pass).
   + pose proof (mv _ bm) as m;rewrite Actions.models_ren in m;exact m.
   + pose proof (mv _ evidence) as e;rewrite Actions.evidence_ren in e;cbn [rename_term] in e;
     rewrite ArithmeticCallSyntax.numeral_rename in e;exact e.
   + pose proof (mv _ orig) as m;rewrite Allocation.old_ren in m;exact m.
   + pose proof (mv _ X) as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc;exact sc.
   + pose proof (mv _ Y) as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc;exact sc.
Qed.

Theorem normalize k : normalizes k.
Proof.
 induction k as [|k ih];[exact stop|].
 intros G p b v q s h limit src.
 eapply (Supply.open_one Supply.raw G v Zero Zero _);intros J f mv raw price orig.
 pose proof (move _ _ _ _ _ _ _ _ _ _ mv src) as src'.
 rewrite ArithmeticCallSyntax.numeral_rename in src'.
 rewrite normal_ren,budget_ren.
 eapply (physical k ih J (mapped (rn f) p) _ _ _ _ _ raw);[|exact src'|exact orig].
 pose proof (mv _ limit) as l;cbn [rename_formula] in l;rewrite ArithmeticCallSyntax.numeral_rename in l;exact l.
Qed.

Theorem run k G p b v q s h (P : probe p)
 (limit : derives G (Le (num k) (p 5))) (src : state G p b v q s h (num k)) : derives G Bot.
Proof.
 pose (answer := normalize k G p b v q s h limit src).
 eapply (eliminate _ 11 _ _ [] p Bot answer);intros J f mv a sizes rows.
 rewrite app_nil_r,terminal_at in rows.
 pose (M := L _ _ _ rows). pose (E := L _ _ _ (R _ _ _ rows)).
 pose (raw := L _ _ _ M). pose (six := L _ _ _ (R _ _ _ M)).
 pose proof (L _ _ _ (L _ _ _ E)) as typed.
 pose proof (probe_move f p P) as pf.
 change (derives J (GradeInduction.typed (a 2)(a 3)((mapped (rn f) p) 0)((mapped (rn f) p) 1)
   ((mapped (rn f) p) 2)(a 8)(a 9)((mapped (rn f) p) 3)((mapped (rn f) p) 4))) in typed.
 rewrite (pf 0),(pf 1),(pf 2),(pf 3),(pf 4) in typed by lia.
 eapply StoppedContradiction.exclude; [exact raw|exact six| |exact typed|exact (R _ _ _ (R _ _ _ rows))].
 exact (ProbeIndex.from_typing _ _ _ _ _ _ _ _ _ _ _ raw six typed).
Qed.

Print Assumptions budget_height.
Print Assumptions normalize.
Print Assumptions receive.
Print Assumptions run.
