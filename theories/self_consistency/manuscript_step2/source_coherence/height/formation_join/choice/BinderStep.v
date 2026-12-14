(** Lift one chosen declaration formation through the actual lookup shift.
    The original lookup decides whether to select the new declaration or a
    representative in the old telescope. *)
From Stdlib Require Import List Lia.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptChosenClassifier Require Representatives Telescope Choice.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticLookupViews ArithmeticLookupConstructors ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticClauseFormula
 ArithmeticNormalHistoryTraversal ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticEquality ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticFactTransport ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation ext := TypingProgram.extend.
Local Abbreviation raw W R op xs := (fact R (Succ W) op xs).
Local Abbreviation mapped := RoundLogic.mapped.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation tree := Depth.tree.
Definition next (b : nat -> term) ds T A g : nat -> term := fun i =>
 match i with 10=>ds | 11=>ext (b 11) T | 12=>ext (b 12) A | 13=>ext (b 13) g | _=>b i end.

Definition chosen (b : nat -> term) T a p A l g h :=
 And (Faithful.formed (b 0) (b 1) (b 2) (b 10) (b 11) T a p A l g)
 (And (tree (b 4) (b 5) p h) (Le h (b 3))).
Lemma chosen_ren b T a p A l g h f : rename_formula f (chosen b T a p A l g h) =
 chosen (mapped (rn f) b) (rn f T) (rn f a) (rn f p) (rn f A) (rn f l) (rn f g) (rn f h).
Proof. unfold chosen,tree;cbn [rename_formula];rewrite Choice.formed_ren,DepthView.row_ren;reflexivity. Qed.
(** The only operation on proofs requested here is weakening one actual
    measured original formation while lifting its full tag. *)
Definition lift G (b b' : nat -> term) := forall J f, mv G J f -> forall T T' a p A l g h Z,
 derives J (chosen (mapped (rn f) b) T a p A l g h) ->
 derives J (raw (rn f (b 0)) (rn f (b 1)) Shift [Zero;T;T']) ->
 (forall I k, mv J I k -> forall a' p' A' l' h',
  derives I (chosen (mapped (rn k) (mapped (rn f) b')) (rn k T') a' p' A' l' (rn k g) h') ->
  derives I (raw (rn k (rn f (b 6))) (rn k (rn f (b 7))) Shift [Zero;rn k A;A']) ->
  derives I (rename_formula k Z)) -> derives J Z.

Definition resources (b : nat -> term) base A g := And (model (b 0) (b 1) (Succ (b 0)))
 (And (model (b 6) (b 7) (Succ (b 6))) (And (TypingProgram.model (b 8) (b 7) (Succ (b 6)) (b 9))
 (And (Le (Workspace.price base) (b 6)) (And (Le (Workspace.price base) (b 8))
 (And (Le (b 3) (b 0)) (And (Le (b 0) base) (And (Le (Storage.ceiling (b 0)) base)
 (And (Le (b 12) base) (And (Le (b 13) base) (And (Le A base) (And (Le g base)
 (And (raw (b 6) (b 7) Code [b 12]) (raw (b 6) (b 7) Code [A]))))))))))))).
Lemma res_ren b base A g f : rename_formula f (resources b base A g) =
 resources (mapped (rn f) b) (rn f base) (rn f A) (rn f g).
Proof.
 unfold resources,Workspace.price;cbn [rename_formula];rewrite !model_rename,TypingViews.model_ren,
 ArithmeticTermTowerBounds.iterate_rename,TagPackets.ceiling_ren,!fact_rename;reflexivity.
Qed.

Lemma deposit G (new : bool) b base ds T A g i old val grade T' a' p' l' h'
 (funds : derives G (resources b base A g))
 (measured : derives G (chosen (next b ds T A g) T' a' p' val l' (if new then g else grade) h'))
 (shifted : derives G (raw (b 6) (b 7) Shift [Zero;if new then A else old;val]))
 (index : derives G (Le i (b 0))) (old_bound : derives G (Le old (Storage.ceiling (b 0))))
 (grade_bound : derives G (Le grade (b 0)))
 (previous : derives G (if new then Eq Zero Zero else Faithful.output (b 6) (b 7) (b 8) (b 9) (b 12) (b 13) i old grade)) :
 derives G (Representatives.site (next b ds T A g) (Telescope.index new i) T').
Proof.
 let rec fields p := lazymatch type of p with
 | derives ?J (And ?L ?R) => let x:=fresh "part" in pose proof (and_left _ _ _ p) as x;
   let y:=fresh "rest" in pose proof (and_right _ _ _ p) as y;fields y
 | _=>idtac end in unfold resources in funds;fields funds.
 pose (form := and_left _ _ _ measured). pose (tail := and_right _ _ _ measured).
 pose (tag := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ form))).
 assert (regs : Workspace.small G (Telescope.args (b 12) (b 13) A g i old val grade) base).
 { intros [|[|[|[|[|[|[|[|j]]]]]]]];unfold Telescope.args;cbn [nth];try assumption;try (destruct j;apply zero).
   all: eapply transitive;[first[exact index|exact old_bound|exact grade_bound|exact (Payment.within _ _ _ _ _ 1 tag)]|assumption]. }
 apply (Representatives.put G _ _ _ p' h' a' val l' (if new then g else grade)); [assumption|].
 apply and_intro;[exact form|]. apply and_intro;[exact (and_left _ _ _ tail)|].
 apply and_intro;[exact (and_right _ _ _ tail)|].
 eapply (Telescope.extend G new base (b 6) (b 7) (b 8) (b 9) (b 12) (b 13) A g i old val grade);
 try eassumption;destruct new;assumption.
Qed.

Lemma chosen_ext b b' T a p A l g h (eqs : forall i,b i=b' i) :
 chosen b T a p A l g h=chosen b' T a p A l g h.
Proof. unfold chosen;repeat rewrite eqs;reflexivity. Qed.
Lemma mapped_next b ds T A g f i : mapped (rn f) (next b ds T A g) i =
 next (mapped (rn f) b) (rn f ds) (rn f T) (rn f A) (rn f g) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];
 unfold next,mapped,ext;try reflexivity;apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma composed G J I f k (m : mv G J f) (u : mv J I k) : mv G I (fun i=>k(f i)).
Proof. intros F x;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (u _ (m _ x)). Qed.
Lemma index_ren b i f : rn f (Telescope.index b i)=Telescope.index b (rn f i).
Proof. destruct b;reflexivity. Qed.
Lemma instantiated b i T : inst i (Representatives.site (mapped shift_term b) (Var 0) (shift_term T)) =
 Representatives.site b i T.
Proof.
 unfold inst.
 unfold Representatives.site,Faithful.cap;rewrite RoundLogic.locals_sub;cbn [map subst_term];rewrite TagPackets.ceiling_sub.
 change (RoundLogic.locals 6 (Add (st (replace_zero i) (shift_term (b 0))) (Storage.ceiling (st (replace_zero i) (shift_term (b 0)))))
   Representatives.pattern [i;st (replace_zero i) (shift_term T)] (mapped (st (replace_zero i)) (mapped shift_term b)) = Representatives.site b i T).
 rewrite !ArithmeticEquality.instantiate_shift_term.
 unfold Representatives.site,Faithful.cap,RoundLogic.locals;f_equal;apply RoundLogic.call_ext;intro k;unfold mapped;rewrite ArithmeticEquality.instantiate_shift_term;reflexivity.
Qed.
Lemma same_index G b i j T (eqi : derives G (Eq i j)) (kept : derives G (Representatives.site b i T)) :
 derives G (Representatives.site b j T).
Proof.
 pose proof (eq_subst G i j (Representatives.site (mapped shift_term b) (Var 0) (shift_term T))) as sub.
 rewrite !instantiated in sub;exact (sub eqi kept).
Qed.

Lemma one G b ds T A g base (weak : lift G b (next b ds T A g)) (funds : derives G (resources b base A g))
 J f (m : mv G J f) (new : bool) i t t' a p old l grade h
 (input : derives J (chosen (mapped (rn f) b) t a p (if new then rn f A else old) l (if new then rn f g else grade) h))
 (step : derives J (raw (rn f (b 0)) (rn f (b 1)) Shift [Zero;t;t']))
 (index : derives J (Le i (rn f (b 0)))) (cost : derives J (Le old (Storage.ceiling (rn f (b 0)))))
 (grade_cost : derives J (Le grade (rn f (b 0))))
 (previous : derives J (if new then Eq Zero Zero else Faithful.output (rn f (b 6)) (rn f (b 7)) (rn f (b 8)) (rn f (b 9))
  (rn f (b 12)) (rn f (b 13)) i old grade)) :
 derives J (Representatives.site (mapped (rn f) (next b ds T A g)) (Telescope.index new i) t').
Proof.
 eapply (weak J f m t t' a p _ l _ h _ input step).
 intros I k u a' p' y l' h' picked moved.
 rewrite Representatives.site_ren,index_ren.
 pose (v := fun i=>k(f i)).
 pose (push := composed _ _ _ _ _ m u).
 pose proof (push _ funds) as ready;rewrite res_ren in ready.
 assert (same : forall j,mapped (rn k) (mapped (rn f) (next b ds T A g)) j =
   next (mapped (rn v) b) (rn v ds) (rn v T) (rn v A) (rn v g) j).
 { intro j;unfold mapped at 1 2;rewrite ArithmeticEquality.rename_term_comp;apply mapped_next. }
 erewrite Representatives.site_ext by exact same. erewrite chosen_ext in picked by exact same.
 pose proof (u _ index) as bound. cbn [rename_formula] in bound;rewrite ArithmeticEquality.rename_term_comp in bound.
 pose proof (u _ cost) as size. cbn [rename_formula] in size;rewrite TagPackets.ceiling_ren,ArithmeticEquality.rename_term_comp in size.
 pose proof (u _ grade_cost) as rank. cbn [rename_formula] in rank;rewrite ArithmeticEquality.rename_term_comp in rank.
 pose proof (u _ previous) as prior.
 destruct new;cbn iota in picked,moved,prior |- *.
 - repeat rewrite ArithmeticEquality.rename_term_comp in picked;repeat rewrite ArithmeticEquality.rename_term_comp in moved.
   exact (deposit I true (mapped (rn v) b) _ _ _ _ _ (rn k i) (rn k old) y (rn k grade)
     (rn k t') a' p' l' h' ready picked moved bound size rank (eq_reflexivity _ _)).
 - rewrite Representatives.output_ren in prior;repeat rewrite ArithmeticEquality.rename_term_comp in prior;repeat rewrite ArithmeticEquality.rename_term_comp in moved.
   exact (deposit I false (mapped (rn v) b) _ _ _ _ _ (rn k i) (rn k old) y (rn k grade)
     (rn k t') a' p' l' h' ready picked moved bound size rank prior).
Qed.

Lemma newest G b ds T A g base a p l h
 (weak : lift G b (next b ds T A g)) (funds : derives G (resources b base A g))
 (declaration : derives G (chosen b T a p A l g h)) J f (m : mv G J f) t'
 (step : derives J (raw (rn f (b 0)) (rn f (b 1)) Shift [Zero;rn f T;t'])) :
 derives J (Representatives.site (mapped (rn f) (next b ds T A g)) Zero t').
Proof.
 pose proof (m _ declaration) as datum;rewrite chosen_ren in datum.
 exact (one G b ds T A g base weak funds J f m true Zero _ t' _ _ Zero _ Zero _ datum step
  (zero _ _) (zero _ _) (zero _ _) (eq_reflexivity _ _)).
Qed.

Lemma older G b ds T A g base (weak : lift G b (next b ds T A g)) (funds : derives G (resources b base A g))
 J f (m : mv G J f) i t t' (bound : derives J (Le i (rn f (b 0))))
 (saved : derives J (Representatives.site (mapped (rn f) b) i t))
 (step : derives J (raw (rn f (b 0)) (rn f (b 1)) Shift [Zero;t;t'])) :
 derives J (Representatives.site (mapped (rn f) (next b ds T A g)) (Succ i) t').
Proof.
 eapply (RoundLogic.eliminate _ _ _ _ _ _ _ saved);intros I k u x _ rows.
 cbn [map] in rows;rewrite Representatives.fields in rows.
 pose (v := fun j=>k(f j)).
 assert (com : forall j,mapped (rn k) (mapped (rn f) b) j=mapped (rn v) b j)
  by (intro;apply ArithmeticEquality.rename_term_comp).
 pose (form := and_left _ _ _ rows). pose (tail := and_right _ _ _ rows).
 pose (num := and_left _ _ _ (and_right _ _ _ form)).
 pose (tags := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ form))).
 pose proof (u _ bound) as fit;cbn [rename_formula] in fit;rewrite ArithmeticEquality.rename_term_comp in fit.
 pose proof (u _ step) as moved;rewrite fact_rename in moved;cbn [map rn] in moved;repeat rewrite ArithmeticEquality.rename_term_comp in moved.
 rewrite Representatives.site_ren.
 erewrite (Representatives.site_ext _ (mapped (rn v) (next b ds T A g))) by (intro;apply ArithmeticEquality.rename_term_comp).
 eapply (one G b ds T A g base weak funds I v (composed _ _ _ _ _ m u) false (rn k i) (rn k t) (rn k t')
   (x 2) (x 0) (x 3) (x 4) (x 5) (x 1)).
 - erewrite <-chosen_ext by exact com. exact (and_intro _ _ _ form
     (and_intro _ _ _ (and_left _ _ _ tail) (and_left _ _ _ (and_right _ _ _ tail)))).
 - exact moved.
 - exact fit.
 - change (derives I (Le (x 3) (Storage.ceiling (mapped (rn v) b 0))));rewrite <-com.
   exact (Payment.within _ _ _ _ _ 1 tags).
 - change (derives I (Le (x 5) (mapped (rn v) b 0)));rewrite <-com.
   exact (Payment.within _ _ _ _ _ 1 num).
 - cbn iota. change (derives I (Faithful.output (mapped (rn v) b 6) (mapped (rn v) b 7)
     (mapped (rn v) b 8) (mapped (rn v) b 9) (mapped (rn v) b 12) (mapped (rn v) b 13) (rn k i) (x 3) (x 5))).
   repeat rewrite <-com;exact (and_right _ _ _ (and_right _ _ _ tail)).
Qed.

Lemma table_ren b f : rename_formula f (Representatives.table b) = Representatives.table (mapped (rn f) b).
Proof.
 unfold Representatives.table;rewrite ArithmeticBoundedClauseSyntax.all_block_rename.
 unfold Representatives.branch;cbn [rename_formula];rewrite fact_rename,Representatives.site_ren;cbn [map].
 assert (same : forall j,rn (ArithmeticClauseRenaming.lift_many 2 f) (up 2 (b j)) = up 2 (rn f (b j)))
   by (intro;apply ArithmeticBoundedClauseSyntax.up_rename).
 f_equal;f_equal.
 - unfold mapped;cbn [rn map];rewrite !same;reflexivity.
 - apply Representatives.site_ext;intro j;apply same.
Qed.
Theorem extend G b ds T A g base a p l h
 (weak : lift G b (next b ds T A g)) (funds : derives G (resources b base A g))
 (declaration : derives G (chosen b T a p A l g h)) (old : derives G (Representatives.table b)) :
 derives G (Representatives.table (next b ds T A g)).
Proof.
 apply Representatives.store; intros J f m i Y looked.
 change (derives J (raw (rn f (b 0)) (rn f (b 1)) Lookup [rn f (ext (b 11) T);i;Y])) in looked.
 unfold ext in looked;rewrite ArithmeticBinaryConstructors.binary_rename in looked.
 pose proof (m _ (and_left _ _ _ funds)) as rawm;rewrite model_rename in rawm.
 pose (opened := ArithmeticLookupViews.lookup_view _ _ _ _ _ _ _ rawm looked).
 eapply or_elim; [exact opened| |].
 - match goal with |-derives (?Z::?C) _ => pose (head := here C Z);
   pose (move := ltac:(intros F H;apply under;exact (m _ H)): mv G (Z::C) f) end.
   eapply same_index;[apply ArithmeticEquality.symmetry;exact (and_left _ _ _ head)|].
   exact (newest G b ds T A g base a p l h weak funds declaration _ f move Y (and_right _ _ _ head)).
 - eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
   match goal with |-derives (?F::?C) _=>pose (k := fun j=>2+j);
     pose (v := fun j=>k(f j));pose (data := here C F);
     assert (u : mv J (F::C) k) by (intros L y;apply ArithmeticSourceModelWitnesses.under_block,under,y) end.
   unfold ArithmeticQuantifierBlocks.raise;rewrite Representatives.site_ren.
   erewrite (Representatives.site_ext _ (mapped (rn v) (next b ds T A g))) by (intro;apply ArithmeticEquality.rename_term_comp).
   pose (push := composed _ _ _ _ _ m u).
   pose (earlier := and_left _ _ _ (and_right _ _ _ data)).
   pose (step := and_right _ _ _ (and_right _ _ _ data)).
   match goal with |-derives ?I _=>set (ambient:=I) in earlier,step end.
   unfold up in earlier,step;cbn [rn] in earlier,step;repeat rewrite ArithmeticEquality.rename_term_comp in earlier;
     repeat rewrite ArithmeticEquality.rename_term_comp in step.
   pose proof (push _ old) as previous;rewrite table_ren in previous.
   eapply same_index;[apply ArithmeticEquality.symmetry;exact (and_left _ _ _ data)|].
   eapply (older G b ds T A g base weak funds _ v push (Var 0) (Var 1) (rn k Y)
      (Payment.within _ _ _ _ _ 1 earlier) (Representatives.fetch _ _ _ _ previous earlier) step).
Qed.
Print Assumptions extend.
