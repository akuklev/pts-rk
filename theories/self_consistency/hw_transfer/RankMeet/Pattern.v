(** Compile an open object-R predicate on a numerically bounded support.
    Classical case distinctions here are deductions in R. The selected bits
    can depend on all free parameters, including parameters under quantifiers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Standard.
From UniformTarget Require Cut.
From UniformLogic Require Branch.
From ModelSelection Require SearchBounded.
From RankWitness Require StandardBits.
From RankExt Require Bits.
From RankMeet Require Rows Least.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'num' x":=(numeral x)(at level 10).
Local Abbreviation bit:=HierarchyTest.Graphs.bit.
Local Abbreviation use x y:=(implication_elim _ _ _ _ x y).
Definition decisions {n}(f:nat->formula n) G (p:nat->bool) k:=
 forall j,j<k->derives G(if p j then f j else neg(f j)).
Lemma decide {n}(f:nat->formula n) k:forall G Z,
 (forall J (p:nat->bool),incl G J->decisions f J p k->derives J Z)->derives G Z.
Proof. induction k as[|k ih];intros G Z go.
 - apply(go G(fun _=>false));[apply incl_refl|intros j h;lia].
 - apply(ih G Z);intros J p inc done.
   apply(Branch.cases J(f k));[apply(go(f k::J)(fun i=>if i=?k then true else p i))|
    apply(go(neg(f k)::J)(fun i=>if i=?k then false else p i))];
    try (intros F H;right;apply inc,H);
    intros i hi;destruct(Nat.eqb_spec i k)as[->|ne];[apply here_rule|apply under,done;lia|apply here_rule|apply under,done;lia].
Qed.
Definition agrees {n}(P:formula(S n))(x:term n):=
 conjunction(implication(bit(variable fzero)(trename fsucc x)) P)
 (implication P(bit(variable fzero)(trename fsucc x))).
Lemma agrees_at {n}(P:formula(S n)) x t:instantiate(agrees P x)t=
 conjunction(implication(bit t x)(instantiate P t))(implication(instantiate P t)(bit t x)).
Proof. unfold agrees,instantiate;cbn [fsubst];rewrite HierarchyTest.Language.bit_sub,instance_shift_term;reflexivity. Qed.
Definition limited {n}(P:formula(S n)) m:=universal(implication P(less_equal(variable fzero)(num m))).
Lemma limited_at {n} G (P:formula(S n)) m t (lim:derives G(limited P m))(hit:derives G(instantiate P t)):
 derives G(less_equal t(num m)).
Proof. pose proof(universal_elim _ _ _ t lim)as l;unfold instantiate in l;cbn [fsubst tsubst fin_match]in l;rewrite subst_numeral in l;exact(use l hit). Qed.
Definition represents {n}(P:formula(S n))(x:term n):=universal(agrees P x).
Lemma compile_at {n} G (P:formula(S n)) m (pick:nat->bool)
 (lim:derives G(limited P m))
 (table:decisions (fun j=>instantiate P(num j)) G pick (S m)):
 derives G(represents P(num(FiniteCodes.mask pick(S m)))).
Proof.
 set(x:=FiniteCodes.mask pick(S m)). set(k:=Nat.max x m).
 assert(check:derives G(SearchBounded.all_bounded (agrees P(num x))(num k))).
 { apply SearchBounded.standard;intros j fit;rewrite agrees_at.
   destruct(Nat.le_gt_cases j m)as[inside|outside].
   - pose proof(table j ltac:(lia))as d;destruct(pick j)eqn:B.
     + apply conjunction_intro;apply implication_intro;[apply under;exact d|apply StandardBits.bit_ground,FiniteCodes.mask_spec;split;[lia|exact B]].
     + assert(off:~FiniteCodes.member j x)by(intro H;apply FiniteCodes.mask_spec in H as[_ h];congruence).
       apply conjunction_intro;apply implication_intro;apply source_ex_falso;eapply implication_elim;[exact(Bits.absent _ _ _ off)|apply here_rule|apply under;exact d|apply here_rule].
   - assert(off:~FiniteCodes.member j x)by(intro H;apply FiniteCodes.mask_spec in H;lia).
     apply conjunction_intro;apply implication_intro;apply source_ex_falso;eapply implication_elim;
      [exact(Bits.absent _ _ _ off)|apply here_rule|apply(above_bound _ j m);lia|].
     apply(limited_at _ P m (num j));[apply under;exact lim|apply here_rule]. }
 apply universal_intro.
 set(v:=@variable (S n) fzero).
 pose(Q:=frename(Syntax.weak fsucc)P).
 assert(available:derives(map(frename fsucc)G)
 (SearchBounded.all_bounded (frename(Syntax.weak fsucc)(agrees P(num x)))(num k))).
 { pose proof(ModelChoice.Moves.proof _ _ check _ fsucc _ (fun F H=>in_map _ _ _ H))as d.
   change(derives (map(frename fsucc)G)(universal(implication (less_equal (variable fzero) (trename (Syntax.weak fsucc)(trename fsucc(num k))))
    (frename(Syntax.weak fsucc)(agrees P(num x))))))in d.
   rewrite !rename_numeral in d;unfold SearchBounded.all_bounded;now rewrite rename_numeral. }
 pose proof(ModelChoice.Moves.proof _ _ lim _ fsucc _ (fun F H=>in_map _ _ _ H))as l.
 assert(lim':derives(map(frename fsucc)G)(limited Q m)).
 { unfold limited,Q in *;cbn [frename trename] in l;rewrite rename_numeral in l;exact l. }
 unfold agrees at 1;rewrite rename_numeral.
 apply conjunction_intro;apply implication_intro.
 - match goal with |-derives (?M::?J)_=>pose(D:=M::J);pose(hyp:=here_rule J M)end.
   assert(b:derives D (less_equal v(num k))).
   { exact(Cut.below_twice _ (num k)(num x)v(Standard.all_standard _ _ k)(numeral_order _ _ _ (Nat.le_max_l _ _))
      (Rows.index _ v (num x)(Standard.all_standard _ _ x)hyp)). }
   pose proof(SearchBounded.read _ _ _ v (under _ _ _ available)b)as d;unfold v in d;rewrite Branch.open_fresh in d;unfold agrees in d;rewrite rename_numeral in d;exact(use(conjunction_left _ _ _ _ d)hyp).
 - match goal with |-derives (?M::?J)_=>pose(D:=M::J);pose(hyp:=here_rule J M)end.
   assert(b:derives D (less_equal v(num k))).
   { eapply(Cut.below_twice _ (num k)(num m)v);[apply Standard.all_standard|apply numeral_order,Nat.le_max_r|].
     apply(limited_at _ Q m v);[apply under;exact lim'|unfold Q,v;rewrite Branch.open_fresh;exact hyp]. }
   pose proof(SearchBounded.read _ _ _ v (under _ _ _ available)b)as d;unfold v in d;rewrite Branch.open_fresh in d;unfold agrees in d;rewrite rename_numeral in d;exact(use(conjunction_right _ _ _ _ d)hyp).
Qed.
Theorem write {n} G (P:formula(S n)) m Z (lim:derives G(limited P m))
 (publish:forall J x,incl G J->derives J(represents P(num x))->derives J Z):derives G Z.
Proof. apply(decide(fun j=>instantiate P(num j))(S m) G Z);intros J p inc bits.
 apply(publish J(FiniteCodes.mask p(S m))inc),compile_at;[exact(weakening _ _ lim J inc)|exact bits]. Qed.
Print Assumptions write.
