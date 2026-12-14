(** A single bounded input number expands into the two source deductions
    inside the refuter. The checker can also be run on externally supplied
    numbers. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From FiniteReflection Require Import Reading.
From ModelData Require Lookup.
From CutTransfer Require Prefix.
From Pi1Limits Require DiagramReplay.
From FiniteReflection Require Specialize.
From Pi1Limits Require Import GroundEmitTape GroundEmitCode.
From Pi1Limits Require GroundEmitStage GroundEmitRules GroundEmitFold.
Import ListNotations FirstOrder FunctionalSyntax GroundEmitRules GroundEmitFold.
Unset Implicit Arguments.
Module S := GroundEmitStage.

Lemma every_ext top f h : (forall i, i<=top -> f i=h i) -> E.every top f=E.every top h.
Proof.
 intros eqn. apply eq_true_iff_eq;rewrite !S.every_spec;split;intros ok i hi;
 [rewrite <-(eqn _ hi)|rewrite (eqn _ hi)];now apply ok.
Qed.
Lemma written_query top c b p : forall e,
 result top (query p) (write top c b (query p) e) = E.answer top c b p e.
Proof.
 induction p;intros e;cbn [query write result fst snd E.answer];try reflexivity.
 - now rewrite IHp1,IHp2.
 - rewrite IHp; destruct (E.answer top c b p e);reflexivity.
 - apply every_ext;intros i hi;unfold branch;rewrite at_position by lia;apply IHp.
Qed.
Lemma written_guard top c b g : forall e,
 result top (guard g) (write top c b (guard g) e) = E.admits top c b g e.
Proof.
 induction g;intro e;cbn [guard E.admits];[apply written_query| |].
 - cbn [result write fst snd];now rewrite IHg1,IHg2.
 - cbn [result write];apply every_ext;intros i hi;unfold branch;rewrite at_position by lia;apply IHg.
Qed.

Definition layout g p := both (guard g) (query p).
Definition produce top c b g p :=
 encode top b (layout g p) (write top c b (layout g p) 0).
Definition accept top c b g p code :=
 let tapes:=unpack top b (layout g p) code in
 (code <? space top b (layout g p)) && check top c b (layout g p) 0 tapes &&
 (result top (guard g) (fst tapes) && negb (result top (query p) (snd tapes))).

Theorem produced_test top c b g p :
 accept top c b g p (produce top c b g p) =
 (E.admits top c b g 0 && negb (E.answer top c b p 0)).
Proof.
 unfold accept,produce; rewrite (proj2 (Nat.ltb_lt _ _) (proj1 (emitted _ _ _ _ _))). rewrite (proj2 (emitted _ _ _ _ _)),write_check.
 cbn [layout write fst snd andb];now rewrite written_guard,written_query.
Qed.

Definition expand top c b g p code (ok:accept top c b g p code=true) :
 @derives 0 [] (neg (Reading.close g p)).
Proof.
 set (t:=unpack top b (layout g p) code).
 unfold accept in ok;fold t in ok.
 apply andb_true_iff in ok as [valid signs];apply andb_true_iff in signs as [positive negative].
 apply andb_true_iff in valid as [_ valid].
 apply andb_true_iff in valid as [left right]; apply negb_true_iff in negative.
 apply implication_intro. set (G:=[Reading.close g p]).
 pose proof (decode top c b (guard g) 0 (fst t) left 0 G) as yes.
 pose proof (decode top c b (query p) 0 (snd t) right 0 G) as no.
 rewrite positive,guard_type in yes; rewrite negative,query_type in no.
 eapply implication_elim; [exact no|].
 eapply implication_elim; [apply S.specialize_diagram,here_rule|exact yes].
Defined.

Section Stage.
Variables (k stage:nat)(p:H.formula).
Local Notation g := (Prefix.stage stage).
Local Notation top := (S.D.top k).
Local Notation c := (S.Packed.period k g p).
Local Notation b := (S.Packed.payload k g p).
Local Notation L := (S.Packed.width k g p).
Definition code := produce top c b g p.
Theorem cost : code < (b+2)^(fields (layout g p) * S top ^ depth (layout g p)).
Proof. replace (b+2) with (radix b) by (unfold radix;lia). apply numeric_bound. Qed.

Theorem counterstage : accept top c b g p code=true <-> ~S.T.den k 0 p.
Proof.
 unfold code;rewrite produced_test.
 assert (admit_guard:E.admits top c b g 0=true).
 { apply (S.genuine_pass k c b L g (Prefix.genuine stage) 0 0).
   - eapply DiagramReplay.part;[apply incl_appl,incl_refl|apply S.Packed.represented].
   - unfold S.Packed.width,Specialize.size;lia.
   - cbn;lia. }
 rewrite admit_guard;cbn [andb].
 pose proof (S.agrees k c b L p 0 0
   (DiagramReplay.part _ _ _ _ _ _ ltac:(apply incl_appr,incl_refl) (S.Packed.represented k g p))
   ltac:(unfold S.Packed.width,Specialize.size;lia) ltac:(cbn;lia)) as corr.
 destruct (E.answer top c b p 0);cbn;intuition discriminate.
Qed.

Definition certificate (bad:~S.T.den k 0 p) : @derives 0 [] (neg (Reading.close g p)) :=
 expand top c b g p code (proj2 counterstage bad).
End Stage.

Print Assumptions expand.
Print Assumptions cost.
Print Assumptions counterstage.
Print Assumptions certificate.
