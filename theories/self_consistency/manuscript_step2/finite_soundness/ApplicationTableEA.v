(** One finite demand list, one price, and guarded original EA facts at
    every subsequent model stage. Addresses refer to the decoded binary input. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
  ExplicitBinaryProofs ProofBinaryCodec ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticNumeralDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticOriginalModelExistence
  ArithmeticFiniteSetActions ArithmeticCallSyntax ArithmeticFormulaSubstitution.
From FiniteSoundness Require Import ApplicationDemands DemandStage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition read T V (q:row) := fact T (Succ V) (fst q) (fields (snd q)).
Fixpoint packet T V (qs:list row) := match qs with
  | [] => Eq Zero Zero | q::rest=>And (read T V q) (packet T V rest) end.
Lemma packet_rename qs T V f : rename_formula f (packet T V qs)=packet (rename_term f T) (rename_term f V) qs.
Proof. induction qs;cbn [packet rename_formula];[reflexivity|].
  unfold read;rewrite fact_rename,fields_rename,IHqs;reflexivity. Qed.
Definition selected c ps := map (@snd (list nat) row) (table c ps).
Definition selected_valid c ps (H:ExplicitProofChecker.check c=true) :
  forall q,In q (selected c ps)->valid q.
Proof. intros q I;apply in_map_iff in I as [[p x] [<- I]];exact (table_valid c ps H _ _ I). Qed.

Definition price qs (ok:forall q,In q qs->valid q) :
  {w : nat & forall G V T, derives G (Le (numeral w) V) -> derives G (model V T (Succ V)) ->
                         derives G (packet T V qs)}.
Proof.
  induction qs as [|q qs IH].
  - exists 0;intros;apply eq_reflexivity.
  - destruct (receipt _ _ (ok q (or_introl eq_refl))) as [a A].
    destruct (IH (fun r I=>ok r (or_intror I))) as [b tail].
    exists (Nat.max a b);intros G V T L M;apply and_intro.
    + apply (replay _ _ _ a _ _ A);[|exact M].
      eapply ArithmeticOrderDeductions.transitive;[|exact L];apply ArithmeticNumeralDeductions.order,Nat.le_max_l.
    + apply tail;[|exact M]. eapply ArithmeticOrderDeductions.transitive;[|exact L].
      apply ArithmeticNumeralDeductions.order,Nat.le_max_r.
Defined.
Definition lookup G T V q qs (I:In q qs) (H:derives G (packet T V qs)) : derives G (read T V q).
Proof.
  induction qs as [|s qs IH];[contradiction|].
  destruct (in_dec (fun a b:row=>ltac:(decide equality;[apply list_eq_dec,Nat.eq_dec|decide equality])) q qs).
  - apply IH;[assumption|eapply and_right;exact H].
  - assert (s=q) by (destruct I;tauto);subst;eapply and_left;exact H.
Defined.
Definition scheduled c ps (H:ExplicitProofChecker.check c=true) := price _ (selected_valid c ps H).
Definition binary_rows p ps := match ProofBinaryCodec.decode p with
  | Some c=>selected c ps | None=>[] end.
Definition binary_stage p ps (H:ExplicitBinaryProofs.proof_check p=true) :
  {w:nat & forall G V T,derives G (Le (numeral w) V)->derives G (model V T (Succ V))->
                        derives G (packet T V (binary_rows p ps))}.
Proof. unfold binary_rows;unfold ExplicitBinaryProofs.proof_check in H.
  destruct (ProofBinaryCodec.decode p);[apply scheduled,H|discriminate]. Defined.

(** A proof of the entire table's simultaneous existence, with no model hypothesis. *)
Definition exists_packet G V qs (produce:forall J T,derives J (model (shift_term V) T (Succ (shift_term V)))->
  derives J (packet T (shift_term V) qs)) :
  derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V))
    (And (model (shift_term V) (Var 0) (Succ (shift_term V))) (packet (Var 0) (shift_term V) qs))).
Proof.
  set (A:=And (Le (Var 0) (shift_term (ArithmeticFiniteSetActions.capacity (Succ V))))
       (And (model (shift_term V) (Var 0) (Succ (shift_term V))) (packet (Var 0) (shift_term V) qs))).
  change (derives G (Ex A)).
  eapply ex_elim;[apply (ArithmeticOriginalModelExistence.exists_model G V (Succ V))|].
  match goal with |- derives ?C _ => change (derives C (Ex (rename_formula (lift_rename S) A))) end.
  apply (ex_intro _ _ (Var 0));rewrite ArithmeticFormulaSubstitution.instantiate_lift_shift.
  apply and_intro;[eapply and_left,here|];apply and_intro;[eapply and_right,here|apply produce;eapply and_right,here].
Defined.
Print Assumptions binary_stage.
Print Assumptions lookup.
Print Assumptions exists_packet.

Definition model_packet V qs := BEx (ArithmeticFiniteSetActions.capacity (Succ V))
    (And (model (shift_term V) (Var 0) (Succ (shift_term V))) (packet (Var 0) (shift_term V) qs)).
Theorem binary_model p ps (H:ExplicitBinaryProofs.proof_check p=true) :
  {w:nat & forall v,w<=v -> derives [] (model_packet (numeral v) (binary_rows p ps))}.
Proof.
  destruct (binary_stage p ps H) as [w run];exists w;intros v L;apply exists_packet;intros J T M.
  apply run;[|exact M]. unfold shift_term;rewrite ArithmeticCallSyntax.numeral_rename.
  apply ArithmeticNumeralDeductions.order,L.
Defined.
Print Assumptions binary_model.

Definition supplies w qs := forall G V T, derives G (Le (numeral w) V) ->
  derives G (model V T (Succ V)) -> derives G (packet T V qs).
Definition advance w before extra (prior:supplies w before) (ok:Forall valid extra) :
  {w':nat & ((w<=w') * (forall G V T,derives G (Le (numeral w') V) ->
     derives G (model V T (Succ V)) ->
     derives G (And (packet T V before) (packet T V extra))))%type}.
Proof.
  destruct (price extra (proj1 (Forall_forall _ _) ok)) as [b next].
  exists (Nat.max w b);split;[apply Nat.le_max_l|];intros G V T L M;apply and_intro.
  - apply prior;[|exact M]. eapply ArithmeticOrderDeductions.transitive;[|exact L];apply ArithmeticNumeralDeductions.order,Nat.le_max_l.
  - apply next;[|exact M]. eapply ArithmeticOrderDeductions.transitive;[|exact L];apply ArithmeticNumeralDeductions.order,Nat.le_max_r.
Defined.
Print Assumptions advance.
