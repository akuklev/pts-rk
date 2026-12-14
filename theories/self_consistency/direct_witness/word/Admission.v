(** On arbitrary finite inputs the two repaired readings agree. Use the
    accepted parsed tree to obtain both actual application premises. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitRuleCodes.
From DirectWitness Require Import Machine Observation.
From DirectBinder Require Import Source Cursor.
From DirectBinary Require Import Language Formula Evaluate Dictionary Parse Second.
From DirectWord Require Import Normalize Alias.

Definition opcode (bottom:bool) := if bottom then Op.BottomQuery else Op.ProofQuery.
Definition test bottom word bound :=
 run (Evaluate.compiler (query (opcode bottom)))
   (fork (run read_number bound) (fork (run read_number word) tip)).

Theorem agrees bottom word bound :
 test bottom word bound=num(encode_bool(accepts (Source.query bottom) (value word)(value bound))).
Proof.
 unfold test;rewrite !number_at. destruct bottom;
 apply Evaluate.published.
Qed.

Theorem applications bottom word bound :
 test bottom word bound=num 1 ->
 exists root, Parse.BC.decode (value word)=Some root /\
 run read_source word=Cursor.raw root /\ Second.Ck.check root=true /\
 forall n (D:Ctx nat n) A B f u ps,
 Source.occurs root (Second.Ck.node (ExplicitRuleCodes.RApplication D A B f u) ps) ->
 Source.observed D A B f u.
Proof.
 rewrite agrees. destruct (accepts (Source.query bottom) (value word)(value bound)) eqn:H;
 [intros _|discriminate].
 destruct (Source.accepted_source _ _ _ H) as [root [dec checked]].
 exists root;split;[exact dec|]. split;[apply source_at,dec|]. split;[exact checked|].
 intros;eapply Source.from_trace; eassumption.
Qed.

Lemma standard_value n : value (Dictionary.number n)=n.
Proof.
 pose proof (standard_number n) as H; rewrite number_at in H.
 apply (f_equal count) in H;now rewrite !count_num in H.
Qed.

Theorem rejects_singleton p bound : test false (singleton p) bound=num 0.
Proof.
 rewrite agrees. change (num(encode_bool(accepts Published.ProofTrace 1 (value bound)))=num 0).
 destruct (accepts _ _ _) eqn:H;[|reflexivity].
 exfalso;destruct (Source.accepted_source false 1 (value bound) H) as [root [dec _]]. discriminate dec.
Qed.
Print Assumptions agrees.
Print Assumptions applications.
Print Assumptions rejects_singleton.
