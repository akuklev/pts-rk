From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectSymbolic Require Import Laws AddressLaws.
From DirectSubtraction Require Import Threshold Transitions.
Import Core CommonCodes Structural FiniteTables ListNotations.
Infix "∙" := app (at level 29, left associativity).
Section Terms.
Context {n:nat}.
Local Notation tm := (Term nat n).
Definition flag (d:bool) : tm := lift_closed(point 2(if d then 0 else 1)).
Definition fuel k : tm := lift_closed(Run.quote(num k)).
Definition gen k : tm := lift_closed(Shape.provide(num k)).
Definition use t k : tm := lift_closed t ∙ fuel k ∙ gen k.
Definition op k d m (x y:tm) := use operation k ∙ flag d ∙ flag m ∙ x ∙ y.
Definition pick k b x y := op k b true x y.
Definition succ k x := op k false false x x.
Definition rho (xs:list tm)(i:Fin 12) := nth(Run.number i)xs (lift_closed Run.empty).
Ltac instance_at L xs := let H:=fresh in pose proof(L n(rho xs)) as H;
 cbn [Laws.interpret rho nth Run.number Transitions.dispatch Transitions.tick Transitions.flag slot position] in H;exact H.
Lemma base d m x y b : op 0 d m x y ∙ flag b =ᵝ
 flag d ∙ (x ∙ flag b) ∙ (flag m ∙ (y ∙ flag b) ∙ lift_closed Top).
Proof. instance_at Transitions.base_op [x;x;x;y;flag d;flag m;flag b]. Qed.
Lemma deeper k d m x y b : op(S k)d m x y ∙ flag b =ᵝ
 pick k d (x ∙ flag b)(pick k m(y ∙ flag b)(pick k b(succ k(x ∙ flag true))(x ∙ flag true))).
Proof. instance_at Transitions.next_op [fuel k;gen k;x;y;flag d;flag m;flag b]. Qed.
Lemma branch d x y : flag d ∙ x ∙ y =ᵝ if d then x else y.
Proof. destruct d;[instance_at (Transitions.choose true) [x;x;x;y]|instance_at (Transitions.choose false) [x;x;x;y]]. Qed.
Fixpoint probe ds (x:tm) := match ds with []=>x ∙ flag true|d::rest=>probe rest(x ∙ flag d) end.
Lemma congruent ds x y : x =ᵝ y -> probe ds x =ᵝ probe ds y.
Proof. revert x y;induction ds;intros x y E;cbn;[apply beta_app|apply IHds,beta_app];auto using beta_refl. Qed.
Lemma chooses ds b x y : probe ds(pick(length ds)b x y) =ᵝ probe ds(if b then x else y).
Proof.
 revert b x y;induction ds as [|d ds IH];intros b x y.
 - cbn [probe];etransitivity;[apply base|]. etransitivity;[apply branch|].
   destruct b;[reflexivity|apply branch].
 - cbn [length probe]. etransitivity;[apply congruent,deeper|]. etransitivity;[apply IH|].
   destruct b;[reflexivity|apply (IH true)].
Qed.
Definition blanks (ds:list bool) := count_occ bool_dec ds false.
Fixpoint advance ds := match ds with []=>[]|true::xs=>true::advance xs|false::xs=>true::xs end.
Lemma advance_length ds : length(advance ds)=length ds.
Proof. induction ds as [|[] ds IH];cbn;congruence. Qed.
Lemma advance_blanks ds : blanks(advance ds)=Nat.pred(blanks ds).
Proof. induction ds as [|[] ds IH];unfold blanks in *;cbn in *;congruence. Qed.
Lemma one_tick ds x : probe ds(succ(length ds)x) =ᵝ
 match blanks ds with 0=>lift_closed Top|S _=>probe(advance ds)x end.
Proof.
 revert x;induction ds as [|d ds IH];intro x.
 - cbn [probe];etransitivity;[apply base|]. etransitivity;[apply (branch false)|apply (branch false)].
 - cbn [probe length]. etransitivity;[apply congruent,deeper|].
   etransitivity;[apply (chooses ds false)|]. etransitivity;[apply (chooses ds false)|].
   etransitivity;[apply (chooses ds d)|]. destruct d;[exact(IH(x ∙ flag true))|reflexivity].
Qed.
Lemma initial ds : probe ds(use origin(length ds)) =ᵝ lift_closed Bottom.
Proof.
 induction ds as [|d ds IH];cbn [length probe].
 - instance_at Transitions.start0 [flag true;flag true;flag true;flag true;flag true;flag true;flag true].
 - etransitivity;[apply congruent;instance_at Transitions.startS [fuel(length ds);gen(length ds);flag d;flag d;flag d;flag d;flag d]|exact IH].
Qed.
Lemma readout k x : use observe k ∙ x =ᵝ probe(repeat false k)x.
Proof.
 revert x;induction k;intro x.
 - instance_at Transitions.read0 [x;x;x].
 - etransitivity;[instance_at Transitions.readS [fuel k;gen k;x]|apply IHk].
Qed.
Fixpoint ticks k m x := match m with 0=>x|S j=>succ k(ticks k j x) end.
Lemma saturated m ds x : blanks ds<m -> probe ds(ticks(length ds)m x)=ᵝ lift_closed Top.
Proof.
 revert ds;induction m;intros ds H;[lia|]. cbn [ticks];etransitivity;[apply one_tick|].
 destruct(blanks ds)eqn:B;[reflexivity|]. rewrite <-(advance_length ds).
 apply IHm;rewrite advance_blanks,B;lia.
Qed.
Lemma below m ds : m<=blanks ds -> probe ds(ticks(length ds)m(use origin(length ds)))=ᵝ lift_closed Bottom.
Proof.
 revert ds;induction m;intros ds H;[apply initial|]. cbn [ticks];etransitivity;[apply one_tick|].
 destruct(blanks ds)eqn:B;[lia|]. rewrite <-(advance_length ds).
 apply IHm;rewrite advance_blanks,B;lia.
Qed.
End Terms.
Print Assumptions chooses.
Print Assumptions saturated.
Print Assumptions below.
