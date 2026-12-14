(** Directly write the observation witness for a simultaneous replacement.
    A variable obtains the proof for its demanded token. Crossing a lambda
    weakens its term image while preserving the bytes of its proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution
  ArithmeticCheckerMeaning ArithmeticCheckerOperations ArithmeticCheckerSoundness ArithmeticCheckerProgram
  ArithmeticCheckerCoverageBase ArithmeticCheckerSubstitutionCoverage ArithmeticTreeCodes.
From PTSrk.FiniteObservations Require Import FiniteObservations ObservationChecker.
Import ListNotations.

Definition testenv n := Fin n -> token -> bool.
Definition bank n := Fin n -> token -> option code.
Definition lift_bank {n} (B:bank n) : bank (S n) :=
  fin_match (fun _ => Some (Atom CVar)) B.

Lemma args_ext f g xs ds : (forall q d,f q d=g q d) ->
  check_args f xs ds=check_args g xs ds.
Proof. intro E;revert ds;induction xs;intros [t|d ds];cbn [check_args];try reflexivity.
  now rewrite E,IHxs. Qed.
Theorem weaken_exact selected {n} (M:Term nat n) : forall m (r:Fin n->Fin m) (E:testenv n) F,
  (forall i q,E i q=F (r i) q) -> forall q d,
  check selected (rename r M) F q d=check selected M E q d.
Proof.
  induction M as [n k|n a A b B|n i|n a A b B|n f F u U];intros m r e v H q d;
    cbn [rename check];try reflexivity.
  - destruct d as [tag|s t];[destruct tag|];try reflexivity;now rewrite H.
  - destruct q as [|xs q],d as [tag|[tag|s t] d];try reflexivity.
    destruct tag;try reflexivity;f_equal;apply B.
    intros i t;dependent elimination i;cbn [weak fin_match];auto.
  - destruct d as [tag|dom [tag|df ds]];try reflexivity.
    destruct (read_domain dom) as [qs|];try reflexivity.
    rewrite (F _ _ _ _ H).
    rewrite (args_ext (check selected (rename r u) v) (check selected u e) qs ds (U _ _ _ _ H)).
    reflexivity.
Qed.

Fixpoint write_args (write:token->code->option code) xs ds : option code :=
  match xs,ds with
  | [],Atom GEmpty=>Some (Atom GEmpty)
  | q::ts,Pair d rest=>match write q d,write_args write ts rest with
    | Some e,Some es=>Some (Pair e es)|_,_=>None end
  | _,_=>None end.
Fixpoint graft {n} (M:Term nat n) : bank n -> token -> code -> option code :=
  match M with
  | 𝓤 _=>fun _ _ d=>Some d
  | Π _ _=>fun _ _ _=>None
  | var i=>fun B q _=>B i q
  | lam _ b=>fun B q d=>match q,d with
    | arrow xs t,Pair (Atom CAbstraction) db=>
      option_map (Pair (Atom CAbstraction)) (graft b (lift_bank B) t db)
    | _,_=>None end
  | app f u=>fun B q d=>match d with
    | Pair dom (Pair df ds)=>match read_domain dom with
      | Some xs=>match graft f B (arrow xs q) df,write_args (graft u B) xs ds with
        | Some g,Some es=>Some (Pair dom (Pair g es)) |_,_=>None end
      | None=>None end
    | _=>None end end.

Definition accepts (read:token->code->option nat) q d := exists k,read q d=Some k.
Definition writes f g (act:token->code->option code) cap := forall q d,
  accepts f q d -> exists e,act q d=Some e /\ accepts g q e /\ code_size e<=cap*code_size d.
Lemma map_args f g act cap (HW:writes f g act cap) (pos:1<=cap) xs ds :
  (exists j,check_args f xs ds=Some j) ->
  exists es,write_args act xs ds=Some es /\ (exists j,check_args g xs es=Some j) /\
    code_size es<=cap*code_size ds.
Proof.
  revert ds;induction xs as [|q xs IH];intros [tag|d ds] [k K];cbn [check_args] in K;try discriminate.
  - destruct tag;try discriminate;exists (Atom GEmpty);split;[reflexivity|split;[exists 0;reflexivity|exact pos || cbn;lia]].
  - destruct (f q d) eqn:D, (check_args f xs ds) eqn:R;try discriminate.
    destruct (HW _ _ (ex_intro _ _ D)) as [e [Y [[h E] L]]].
    destruct (IH _ (ex_intro _ _ R)) as [es [Z [[l S0] T]]].
    exists (Pair e es);cbn [write_args check_args code_size];rewrite Y,Z,E,S0;repeat split;eauto;nia.
Qed.

Definition supplies selected {n m} (s:Fin n->Term nat m) (B:bank n) (E:testenv n) (F:testenv m) cap :=
  forall i q,E i q=true -> exists d,B i q=Some d /\ accepts (check selected (s i) F) q d /\ code_size d<=cap.
Lemma under_binder selected n m s B E F cap xs (L:1<=cap) (H:@supplies selected n m s B E F cap) :
  supplies selected (transpose s) (lift_bank B) (fin_match (member xs) E) (fin_match (member xs) F) cap.
Proof.
  intros i q;dependent elimination i;cbn [transpose lift_bank fin_match].
  - intro M;exists (Atom CVar);split;[reflexivity|split;[exists (mass q);cbn [check fin_match];now rewrite M|exact L]].
  - intro M;destruct (H _ _ M) as [d [D [[k K] X]]].
    exists d;repeat split;auto. exists k;unfold shift;rewrite weaken_exact with (E:=F);[exact K|reflexivity].
Qed.
Theorem graft_checked selected {n} (M:Term nat n) : forall m s B E F cap,
  1<=cap -> @supplies selected n m s B E F cap ->
  writes (check selected M E) (check selected (replace s M) F) (graft M B) cap.
Proof.
  induction M as [n r|n a A b B|n i|n a A b B|n f IHf u IHu];
    intros m s lib E F cap pos H q d [k K];cbn [check] in K.
  - exists d;cbn [graft replace];repeat split;eauto;[exists k;exact K|nia].
  - discriminate.
  - destruct d as [tag|d e];[destruct tag|];try discriminate.
    destruct (E i q) eqn:Y;[|discriminate].
    destruct (H _ _ Y) as [e [S0 [O L]]];exists e;cbn [code_size graft replace];repeat split;auto;lia.
  - destruct q as [|xs q],d as [tag|[tag|s0 t0] d];try discriminate.
    destruct tag;try discriminate.
    destruct (check selected b (fin_match (member xs) E) q d) eqn:R;try discriminate.
    destruct (B _ _ _ _ _ _ pos (under_binder _ _ _ _ _ _ _ _ _ pos H) _ _ (ex_intro _ _ R)) as [e [Y [[l Z] bound]]].
    exists (Pair (Atom CAbstraction) e);cbn [replace check graft code_size];rewrite Y;cbn [option_map];split;[reflexivity|].
    split;[eexists;cbn [check];rewrite Z;reflexivity|nia].
  - destruct d as [tag|dom [tag|df ds]];try discriminate.
    destruct (read_domain dom) as [xs|] eqn:X;try discriminate.
    destruct (check selected f E (arrow xs q) df) eqn:Q,(check_args (check selected u E) xs ds) eqn:R;try discriminate.
    destruct (IHf _ _ _ _ _ _ pos H _ _ (ex_intro _ _ Q)) as [g [Y [[l Z] bound]]].
    destruct (map_args _ _ _ _ (IHu _ _ _ _ _ _ pos H) pos _ _ (ex_intro _ _ R)) as [ys [U [[j J] L]]].
    exists (Pair dom (Pair g ys));cbn [replace graft code_size];rewrite X,Y,U;split;[reflexivity|].
    split;[eexists;cbn [check];rewrite X,Z,J;reflexivity|nia].
Qed.

Fixpoint select xs ds q :=
  match xs,ds with
  | y::ys,Pair d rest=>if same_token q y then Some d else select ys rest q
  | _,_=>None end.
Lemma select_checked read xs ds k (C:check_args read xs ds=Some k) q :
  In q xs -> exists d, select xs ds q=Some d /\ accepts read q d /\ code_size d<=code_size ds.
Proof.
  revert ds k C;induction xs as [|x xs IH];intros ds k C I;[contradiction|].
  destruct ds as [tag|d rest];[discriminate|];cbn [check_args] in C.
  destruct (read x d) eqn:D,(check_args read xs rest) eqn:R;try discriminate.
  cbn [select];destruct (same_token q x) as [->|N].
  - exists d;split;[reflexivity|split;[now exists n|cbn;lia]].
  - destruct (IH _ _ R ltac:(cbn in I;intuition congruence)) as [s [E [O L]]].
    exists s;repeat split;auto;cbn;lia.
Qed.
Definition top_bank {n} xs ds : bank (S n) :=
  fin_match (select xs ds) (fun _ _=>Some (Atom CVar)).
Fixpoint frames {n} (suffix:list (list token)) (E:testenv n) : testenv (length suffix+n) :=
  match suffix with []=>E | xs::rest=>fin_match (member xs) (frames rest E) end.
Fixpoint banks {n} (suffix:list (list token)) (B:bank n) : bank (length suffix+n) :=
  match suffix with []=>B|_::rest=>lift_bank (banks rest B) end.
Lemma code_positive c : 1<=code_size c.
Proof. destruct c;cbn;lia. Qed.
Fixpoint lifted {n} (k:nat) (u:Term nat n) : Term nat (k+n) :=
  match k with 0=>u|S j=>shift (lifted j u) end.
Fixpoint lift_code k c : option code := match k with
  | 0=>Some c | S j=>match lift_code j c with Some t=>raw_rename S t|None=>None end end.
Lemma lift_code_exact n k (u:Term nat n) :
  lift_code k (encode_term u)=Some (encode_term (lifted k u)).
Proof. induction k;cbn [lifted lift_code];[reflexivity|rewrite IHk;apply raw_shift_encode]. Qed.
(** The only syntax input for the new operand is its original unshifted code. *)
Definition cut_codes {n} (suffix:list (list token)) (b:Term nat (length suffix+S n))
    (u:Term nat n) xs ds q db : option (code*code) :=
  match lift_code (length suffix) (encode_term u) with
  | Some v=>match raw_replace (ArithmeticCheckerOperations.replacement (length suffix) v) (encode_term b),
                  graft b (banks suffix (top_bank xs ds)) q db with
      | Some y,Some d=>Some (y,d)|_,_=>None end
  | None=>None end.

(** Addition in the scope of the raw variable map is aligned explicitly. *)
Fixpoint insertion {n} (suffix:list (list token)) (u:Term nat n) :
  Fin (length suffix+S n)->Term nat (length suffix+n) :=
  match suffix with []=>fin_match u (fun i=>var i)
  | _::fs=>transpose (insertion fs u) end.
Lemma insertion_images n fs (u:Term nat n) : forall i,
  ArithmeticCheckerOperations.replacement (length fs) (encode_term (lifted (length fs) u)) (fin_number i)=
    Some (encode_term (insertion fs u i)).
Proof.
  induction fs as [|xs fs IH];intros i.
  - dependent elimination i;reflexivity.
  - cbn [length];rewrite <-(ArithmeticCheckerOperations.replacement_binder _ _ _ (raw_shift_encode (lifted (length fs) u))).
    dependent elimination i;cbn [insertion transpose lift_replacement fin_number fin_match];[reflexivity|].
    rewrite IH;apply raw_shift_encode.
Qed.
Lemma insertion_supply selected n (u:Term nat n) E xs ds k
  (args:check_args (check selected u E) xs ds=Some k) fs :
  supplies selected (insertion fs u) (banks fs (top_bank xs ds))
     (frames fs (fin_match (member xs) E)) (frames fs E) (code_size ds).
Proof. induction fs.
  - intros i q;dependent elimination i;cbn [insertion frames banks top_bank fin_match].
    + intro I;apply select_checked with (k:=k);[exact args|now apply member_exact].
    + intro I;exists (Atom CVar);split;[reflexivity|split].
      * exists (mass q);cbn [check];now rewrite I.
      * apply code_positive.
  - apply under_binder;[apply code_positive|exact IHfs]. Qed.

Theorem cut_codes_checked selected n fs (b:Term nat (length fs+S n)) (u:Term nat n) E xs ds q db kb ku y
  (body:check selected b (frames fs (fin_match (member xs) E)) q db=Some kb)
  (args:check_args (check selected u E) xs ds=Some ku)
  (row:ArithmeticCheckerCoverageBase.computes ArithmeticCheckerProgram.Substitute
       [length fs;ArithmeticCheckerMeaning.enc (encode_term (lifted (length fs) u));
        ArithmeticCheckerMeaning.enc (encode_term b);ArithmeticCheckerMeaning.enc y]) :
  exists d,cut_codes fs b u xs ds q db=Some (y,d) /\
    y=encode_term (replace (insertion fs u) b) /\
    accepts (check selected (replace (insertion fs u) b) (frames fs E)) q d /\
    code_size d<=code_size ds*code_size db.
Proof.
  pose proof (ArithmeticCheckerSoundness.opcode_sound ArithmeticCheckerProgram.Substitute _ row) as S0.
  destruct S0 as [v [a [z [V [A [Z S0]]]]]].
  apply ArithmeticTreeCodes.encode_injective in V,A,Z;subst v a z.
  pose proof (raw_replace_encode b _ _ _ (insertion_images _ fs u)) as C.
  rewrite C in S0;injection S0 as <-.
  destruct (graft_checked selected b _ _ _ _ _ _ (code_positive ds)
    (insertion_supply selected _ u E xs ds ku args fs) q db (ex_intro _ _ body)) as [d [D [Oc L]]].
  exists d;unfold cut_codes;rewrite lift_code_exact,C,D;repeat split;auto.
Qed.
Print Assumptions weaken_exact.
Print Assumptions graft_checked.
Print Assumptions cut_codes_checked.

Theorem produced_substitution n fs (b:Term nat (length fs+S n)) (u:Term nat n) :
  ArithmeticCheckerCoverageBase.computes ArithmeticCheckerProgram.Substitute
    [length fs;ArithmeticCheckerMeaning.enc (encode_term (lifted (length fs) u));
     ArithmeticCheckerMeaning.enc (encode_term b);
     ArithmeticCheckerMeaning.enc (encode_term (replace (insertion fs u) b))].
Proof. eapply ArithmeticCheckerSubstitutionCoverage.substitution_coverage;
  [apply encoded_scoped|apply encoded_scoped|apply raw_replace_encode,insertion_images]. Qed.
Print Assumptions produced_substitution.
