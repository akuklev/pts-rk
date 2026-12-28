From Stdlib Require Import Arith.PeanoNat Lists.List Bool.
From PTSrk.PTS Require Import -(notations) Syntax.
From PTSrk.ExplicitPTS Require NetALU.
From PTSrk.ExplicitPTS Require Import NetWords NetBits Framing RAMInput Projection Paths Judgment
  TheoremFile CompactMachine CompactScope CompactRefinement CompactRecords RAMScope
  RAMCode RAMTree RAMLayout RAMFileLayout TreeEncoding TreeFramed
  RecordCodec RAMFrameLanes PRAMProgram NetAdd.
From PTSrk.ExplicitPTS.research Require Import RadixSerial.
Import ListNotations.

(** A singleton file has no earlier theorem to cite.  The correspondence
    below keeps the proof, the classifier and every end offset unchanged. *)

Lemma literal_only {n} (c : compact 0 n) :
  exists e : explicit n, c = inline e.
Proof.
  induction c as [n i|n r|n u [x ->] v [y ->]|n u [x ->] B v [y ->]|
                  n A B u [x ->] v [y ->]|n u [x ->] v [y ->] p|n i u IH].
  - exists (variable i). reflexivity.
  - exists (universe r). reflexivity.
  - exists (product x y). reflexivity.
  - exists (abstraction x B y). reflexivity.
  - exists (application A B x y). reflexivity.
  - exists (cast x y p). reflexivity.
  - inversion i.
Qed.

Lemma claim_offsets xs Q :
  RAMScope.represents xs Q <-> xs = emit 0 (claim_node Q) [].
Proof.
  pose proof (shaped (local_claim Q)) as [K Shape].
  rewrite claim_is_local in K, Shape.
  split.
  - intros [H T]. apply canonical_input.
    + exact Shape.
    + rewrite K. now apply framing_exact.
    + exact T.
  - intros ->. split.
    + rewrite <- K. eexists. now apply emit_parses.
    + apply emitted_tags.
Qed.

Definition singleton (e : explicit 0) (T : Term nat 0) :=
  TheoremFile.entry empty_file (inline e) T.

Lemma singleton_valid e T :
  checked_file (singleton e T) <-> Judgment.judgment Judgment.empty e T.
Proof.
  cbn [singleton checked_file]. unfold Judgment.judgment.
  split.
  - intros [_ [u [E K]]]. rewrite expand_inline in E.
    injection E as <-. now split.
  - intros [_ K]. split; [exact I|]. exists e. now rewrite expand_inline.
Qed.

Lemma singleton_node e T :
  library_node (encode_file (singleton e T)) =
    ternary Framing.entry (RAMInput.leaf emptyFile) (explicit_node e) (RAMScope.raw_node T).
Proof.
  assert (Names : forall i : Fin 0, absolute_names i = local_index i) by (intro i; inversion i).
  cbn [singleton encode_file library_node].
  rewrite (encode_ext (inline e) _ _ Names), (project_ext T _ _ Names).
  replace (project T local_index) with (prefix_tree T) by apply prefix_project.
  now rewrite encode_inline, proof_is_local, raw_is_local.
Qed.

Definition retag (a b : tag) (xs : list Framing.record) :=
  match xs with
  | Cell _ i :: Cell _ j :: tail => Cell (Some a) i :: Cell (Some b) j :: tail
  | _ => xs
  end.

Definition header (x y : bool) (a b : tag) i j tail :=
  Cell (if x then Some a else None) i :: Cell (if y then Some b else None) j :: tail.

Lemma header_exact x y i j tail :
  (exists n (F : file n),
    CompactRecords.represents (header x y Framing.entry emptyFile i j tail)
      (encode_file F) /\ checked_file F) <->
  (exists n (G : Judgment.context n) e T,
    RAMScope.represents (header x y Framing.judgment cEmpty i j tail)
      (sequent G e T) /\ Judgment.judgment G e T).
Proof.
  split.
  - intros [n [F [R H]]]. apply file_offsets in R.
    destruct F as [|n F c T]; [destruct x; discriminate|].
    destruct F; [|destruct y; discriminate].
    destruct (literal_only c) as [e ->].
    change (checked_file (singleton e T)) in H.
    change (header x y Framing.entry emptyFile i j tail =
      emit 0 (library_node (encode_file (singleton e T))) []) in R.
    rewrite singleton_node in R.
    destruct x; [|discriminate]. destruct y; [|discriminate].
    exists 0, Judgment.empty, e, T. split.
    + apply claim_offsets. exact (f_equal (retag Framing.judgment cEmpty) R).
    + now apply singleton_valid.
  - intros [n [G [e [T [R H]]]]]. apply claim_offsets in R.
    destruct G; [|destruct y; discriminate].
    destruct x; [|discriminate]. destruct y; [|discriminate].
    exists 1, (singleton e T). split.
    + apply file_offsets. rewrite singleton_node.
      exact (f_equal (retag Framing.entry emptyFile) R).
    + now apply singleton_valid.
Qed.

(** Reading the first two opcode words tests their six least significant
    bits. Every other bit is retained, including any nonzero high part. *)

Lemma records_cons op p i r ws :
  records (op::p::i::r::ws) = Cell (unpack op p r) i :: records ws.
Proof.
  unfold records.
  replace (length (op::p::i::r::ws) / 4) with (S (length ws / 4)).
  2: { change (1 + length ws / 4 = (1*4 + length ws) / 4).
       now rewrite Nat.div_add_l by discriminate. }
  cbn [seq map]. rewrite <- seq_shift, map_map.
  f_equal. apply map_ext. intro k. unfold row.
  rewrite Nat.mul_succ_r, (Nat.add_comm (4*k) 4), <- !Nat.add_assoc.
  reflexivity.
Qed.

Definition well_formed high payload reserved :=
  (high =? 0) && (payload =? 0) && (reserved =? 0).

Lemma unpack_header high p r :
  unpack (57 + high*64) p r =
    (if well_formed high p r then Some Framing.entry else None) /\
  unpack (56 + high*64) p r =
    (if well_formed high p r then Some emptyFile else None) /\
  unpack (48 + high*64) p r =
    (if well_formed high p r then Some Framing.judgment else None) /\
  unpack (40 + high*64) p r =
    (if well_formed high p r then Some cEmpty else None).
Proof. destruct high, p, r; repeat split; reflexivity. Qed.

Theorem matching_words a p i r b q j s ws :
  check_fixed_bank false 2
    ((57+a*64)::p::i::r::(56+b*64)::q::j::s::ws) =
  check_fixed_bank true 2
    ((48+a*64)::p::i::r::(40+b*64)::q::j::s::ws).
Proof.
  rewrite !check_fixed_bank_agrees. apply eq_true_iff_eq.
  rewrite !check_bank_exact. unfold accepts_words.
  destruct (unpack_header a p r) as [A [_ [C _]]].
  destruct (unpack_header b q s) as [_ [B [_ D]]].
  rewrite !records_cons, A, B, C, D.
  apply and_iff_compat_l. apply header_exact.
Qed.

(** The first and fifth words are inspected in little-endian order.
    A short word cannot match a six-bit prefix. *)

Definition bits57 := [true;false;false;true;true;true].
Definition bits56 := [false;false;false;true;true;true].
Definition bits48 := [false;false;false;false;true;true].
Definition bits40 := [false;false;false;true;false;true].

Definition dispatch (ws : list (list bool)) :=
  match ws with
  | a::p::i::r::b::tail =>
      if list_eq_dec Bool.bool_dec (firstn 6 a) bits57 then
        if list_eq_dec Bool.bool_dec (firstn 6 b) bits56 then
          (true, (bits48 ++ skipn 6 a)::p::i::r::(bits40 ++ skipn 6 b)::tail)
        else (false, ws)
      else (false, ws)
  | _ => (false, ws)
  end.

Lemma unaligned mode ws :
  RecordCodec.aligned ws = false -> check_fixed_bank mode 2 ws = false.
Proof.
  intro E. rewrite check_fixed_bank_agrees.
  destruct (check_bank mode ws) eqn:C; [|reflexivity].
  apply check_bank_exact in C. destruct C as [K _]. congruence.
Qed.

Lemma match_numbers a p i r b tail :
  check_fixed_bank true 2
    ((48+a*64)::p::i::r::(40+b*64)::tail) =
  check_fixed_bank false 2
    ((57+a*64)::p::i::r::(56+b*64)::tail).
Proof.
  destruct tail as [|q [|j [|s ws]]].
  1-3: rewrite !unaligned by reflexivity; reflexivity.
  symmetry. apply matching_words.
Qed.

Theorem dispatch_words ws :
  (let '(mode, result) := dispatch ws in
   check_fixed_bank mode 2 (map NetAdd.number result)) =
    check_fixed_bank false 2 (map NetAdd.number ws).
Proof.
  destruct ws as [|a [|p [|i [|r [|b tail]]]]]; try reflexivity.
  unfold dispatch.
  destruct (list_eq_dec _ (firstn 6 a) bits57) as [A|]; [|reflexivity].
  destruct (list_eq_dec _ (firstn 6 b) bits56) as [B|]; [|reflexivity].
  pose proof (firstn_skipn 6 a) as X. rewrite A in X.
  pose proof (firstn_skipn 6 b) as Y. rewrite B in Y.
  cbn [map]. rewrite <- X at 2. rewrite <- Y at 2.
  rewrite !NetALU.number_app.
  cbn [bits57 bits56 bits48 bits40 length].
  rewrite !(Nat.mul_comm (2^6)).
  apply match_numbers.
Qed.

(** This theorem concerns the Boolean specification. At the output of the
    common reader, ignore blank padding and keep the original bits in each
    word until dispatch. Physical scheduling and rule compilation are
    separate questions. *)

Definition word (t : NetWords.tree) :=
  match t with Blank => [] | _ => [RadixSerial.field t] end.

Lemma decode_words ts :
  map NetAdd.number (flat_map word ts) = flat_map RadixSerial.cell ts.
Proof.
  induction ts as [|t ts IH]; [reflexivity|].
  cbn [flat_map]. rewrite map_app, IH.
  destruct t; reflexivity.
Qed.

Definition switched input :=
  match front 2 input with
  | Pack (Answer t) =>
      let '(mode, result) := dispatch (flat_map word (NetWords.words t)) in
      check_fixed_bank mode 2 (map NetAdd.number result)
  | _ => false
  end.

Theorem serial_dispatch input : switched input = RadixSerial.decide false 2 input.
Proof.
  unfold switched, RadixSerial.decide.
  destruct (front 2 input) as [s t regs | | [ctrl t regs | t]]; try reflexivity.
  rewrite <- decode_words. apply dispatch_words.
Qed.

Print Assumptions matching_words.
Print Assumptions serial_dispatch.
