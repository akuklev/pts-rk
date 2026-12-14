(** Independent specification of the binary framing and its two PTS outputs. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat.
From Hw Require Import Theories Syntax Hilbert ProofCode BinaryCodec EAInterpretation.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From CutTransfer Require Transfer.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require TransferBasis SumArithmeticSeed ZeroMarginLaws GraphCertificate.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

(* These functions name the original sentences and their two checkers directly. *)
Definition expected (m:nat) : list (N->bool) :=
 let ea := fun op=>check_code_for TEA(SumArithmeticSeed.formula_at op) in
 let rec := fun c=>check_code_for TH(ZeroMarginLaws.sentence c) in
 let atom := fun op=>check_code_for TH(RelativeSumLocal.sentence op) in
 [check_code_for TH(GraphCertificate.sentence m);
  ea equal;ea is_zero;ea order;ea next;ea power;ea plus;ea times;
  rec ZeroMarginLaws.add0;rec ZeroMarginLaws.addS;
  rec ZeroMarginLaws.mul0;rec ZeroMarginLaws.mulS;
  rec ZeroMarginLaws.exp0;rec ZeroMarginLaws.expS;
  atom equal;atom is_zero;atom order;atom next;atom power;atom plus;atom times;
  check_code_for TH RelativeSumLocal.subpairs;check_code_for TH RelativeSumLocal.covering].
Lemma slots_at m:map (TransferBasis.check m) TransferBasis.slots = expected m.
Proof. reflexivity. Qed.
Lemma slot_count m:length(expected m)=23.
Proof. reflexivity. Qed.

Lemma word_exact bs w rest: TransferBasis.parse_word bs=Some(w,rest) ->
 bs=TransferBasis.word_bits w++rest.
Proof.
 destruct bs as[|b bs];[discriminate|];destruct b;cbn [TransferBasis.parse_word].
 - destruct(parse_pos bs)as[[p tail]|]eqn:e;[|discriminate].
   intro h;inversion h;subst;cbn [TransferBasis.word_bits List.app];f_equal.
   exact(@pos_parse_sound _ _ _ e).
 - intro h;inversion h;reflexivity.
Qed.
Definition payload (words:list N):=concat(map TransferBasis.word_bits words).
Lemma all_words m ss bits:
 TransferBasis.check_words m ss bits=true <->
 exists ws, bits=payload ws /\ Forall2 (fun test w=>test w=true)(map(TransferBasis.check m)ss) ws.
Proof.
 revert bits;induction ss as[|s rest ih];intro bits.
 - split.
   + destruct bits;[intros _;exists [];split;[reflexivity|constructor]|discriminate].
   + intros[ws [rep valid]];inversion valid;subst;reflexivity.
 - cbn [TransferBasis.check_words map];split.
   + destruct(TransferBasis.parse_word bits)as[[w tail]|]eqn:e;[|discriminate].
     intro h;apply andb_true_iff in h as[one more];apply ih in more as[ws [rep good]].
     exists(w::ws);split;[rewrite(word_exact _ _ _ e),rep;reflexivity|constructor;assumption].
   + intros[ws [-> valid]];inversion valid;subst;cbn [payload map concat].
     rewrite TransferBasis.word_roundtrip;apply andb_true_iff;split;[assumption|].
     apply ih;eexists;split;[reflexivity|eassumption].
Qed.
Theorem exactly_23 code : TransferBasis.accepts code=true <->
 exists m ws, code_bits code=nat_bits m++payload ws /\
   Forall2 (fun test w=>test w=true) (expected m) ws /\ length ws=23.
Proof.
 unfold TransferBasis.accepts;split.
 - destruct(parse_nat(code_bits code))as[[m tail]|]eqn:e;[|discriminate].
   intros ok;apply all_words in ok as[ws [rep good]];rewrite slots_at in good.
   exists m,ws;split;[rewrite (@nat_parse_sound _ _ _ e),rep;reflexivity|].
   split;[exact good|].
   assert(len:forall (ts:list(N->bool)) xs,Forall2(fun test w=>test w=true) ts xs->length ts=length xs).
   { intros ts xs v;induction v;cbn;congruence. }
   rewrite <-(len _ _ good);reflexivity.
 - intros[m [ws [rep [good _]]]];rewrite rep,nat_parse_encode;apply all_words.
   exists ws;split;[reflexivity|now rewrite slots_at].
Qed.

Lemma no_extra m ss bits (ok:TransferBasis.check_words m ss bits=true) bit tail:
 TransferBasis.check_words m ss(bits++bit::tail)=false.
Proof.
 revert bits ok;induction ss as[|s ss ih];intros bits ok.
 - destruct bits;[reflexivity|discriminate].
 - cbn [TransferBasis.check_words] in ok|-*.
   destruct(TransferBasis.parse_word bits)as[[w rest]|]eqn:e;[|discriminate].
   apply andb_true_iff in ok as[one more];rewrite(word_exact _ _ _ e),<-app_assoc,
      TransferBasis.word_roundtrip,one,(ih _ more);reflexivity.
Qed.
Theorem trailing code bit tail (ok:TransferBasis.accepts code=true):
 TransferBasis.accepts(bits_code(code_bits code++bit::tail))=false.
Proof.
 unfold TransferBasis.accepts in *;rewrite code_bits_bits_code.
 destruct(parse_nat(code_bits code))as[[m rest]|]eqn:e;[|discriminate].
 rewrite(@nat_parse_sound _ _ _ e),<-app_assoc,nat_parse_encode;apply no_extra,ok.
Qed.
Theorem truncation pre bit rest (ok:TransferBasis.accepts(bits_code(pre++bit::rest))=true):
 TransferBasis.accepts(bits_code pre)=false.
Proof.
 destruct(TransferBasis.accepts(bits_code pre))eqn:e;[|reflexivity].
 pose proof(trailing (bits_code pre)bit rest e)as impossible.
 rewrite code_bits_bits_code,ok in impossible;discriminate.
Qed.

Lemma framed_count m ss ws : length ss<>length ws ->
 TransferBasis.check_words m ss (payload ws)=false.
Proof.
 revert ws;induction ss as[|s ss ih];intros[|w ws] diff;try (contradiction diff;reflexivity).
 - destruct w;reflexivity.
 - reflexivity.
 - cbn [TransferBasis.check_words payload map concat];rewrite TransferBasis.word_roundtrip.
   change (TransferBasis.check m s w && TransferBasis.check_words m ss (payload ws)=false).
   rewrite (ih ws) by (intro len;apply diff;cbn;congruence). apply andb_false_r.
Qed.
Theorem wrong_count m ws (wrong:length ws<>23):
 TransferBasis.accepts(bits_code(nat_bits m++payload ws))=false.
Proof.
 unfold TransferBasis.accepts;rewrite code_bits_bits_code,nat_parse_encode.
 apply framed_count;intro len;apply wrong;symmetry;exact len.
Qed.
Lemma unfinished m ss ws :
 TransferBasis.check_words m ss (payload ws++[true])=false.
Proof.
 revert ws;induction ss as[|s ss ih];intros[|w ws].
 - reflexivity.
 - destruct w;reflexivity.
 - reflexivity.
 - cbn [TransferBasis.check_words payload map concat];rewrite <-app_assoc,
      TransferBasis.word_roundtrip.
   change (TransferBasis.check m s w && TransferBasis.check_words m ss (payload ws++[true])=false).
   rewrite (ih ws);apply andb_false_r.
Qed.
Theorem incomplete_word m ws:
 TransferBasis.accepts(bits_code(nat_bits m++(payload ws++[true])))=false.
Proof. unfold TransferBasis.accepts;rewrite code_bits_bits_code,nat_parse_encode;apply unfinished. Qed.

Definition original_families (code:positive)(accepted:TransferBasis.accepts code=true):
 prod (forall phi, pi1_pred_sentenceb phi=true->Provable TEA(ea_superexp_translation phi)->
    sigT(fun m:nat=>sigT(fun stage:nat=>forall b,stage<=b ->
       {t:Term nat 0 | @typ nat RankSorts 0 ε t (Transfer.classifier phi m b)})))
  (forall phi, pi1_pred_sentenceb phi=true->Provable TEA(ea_double_superexp_translation phi)->
    sigT(fun stage:nat=>forall b,stage<=b ->
       {t:Term nat 0 | @typ nat RankSorts 0 ε t (Transfer.classifier phi 0 b)})) :=
 (fun phi legal src=>TransferBasis.compile code accepted false phi legal src,
  fun phi legal src=>projT2(TransferBasis.compile code accepted true phi legal src)).
Print Assumptions exactly_23.
Print Assumptions trailing.
Print Assumptions truncation.
Print Assumptions wrong_count.
Print Assumptions incomplete_word.
Print Assumptions original_families.
