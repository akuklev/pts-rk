(** Give every finite tree one binary interpretation. An empty word denotes
    zero. A nonempty word begins with a sentinel; each remaining cell
    contributes zero if empty, one otherwise. Both consumers see this word. *)
From Stdlib Require Import Lists.List Bool.Bool NArith PArith.Pnat.
From DirectWitness Require Import Machine.
From DirectBinary Require Import Dictionary Unpack Parse.
Import ListNotations.

Definition digit t := match t with tip=>false | fork _ _=>true end.
Fixpoint elements t := match t with tip=>[] | fork d rest=>d::elements rest end.
Lemma elements_sequence t : sequence (fun x=>x) (elements t)=t.
Proof. induction t; cbn; congruence. Qed.

(* In a nonempty counter the last loop iteration selects yes at the
   original environment, independently of the payload and loop history. *)
Lemma branch_on_tree yes no t :
 run (choose Id yes no) t = run (if digit t then yes else no) t.
Proof. destruct t; reflexivity. Qed.
Definition push_bit := Both (Then Head (choose Id one Nil)) Tail.
Definition push := Both Head Tail.
Definition clean := Then (Both Id Nil)
 (Then (each push_bit) (Then (Both Id Nil) (each push))).
(* Clamp the outer loop to one iteration before running the two list
   passes, including in the strict extracted evaluator. *)
Definition normalize := choose (nonzero Id) (Then Tail (Then clean (Both one Id))) Nil.
Lemma nonempty_bit t : run (nonzero Id) t=bitcell (digit t).
Proof. destruct t;reflexivity. Qed.

Lemma scan_bits xs acc :
 run (each push_bit) (fork (sequence (fun x=>x) xs) (bits acc)) =
 bits (rev_append (map digit xs) acc).
Proof.
 rewrite (each_ok tree xs (fun x=>x) push_bit (fun s t=>digit t::s) bits).
 - revert acc;induction xs; intro; cbn;auto.
 - intros t s. change (fork (run (choose Id one Nil) t) (bits s) = bits (digit t::s)).
   rewrite branch_on_tree. destruct t;reflexivity.
Qed.
Lemma reverse_bits xs acc :
 run (each push) (fork (bits xs) (bits acc)) = bits (rev_append xs acc).
Proof.
 rewrite (each_ok bool xs bitcell push (fun s t=>t::s) bits).
 - revert acc;induction xs;intro;cbn;auto.
 - reflexivity.
Qed.
Lemma clean_ok t : run clean t=bits(map digit(elements t)).
Proof.
 unfold clean; change (run (each push) (fork (run (each push_bit) (fork t (bits []))) (bits []))=bits(map digit(elements t))).
 rewrite <-(elements_sequence t) at 1.
 rewrite scan_bits,reverse_bits,!rev_append_rev,!app_nil_r,rev_involutive;reflexivity.
Qed.

Definition append_bit (p:positive) b := if b:bool then xI p else xO p.
Definition value t := match t with tip=>0 | fork _ tail=>
 Pos.to_nat (fold_left append_bit (map digit (elements tail)) xH) end.
Lemma accumulated bs : forall p rest,
 digits_pos (fold_left append_bit bs p) rest = digits_pos p (bs++rest).
Proof. induction bs;intros;cbn;[reflexivity|]. rewrite IHbs. destruct a; reflexivity. Qed.
Theorem total t : run normalize t = Dictionary.number (value t).
Proof.
 unfold normalize. rewrite (choose_ok _ _ _ _ _ (nonempty_bit t)). destruct t as [|d tail];[reflexivity|].
 change (fork (num 1) (run clean tail) = bits (digits (value (fork d tail)))).
 rewrite clean_ok. unfold value,digits. change (fork (num 1) (bits (map digit (elements tail))) =
 bits (match N.of_nat (N.to_nat (Npos (fold_left append_bit (map digit (elements tail)) xH))) with
 | N0 => [] | Npos p => digits_pos p [] end)).
 rewrite N2Nat.id,accumulated,app_nil_r. reflexivity.
Qed.

Lemma positive_word p : forall rest, exists tail, digits_pos p rest=true::tail.
Proof. induction p;intros; cbn;[apply IHp|apply IHp|eauto]. Qed.
Lemma payload bs : map digit(elements(bits bs))=bs.
Proof. induction bs;[reflexivity|destruct a;cbn [bits sequence elements map digit bitcell encode_bool num] in *;congruence]. Qed.
Theorem fixed n : run normalize (Dictionary.number n)=Dictionary.number n.
Proof.
 unfold Dictionary.number,digits. destruct (N.of_nat n) as [|p]; [reflexivity|].
 destruct (positive_word p []) as [bs E];rewrite E.
 change (fork (num 1)(run clean (bits bs))=fork (num 1)(bits bs)).
 now rewrite clean_ok,payload.
Qed.

Definition read_number := Then normalize integer.
Definition read_source := Then normalize Parse.parser.
Theorem number_at t : run read_number t=num(value t).
Proof. change (run integer (run normalize t)=num(value t));rewrite total;apply integer_ok. Qed.
Theorem source_at t c : Parse.BC.decode (value t)=Some c ->
 run read_source t=DirectBinder.Cursor.raw c.
Proof. intro H;change (run Parse.parser (run normalize t)=DirectBinder.Cursor.raw c);rewrite total;apply parse_selected,H. Qed.
Lemma standard_number n : run read_number (Dictionary.number n)=num n.
Proof. change (run integer (run normalize (Dictionary.number n))=num n);rewrite fixed;apply integer_ok. Qed.
Lemma standard_source n : run read_source (Dictionary.number n)=run Parse.parser (Dictionary.number n).
Proof. change (run Parse.parser (run normalize (Dictionary.number n))=run Parse.parser (Dictionary.number n));rewrite fixed;reflexivity. Qed.
Print Assumptions total.
Print Assumptions fixed.
Print Assumptions number_at.
Print Assumptions source_at.
