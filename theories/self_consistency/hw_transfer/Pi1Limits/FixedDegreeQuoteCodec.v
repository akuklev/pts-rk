(** Finite syntax used only to select a standard witness in Rocq. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Export StructuralCodes CertificateSerialization NativeProofCodes CertificateEqualityOperations.
From ManuscriptWeakHead Require Export TaggedSyntax ScopedEvaluation.
Import NativeProofCodes.NativeProofCodes CertificateEqualityOperations.CertificateEqualityOperations.

Fixpoint write {n} (s:expr n) : code :=
 match s with
 | sort i => Pair(Atom TSort)(encode_nat i)
 | variable i => Pair(Atom TVar)(encode_nat(fin_number i))
 | product a b A B => Pair(Atom TPi)(Pair(encode_nat a)(Pair(encode_nat b)(Pair(write A)(write B))))
 | abstraction A t => Pair(Atom TLam)(Pair(write A)(write t))
 | application f u => Pair(Atom TApp)(Pair(write f)(write u))
 end.
Fixpoint read (c:code) n : option(expr n) :=
 match c with
 | Pair(Atom TSort)i => i <- decode_nat i ;; Some(sort i)
 | Pair(Atom TVar)i => i <- decode_nat i ;; j <- decode_fin n i ;; Some(variable j)
 | Pair(Atom TPi)(Pair a (Pair b (Pair A B))) =>
   a <- decode_nat a ;; b <- decode_nat b ;; x <- read A n ;; y <- read B (S n) ;; Some(product a b x y)
 | Pair(Atom TLam)(Pair A t) => x <- read A n ;; y <- read t (S n) ;; Some(abstraction x y)
 | Pair(Atom TApp)(Pair f u) => x <- read f n ;; y <- read u n ;; Some(application x y)
 | _ => None
 end.

Lemma roundtrip n (s:expr n) : read(write s)n=Some s.
Proof. induction s;cbn [write read];rewrite ?nat_roundtrip,?IHs1,?IHs2;cbn [bind];now rewrite ?fin_roundtrip. Qed.

Definition code_dec (x y:code) : {x=y}+{x<>y}.
Proof. decide equality;decide equality. Defined.
Definition expr_dec {n} (x y:expr n) : {x=y}+{x<>y}.
Proof.
 destruct(code_dec(write x)(write y)) as [p|p];[left|right;congruence].
 apply (f_equal(fun c=>read c n)) in p;rewrite !roundtrip in p;congruence.
Defined.

Definition term_dec {n}(x y:Term nat n) : {x=y}+{x<>y}.
Proof.
 destruct(term_eqb x y)eqn:E;[left;now apply term_eqb_correct|
 right;intros eqn;apply term_eqb_correct in eqn;congruence].
Defined.
Definition edge {n}(e:EqualityCode n)(A B:expr n) : option(conv A B).
Proof.
 destruct (Bool.bool_dec (equality_check e) true) as [checked|];[|exact None].
 destruct (term_dec(equality_source e)(erase A)) as [left|];[|exact None].
 destruct (term_dec(equality_target e)(erase B)) as [right|];[|exact None].
 exact(Some(exist _ e (conj checked(conj left right)))).
Defined.

Definition found {X}(o:option X) := exists x,o=Some x.
Lemma edge_ok n A B (p:@conv n A B) : found(edge(proj1_sig p) A B).
Proof.
 destruct p as [e [checked [l r]]];cbn [proj1_sig];unfold edge.
 destruct Bool.bool_dec;[|contradiction]. destruct term_dec;[|contradiction].
 destruct term_dec;[eexists;reflexivity|contradiction].
Qed.
