(** Connect the inverse witness theorem to an actual original Substitute row
    and an observation on its decoded output, for arbitrary scoped bodies. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ArithmeticCheckerSoundness ArithmeticCheckerMeaning
 ArithmeticCheckerCoverageBase ArithmeticCheckerOperations ArithmeticCheckerProgram ArithmeticTreeCodes.
From PTSrk.FiniteObservations Require Import FiniteObservations ObservationChecker.
From ObserverExpansion Require Import CollectChecked.
Import ListNotations.
Definition check_code selected n c E q d:=match decode_term c n with
 |Some t=>check selected t E q d|None=>None end.
Theorem collect_original selected n (A:Term nat n) (b:Term nat(S n)) (u:Term nat n) y E q d k
 (cut:ArithmeticCheckerCoverageBase.computes ArithmeticCheckerProgram.Substitute
 [0;ArithmeticCheckerMeaning.enc(encode_term u);ArithmeticCheckerMeaning.enc(encode_term b);ArithmeticCheckerMeaning.enc y])
 (observed:check_code selected n y E q d=Some k):
 y=encode_term(subst b u) /\ exists xs db ds h j,
 read_domain(encode_domain xs)=Some xs /\
 check_code selected (S n) (encode_term b) (fin_match(member xs) E) q db=Some h /\
 check_args (fun t w=>check_code selected n (encode_term u) E t w) xs ds=Some j /\
 h+j<=2*k /\ code_size db+3*mass q<=6*h /\code_size ds<=1+6*j /\
 let total:=mass q+(mass(arrow xs q)+h)+j in
 check_code selected n (encode_term(app(lam A b)u)) E q (Pair(encode_domain xs)(Pair(Pair(Atom CAbstraction)db)ds))=Some total /\ total<=6*k+1.
Proof.
 pose proof(ArithmeticCheckerSoundness.opcode_sound _ _ cut) as h.
 destruct h as [v[a[c[eu[eb[ey calc]]]]]].
 apply ArithmeticTreeCodes.encode_injective in eu,eb,ey;subst v a c.
 rewrite (ArithmeticCheckerOperations.replace_agreement (encode_term b) _ (substitution_environment(encode_term u))) in calc
 by apply ArithmeticCheckerOperations.replacement_zero.
 change(raw_subst(encode_term b)(encode_term u)=Some y) in calc;rewrite raw_subst_encode in calc;injection calc as <-.
 split;[reflexivity|]. unfold check_code in *;rewrite term_roundtrip in observed;rewrite !term_roundtrip.
 exact(CollectChecked.collect_checked selected n A b u E q d k observed).
Qed.
Print Assumptions collect_original.
