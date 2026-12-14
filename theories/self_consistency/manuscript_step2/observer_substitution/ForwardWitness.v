(** Executable forward contraction. Both the operand bank and the body proof
    are read from the supplied application witness. The only syntax result
    supplied by the caller is the numerical output of the original raw row. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram
 ArithmeticCheckerCoverageBase ArithmeticCheckerMeaning ArithmeticCheckerSoundness ArithmeticCheckerOperations
 ArithmeticTreeCodes CodeSubstitution.
From PTSrk.FiniteObservations Require Import FiniteObservations ObservationChecker.
From ObserverSubstitution Require Import WitnessGraft.
Import ListNotations.

Definition contract {n} (b:Term nat (S n)) q (proof:code) : option code :=
 match proof with
 | Pair dom (Pair (Pair (Atom CAbstraction) db) ds) =>
     match read_domain dom with
     | Some xs => graft b (top_bank xs ds) q db
     | None => None
     end
 | _ => None
 end.

Theorem checked selected n (A u:Term nat n) (b:Term nat (S n)) E q proof k output
 (cut:ArithmeticCheckerCoverageBase.computes ArithmeticCheckerProgram.Substitute
   [0;ArithmeticCheckerMeaning.enc (encode_term u);ArithmeticCheckerMeaning.enc (encode_term b);output])
 (seen:check selected (app (lam A b) u) E q proof=Some k) :
 output=ArithmeticCheckerMeaning.enc (encode_term (subst b u)) /\
 exists d, contract b q proof=Some d /\ accepts (check selected (subst b u) E) q d /\
           code_size d<=code_size proof*code_size proof.
Proof.
 pose proof (ArithmeticCheckerSoundness.opcode_sound _ _ cut) as H.
 destruct H as [v [src [y [V [B [Y raw]]]]]].
 apply ArithmeticTreeCodes.encode_injective in V,B;subst v src.
 pose proof (raw_replace_encode b _ _ _ (insertion_images n [] u)) as actual.
 change (raw_replace (ArithmeticCheckerOperations.replacement 0 (encode_term u)) (encode_term b)=Some (encode_term (subst b u))) in actual.
 rewrite actual in raw;injection raw as <-. split;[exact (eq_sym Y)|].
 destruct proof as [tag|dom [tag|df ds]];cbn [check] in seen;try discriminate.
 destruct (read_domain dom) as [xs|] eqn:D;try discriminate.
 destruct df as [tag|[tag|x y] db];try discriminate;destruct tag;try discriminate.
 destruct (check selected b (fin_match (member xs) E) q db) as [h|] eqn:B;try discriminate.
 destruct (check_args (check selected u E) xs ds) as [j|] eqn:J;try discriminate.
 destruct (graft_checked selected b _ _ _ _ _ _ (code_positive ds)
   (insertion_supply selected n u E xs ds j J []) q db (ex_intro _ _ B)) as [d [write [ok bound]]].
 exists d;cbn [contract];rewrite D;split;[exact write|split;[exact ok|cbn [code_size];nia]].
Qed.
Print Assumptions checked.
