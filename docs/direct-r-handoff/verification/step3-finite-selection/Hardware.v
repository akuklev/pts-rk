(** Original Hw syntax, de Bruijn arguments and both checkers on the same packet. *)
From Hw Require Syntax Hilbert Theories ProofCode.

Local Notation law := (Theories.hierarchy_formula (Syntax.Var 0) (Syntax.Var 1)).
Local Notation goal := (Syntax.All (Syntax.All law)).
Local Notation lines := (Hilbert.gen_certificate (Hilbert.gen_certificate
  (Hilbert.ax_certificate (Theories.HV (Syntax.Var 0) (Syntax.Var 1)) law) law)
  (Syntax.All law)).

Lemma original_packet :
  Theories.check_proof Theories.TH lines goal = true /\
  ProofCode.check_code_for Theories.TH goal
    (ProofCode.encode_packet_code (ProofCode.Packet Theories.TH goal lines)) = true.
Proof. split; [reflexivity | rewrite ProofCode.check_code_encode; reflexivity]. Qed.

Print Assumptions original_packet.
