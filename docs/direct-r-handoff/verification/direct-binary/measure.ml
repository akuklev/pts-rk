let () =
  let bottom, b = Pilot.stats Pilot.ArithmeticCheckerProgram.BottomQuery in
  let proof, p = Pilot.stats Pilot.ArithmeticCheckerProgram.ProofQuery in
  let i, s = Pilot.sizes in
  let ((old_ok, new_ok), parsed) = Pilot.specimen () in
  Printf.printf "{\"bottom_entries\":%d,\"proof_entries\":%d,\"bottom_exact\":%b,\"proof_exact\":%b,\"identity_bits\":%d,\"specimen_bits\":%d,\"source_checked\":%b,\"output_checked\":%b,\"parsed\":%b}\n"
    bottom proof b p i s old_ok new_ok parsed
