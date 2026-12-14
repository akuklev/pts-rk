(** One fixed number of exponentiations also covers all six table numbers.
    This price is independent of the recursion index and pass degree. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticFiniteSetActions ArithmeticTermTowerBounds.
From ManuscriptFixedPass Require Import Resources.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Definition envelope z:=Add(cap(Succ(small z)))(Add(cap(Succ(scratch z)))
 (Add(cap(Succ(service z)))(Add(cap(Succ(store z)))(Add(cap(Succ(counts z)))(cap(Succ(support z))))))).
Definition levels:=ArithmeticTermTowerBounds.height(envelope(Var 0)).
Theorem budget G z:derives G(Le(envelope z)(ArithmeticTermTowerBounds.iterate levels z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (envelope(Var 0)) G (fun _=>z) z
   (fun _=>reflexive G z))as bound.
 change (derives G(Le(subst_term(fun _=>z)(envelope(Var 0)))(ArithmeticTermTowerBounds.iterate levels z)))in bound.
 unfold envelope,cap,ArithmeticFiniteSetActions.capacity in bound;cbn [subst_term] in bound;
 rewrite small_sub,scratch_sub,service_sub,store_sub,counts_sub,support_sub in bound;exact bound.
Qed.
Print Assumptions budget.
