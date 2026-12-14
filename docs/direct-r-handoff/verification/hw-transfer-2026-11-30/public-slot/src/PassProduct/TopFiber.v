(** The repaired right premise for a product whose new domain is the
    universe at the original fiber grade and whose new fiber is variable zero. *)
From SubstitutionBinders Require Import Ops.
From ParallelDigit Require Funds Rows TopRows TopRaw.
From LocalLookup Require PassOne LogWidth.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors
 ArithmeticScopeConstructors ArithmeticContextConstructors ArithmeticShiftConstructors
 ArithmeticLookupConstructors ArithmeticModelCarrier ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation wide := LogWidth.wide.
Local Abbreviation U := (unary TSort).
Local Abbreviation top := (unary TVar (nc 0)).
Local Abbreviation ctx := (binary GExtend).
Local Abbreviation mem M W := (Projected.member M (Succ W)).

Theorem repair G b i R S M d D n s a av k kv (V:=wide b i) (W:=wide b (Succ i))
 (floor:derives G (Le (numeral 5) b))
 (sm:derives G (model V R (Succ V))) (dm:derives G (model W S (Succ W)))
 (pt:derives G (Projected.model W S M))
 (depth:derives G (fact R (Succ V) Natural [d;n]))
 (next:derives G (fact R (Succ V) Natural [s;Succ n]))
 (context_row:derives G (fact R (Succ V) Context [n;D]))
 (domain_grade:derives G (fact R (Succ V) Natural [a;av]))
 (fiber_grade:derives G (fact R (Succ V) Natural [k;kv]))
 (domain_typed:derives G (mem M W (tj d D (U k) (U a)))):
 derives G (mem M W (tj s (ctx D (U k)) top (U k))).
Proof.
 pose (bound := fun op xs j (h:derives G (fact R (Succ V) op xs)) =>
   ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G R (Succ V) op xs j h)).
 pose (bd := bound _ _ 0 depth). pose (bn := bound _ _ 1 depth).
 pose (bs := bound _ _ 0 next). pose (bD := bound _ _ 1 context_row).
 pose (ba := bound _ _ 0 domain_grade). pose (bav := bound _ _ 1 domain_grade).
 pose (bk := bound _ _ 0 fiber_grade).
 pose (lift := fun op xs => ArithmeticModelCarrier.original_fact G V W R S op xs
   (PassOne.later G b i) sm dm).
 pose (cg := lift _ _ fiber_grade).
 assert (scope:derives G (fact S (Succ W) Scope [n;U k])).
 { eapply (ArithmeticScopeConstructors.leaf G false); [exact dm|exact cg|apply eq_reflexivity|unfold W; Funds.rawprice]. }
 assert (raw_ext:derives G (fact S (Succ W) Context [Succ n;ctx D (U k)])).
 { eapply ArithmeticContextConstructors.extension; [exact dm|exact (lift _ _ context_row)|exact scope|unfold W; Funds.rawprice]. }
 pose (code := TopRaw.context_code G b i V R n D W S sm dm context_row bD (reflexive G W)).
 assert (shifted:derives G (fact S (Succ W) Shift [Zero;U k;U k])).
 { eapply (ArithmeticShiftConstructors.copy G false); [exact dm|exact cg|apply eq_reflexivity|unfold W; Funds.rawprice]. }
 assert (lookup:derives G (fact S (Succ W) Lookup [ctx D (U k);Zero;U k])).
 { eapply ArithmeticLookupConstructors.zero; [exact dm|exact code|exact shifted|unfold W; Funds.rawprice]. }
 assert (zero_row:derives G (fact S (Succ W) Natural [nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero; [exact dm|unfold W; Funds.rawprice]. }
 pose (extension := Rows.extend G b i S M d D n s (U k) a av dm pt
   ltac:(Funds.fields) (lift _ _ depth) (lift _ _ context_row) scope
   (lift _ _ domain_grade) (lift _ _ next) domain_typed).
 apply (TopRows.variable G b i S M s (ctx D (U k)) (Succ n) Zero (nc 0)
   Zero (U k) dm pt ltac:(Funds.fields) (lift _ _ next) raw_ext zero_row lookup).
 - apply ArithmeticSuccessorDeductions.successor_monotone, zero.
 - exact extension.
Qed.

Print Assumptions repair.
