(** At the newest variable of two extended contexts, the lifted cut acts
    on its classifier and preserves the variable tag. The independent
    source and target proofs can have different variable codes and children. *)
From Stdlib Require Import List.
From ManuscriptSourceAssignments Require BinderLookup TaggedLeaves.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticSubstitutionConstructors
 ArithmeticSubstitutionLower ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier
 ArithmeticNaturalInjectivity ArithmeticSuccessorDeductions ArithmeticOrderDeductions ArithmeticCallArguments ArithmeticCallCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation var := (unary TVar).

Theorem newest G B R V U Z S W T H d d' D E n k u v A C h x a b tag_arg p q
 (source : derives G (model B R (Succ B))) (scopes : derives G (model V U (Succ V)))
 (shifts : derives G (model Z S (Succ Z))) (dest : derives G (model W T (Succ W)))
 (sv : derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
 (vz : derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
 (zw : derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W))
 (kn : derives G (Le k n)) (domain_scope : derives G (row B R Scope [Succ n;A]))
 (operand_scope : derives G (row V U Scope [n;u])) (lifted : derives G (row Z S Shift [Zero;u;v]))
 (domain_cut : derives G (row B R Substitute [k;u;A;C]))
 (tagger : derives G (SubjectTags.model (Storage.ceiling Z) H))
 (left : derives G (row Z S Tree [TaggedLeaves.proof d (ext D A) a h p;tj d (ext D A) (var a) h]))
 (right : derives G (row Z S Tree [TaggedLeaves.proof d' (ext E C) b x q;tj d' (ext E C) (var b) x]))
 (lk : derives G (row Z S Lookup [ext D A;Zero;h])) (rk : derives G (row Z S Lookup [ext E C;Zero;x]))
 (la : derives G (row W T Natural [a;Zero])) (rb : derives G (row W T Natural [b;Zero]))
 (code : derives G (row W T Code [tag_arg]))
 (fits : derives G (Le (invoke Substitute [Succ k;tag_arg;var a;var a]) W)) :
 derives G (And (TaggedLeaves.tags Z H d (ext D A) a h p) (And (TaggedLeaves.tags Z H d' (ext E C) b x q)
  (And (row W T Substitute [Succ k;tag_arg;var a;var b]) (row W T Substitute [Succ k;v;h;x])))).
Proof.
 apply and_intro; [exact (TaggedLeaves.physical _ _ _ _ _ _ _ _ _ tagger left)|].
 apply and_intro; [exact (TaggedLeaves.physical _ _ _ _ _ _ _ _ _ tagger right)|].
 apply and_intro.
 - pose (same := ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ dest la rb).
   pose (written := ArithmeticSubstitutionConstructors.copy G true W T (Succ k) tag_arg a Zero dest code la
     (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _)) fits).
   eapply ArithmeticCallArguments.four_equal; [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |exact written].
   unfold unary; apply ArithmeticCallCongruence.pair_equal; [apply eq_reflexivity|exact same].
 - exact (BinderLookup.newest G B R V U Z S W T n k u v A C source scopes shifts dest sv vz zw
     kn domain_scope operand_scope lifted domain_cut D E h x lk rk).
Qed.
Print Assumptions newest.
