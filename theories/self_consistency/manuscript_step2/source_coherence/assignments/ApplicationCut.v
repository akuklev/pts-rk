(** The original classifier of an application is a top substitution. When
    an ambient cut crosses it, the original substitution-interchange law
    constructs the left top-substitution row for the transformed argument. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionInterchange ArithmeticSubstitutionInterchangeSetup
 ArithmeticSubstitutionInterchangeSyntax ArithmeticModelCarrier ArithmeticOrderDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup.
Local Abbreviation graph P op xs := (fact (source_table P) (Succ (source_bound P)) op xs).

Theorem application G P Q O n k operand replacement lifted body original result changed argument
 (funds : derives G (conditions P)) (dest : derives G (model Q O (Succ Q)))
 (room : derives G (Le (output_bound P) Q)) (inside : derives G (Le k n))
 (family_scope : derives G (graph P Scope [Succ (Succ n);body]))
 (operand_scope : derives G (graph P Scope [Succ n;operand]))
 (replacement_scope : derives G (graph P Scope [n;replacement]))
 (compute : derives G (graph P Substitute [Zero;operand;body;original]))
 (ambient : derives G (graph P Substitute [k;replacement;original;result]))
 (raise : derives G (graph P Shift [Zero;replacement;lifted]))
 (under_binder : derives G (graph P Substitute [Succ k;lifted;body;changed]))
 (argument_cut : derives G (graph P Substitute [k;replacement;operand;argument])) :
 derives G (fact O (Succ Q) Substitute [Zero;argument;changed;result]).
Proof.
 pose (row := ArithmeticSubstitutionInterchange.source_interchange G P n Zero k operand replacement lifted
   body original result changed argument funds (zero _ _) inside family_scope operand_scope replacement_scope
   compute ambient raise under_binder argument_cut).
 exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ room (output_model _ _ funds) dest row).
Qed.
Print Assumptions application.
