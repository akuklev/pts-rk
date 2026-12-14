From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.FiniteObservations Require ObservationChecker FiniteObservations.
From ManuscriptObservationCost Require Import Envelope.
From ObserverExpansion Require MeasuredQuote.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Definition priced_original G V R m H K b a E t q d
 (original:derives G(ObservationProgram.model V R m H))
 (cost:derives G(CostProgram.model(width V) K))
 (row:derives G(fact H(Succ V)(op false b)[a;E;t;q;d]))
 (formation:derives G(fact H(Succ V)(op true b)[q])):derives G(measured V K b q d):=
 original_weight G V R m H K b a E t q d original cost row formation.
Definition native_written a n (t:Term nat n) E q d k
 (ok:ObservationChecker.check a t E q d=Some k):
 MeasuredQuote.certified(wt true(literal(ObservationChecker.encode_token q))(literal d)
 (numeral(FiniteObservations.mass q))(numeral k)):=MeasuredQuote.weight a n t E q d k ok.
Definition native_children a n (t:Term nat n) E qs ds k
 (ok:ObservationChecker.check_args (ObservationChecker.check a t E) qs ds=Some k):
 MeasuredQuote.certified(wt false(literal(ObservationChecker.encode_domain qs))(literal ds)
 (numeral(list_sum(map FiniteObservations.mass qs)))(numeral k)):=
 MeasuredQuote.args_weight _(MeasuredQuote.weight a n t E) qs ds k ok.
Print Assumptions priced_original.
Print Assumptions native_written.
Print Assumptions native_children.
Print Assumptions MeasuredQuote.token_mass.
Print Assumptions MeasuredQuote.all_domain.
Print Assumptions Formation.original_mass.
Print Assumptions ObservationTotal.original_handler.
Print Assumptions CostBounds.mass_bounds.
Print Assumptions CostBounds.weight_bounds.
Print Assumptions CostBounds.accepted_bounds.
Print Assumptions Envelope.output_calls.
Print Assumptions Envelope.allocate.
