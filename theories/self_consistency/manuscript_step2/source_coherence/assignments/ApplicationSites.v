(** Compare an ambient substitution of an application classifier with an
    independently formed application result. The two computations of the
    transformed operand can be stored in different original checkers. *)
From Stdlib Require Import List.
From ManuscriptSourceAssignments Require ApplicationCut.
From ManuscriptErasedCutAgreement Require Agreement.
From ManuscriptUntaggedEquality Require InstanceSites InstanceModels Midpoint Family Sites ErasedCut CommonOutputs.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionInterchangeSetup ArithmeticCallArguments ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation input I op xs := (row (source_bound I) (source_table I) op xs).
Local Abbreviation raw W R := (model W R (Succ W)).

Theorem compare G I Q O Tag W R V H z P S K B D price n k
 u v lift body original x changed arg arg' other y arg_tag w left_tag a right_tag b N
 (e := Midpoint.sites Q Tag W R V H)
 (interchange : derives G (conditions I)) (orig : derives G (raw Q O))
 (space : derives G (Le (output_bound I) Q)) (inside : derives G (Le k n))
 (bs : derives G (input I Scope [Succ (Succ n);body]))
 (us : derives G (input I Scope [Succ n;u]))
 (vs : derives G (input I Scope [n;v]))
 (first : derives G (input I Substitute [Zero;u;body;original]))
 (ambient : derives G (input I Substitute [k;v;original;x]))
 (raised : derives G (input I Shift [Zero;v;lift]))
 (under : derives G (input I Substitute [Succ k;lift;body;changed]))
 (left_arg : derives G (input I Substitute [k;v;u;arg]))
 (right_arg : derives G (row Q O Substitute [k;v;u;arg']))
 (right_cut : derives G (row Q O Substitute [Zero;arg';other;y]))
 (sites : derives G (Sites.tables e)) (base : derives G (raw B D))
 (six : derives G (TypingProgram.model S D (Succ B) K)) (group : InstanceModels.group G z P N)
 (cover : derives G (Le (Midpoint.fee Q) W)) (site_width : derives G (Le W z))
 (rw : derives G (Le B z)) (sw : derives G (Le S z))
 (scope : derives G (row Q O Scope [n;arg])) (operand : derives G (Sites.site e n arg arg_tag w))
 (left_site : derives G (Sites.site e (Succ n) changed left_tag a))
 (right_site : derives G (Sites.site e (Succ n) other right_tag b))
 (projected : derives G (Sites.answer S K price (Succ n) a b)) :
 derives G (Family.family e (ArithmeticTermTowerBounds.iterate 3744 z) (N 3)
    (ArithmeticTermTowerBounds.iterate 3744 z) n x y).
Proof.
 pose (left_cut := ApplicationCut.application G I Q O n k u v lift body original x changed arg
   interchange orig space inside bs us vs first ambient raised under left_arg).
 pose (same := CommonOutputs.substitution _ _ _ _ _ _ _ _ _ _ orig (source_model _ _ interchange) right_arg left_arg).
 pose (right := ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _) same
   (eq_reflexivity _ _) (eq_reflexivity _ _) right_cut).
 exact (InstanceSites.result_family G Q O Tag W R V H z P S K B D price n arg arg_tag w
   changed left_tag a other right_tag b x y N Agreement.agrees orig sites base six group cover site_width rw sw
   scope left_cut right operand left_site right_site projected).
Qed.
Print Assumptions compare.
