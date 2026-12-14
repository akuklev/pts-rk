(** Scalar costs at the marked dependent return. The two-factor prefix is
    charged to its two compact reads. The large chart observing the
    interchange contributes no term to the final Standard count. *)
From Stdlib Require Import Lists.List.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticFusedOuterRootPriceArithmetic ArithmeticHereditaryNormalSetup ArithmeticSourceSubstitutionPrefixModels
 ArithmeticFusedCompressedRead ArithmeticFusedReadPrefix ArithmeticStandardSubstitutionBudget ArithmeticCountedModelBounds.
Module ArithmeticFusedInterchangePrice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Opaque iterate.
Definition prefix_cost P hb ha:=ArithmeticStandardSubstitutionBudget.charge hb(ArithmeticCountedModelBounds.nodes(ArithmeticSourceSubstitutionPrefixModels.base P))ha.
Definition cost n y i z j:=ArithmeticFusedCompressedRead.price(ArithmeticFusedReadPrefix.slots Zero Zero Zero Zero Zero n y i z)j.
Lemma prefix G v P hb ha (bs:derives G(Le(syntax_bound P)(iterate 1150 v)))(bn:derives G(Le(normal_bound P)(iterate 1150 v)))
 (bb:derives G(Le hb(iterate 1150 v)))(ba:derives G(Le ha(iterate 1150 v))):derives G(Le(prefix_cost P hb ha)(iterate 1500 v)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(v) constr:(prefix_cost P hb ha) constr:(1500)
 [(constr:(syntax_bound P),constr:(1150),constr:(bs));(constr:(normal_bound P),constr:(1150),constr:(bn));
  (constr:(hb),constr:(1150),constr:(bb));(constr:(ha),constr:(1150),constr:(ba))].
Qed.
Lemma counted G v n y i z j (nn:derives G(Le n(iterate 1451 v)))(yy:derives G(Le y(iterate 1451 v)))
 (ii:derives G(Le i(iterate 1451 v)))(zz:derives G(Le z(iterate 1451 v)))(jj:derives G(Le j(iterate 1500 v))):
 derives G(Le(cost n y i z j)(iterate 1650 v)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(v) constr:(cost n y i z j) constr:(1650)
 [(constr:(n),constr:(1451),constr:(nn));(constr:(y),constr:(1451),constr:(yy));(constr:(i),constr:(1451),constr:(ii));
  (constr:(z),constr:(1451),constr:(zz));(constr:(j),constr:(1500),constr:(jj))].
Qed.
End ArithmeticFusedInterchangePrice.
Print Assumptions ArithmeticFusedInterchangePrice.prefix.
Print Assumptions ArithmeticFusedInterchangePrice.counted.
