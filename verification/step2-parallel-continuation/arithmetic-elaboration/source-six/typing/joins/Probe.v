(** Compatibility with the literal registered constructors and the
    original source cap packet passed by the elaboration caller. *)
From ManuscriptSourceSix Require Import FormationJoin SortClassifier.
From ManuscriptSourceTyping Require FormationSites Faithful.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Goal forall Q R H d C X k cf A h g,
 Faithful.formed Q R H d C X k cf A h g=PhysicalConversion.formed Q R H d C X k cf A h g.
Proof. reflexivity. Qed.
Theorem actual G e k r n D E p A g V H L K
 (tags:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (old:derives G(SourceCapPacket.packet e n(SubjectTags.node k r)))
 (new:derives G(FormationSites.linked(e 0)(e 2)k r V H L K n D E p A g)):
 derives G(TypingGoal.payload e V H L K n D E(SubjectTags.node k r)A g).
Proof. exact(FormationJoin.from_packet G e V H L K n D E _ _ _ p A g tags old new). Qed.
Print Assumptions actual.
Print Assumptions SortClassifier.from_index.
