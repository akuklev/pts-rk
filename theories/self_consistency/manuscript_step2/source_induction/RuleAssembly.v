(** Reuse completed children for conversion, reflexivity, symmetry and
    transitivity. All source roots retain the literal input proof code. *)
From SourceInduction Require Export PacketRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation tree V R x j := (fact R (Succ V) Tree [x;j]).
Local Abbreviation U := (unary TSort).

Lemma from_decoded b G V R cap c d D t u A (vc:derives G (Le V cap)) (rc:derives G (Le R cap))
 (space:derives G (Le (capacity V) cap)) (M:derives G (model V R (Succ V)))
 (raw:derives G (tree V R c (label b d D t u A)))
 (fields:derives G (decoded V R d D t (right_term b t u) A)) : derives G (completed cap c (label b d D t u A)).
Proof.
 apply (with_rows _ _ _ _ _ _ _ _ _ fields); intros J f mv g reg x y data.
 rewrite completed_ren. destruct b; [eapply (write true J (rn f cap) (rn f V) (rn f R) (rn f c) (rn f d) (rn f D) (rn f t) (rn f u) (rn f A) g reg x y)|eapply (write false J (rn f cap) (rn f V) (rn f R) (rn f c) (rn f d) (rn f D) (rn f t) (rn f u) (rn f A) g reg x y)].
 all: first [exact (mv _ vc)|exact (mv _ rc)|exact (mv _ space)|moved mv M MM;exact MM|moved mv raw rr;exact rr|exact data].
Qed.

Lemma route b k G V R q out c d D t u A (step:6<=k)
 (M:derives G (model V R (Succ V))) (fits:derives G (Le V q))
 (budget:derives G (Le (ArithmeticTermTowerBounds.iterate k q) out))
 (raw:derives G (tree V R c (label b d D t u A)))
 (make:forall J f T,extends G J f -> derives J (model (rn f q) T (Succ (rn f q))) ->
   derives J (tree (rn f q) T (rn f c) (label b (rn f d) (rn f D) (rn f t) (rn f u) (rn f A))) ->
   derives J (decoded (rn f q) T (rn f d) (rn f D) (rn f t) (right_term b (rn f t) (rn f u)) (rn f A))):
 derives G (completed out c (label b d D t u A)).
Proof.
 pose proof (price k _ q q out step (reflexive G q) budget) as space.
 pose proof (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing k G q) budget) as qc.
 eapply (at_model G q); intros J f T mv bound target. rewrite completed_ren.
 moved mv raw source_tree. moved mv M sm.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv _ fits) sm target source_tree) as root.
 destruct b; [eapply (from_decoded true J (rn f q) T)|eapply (from_decoded false J (rn f q) T _ _ _ _ _ (rn f u))];
 first [exact (mv _ qc)|exact (transitive _ _ _ _ bound (mv _ space))|exact (mv _ space)|exact target|exact root|apply (make J f T mv target root)].
Qed.

Lemma reverse G V R d D t u A (p:derives G (decoded V R d D t u A)) : derives G (decoded V R d D u t A).
Proof. eapply (with_rows _ _ _ _ _ _ _ _ _ p); intros J f mv g reg x y r; rewrite decoded_ren.
 eapply emit; [exact (and_left _ _ _ (and_right _ _ _ r))|exact (and_left _ _ _ r)|exact (and_right _ _ _ (and_right _ _ _ r))]. Qed.
Lemma join G V R d D t u v A (p:derives G (decoded V R d D t u A)) (q:derives G (decoded V R d D u v A)):
 derives G (decoded V R d D t v A).
Proof. eapply (with_rows _ _ _ _ _ _ _ _ _ p); intros J f mv g reg x y r; rewrite decoded_ren.
 pose proof (mv _ q) as q'; rewrite decoded_ren in q'. eapply (with_rows _ _ _ _ _ _ _ _ _ q'); intros K h m g' reg' x' y' s; rewrite decoded_ren.
 eapply emit; [moved m (and_left _ _ _ r) left_tree; exact left_tree|exact (and_left _ _ _ (and_right _ _ _ s))|
  moved m (and_right _ _ _ (and_right _ _ _ r)) form; exact form]. Qed.
Lemma convert G V R c d D t A B g (raw:derives G (tree V R c (tj d D t B)))
 (p:derives G (decoded V R d D A B (U g))): derives G (decoded V R d D t t B).
Proof. eapply (with_rows _ _ _ _ _ _ _ _ _ p); intros J f mv h reg x y r; rewrite decoded_ren.
 moved mv raw source_tree. eapply emit; [exact source_tree|exact source_tree|exact (and_left _ _ _ (and_right _ _ _ r))]. Qed.

Definition shape7 := fst (snd (snd (snd (snd (snd (snd (snd all_layouts))))))).
Definition shape8 := fst (snd (snd (snd (snd (snd (snd (snd (snd all_layouts)))))))).
Definition shape9 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts))))))))).
Definition shape10 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts)))))))))).
Ltac open_rule sh :=
 intros G V R c cs f q out raw paid; rewrite actual;
 let src:=constr:(and_left _ _ _ raw) in
 let tree0:=constr:(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ raw))) in
 assert (M:derives G (model (rn f V) (rn f R) (Succ (rn f V)))) by
   (let X:=fresh in pose proof src as X; change (derives G (rename_formula f (model V R (Succ V)))) in X; rewrite model_rename in X;exact X);
 assert (root:derives G (tree (rn f V) (rn f R) (rn f c) (rn f (judgment sh)))) by
   (pose proof tree0 as row; change (derives G (rename_formula f (tree V R c (judgment sh)))) in row;
    rewrite fact_rename in row; exact row);
 pose proof (and_left _ _ _ paid) as fits; pose proof (and_left _ _ _ (and_right _ _ _ paid)) as budget;
 pose proof (and_right _ _ _ (and_right _ _ _ paid)) as kids.
Ltac pick_at f fits kids sh i name :=
 let js:=constr:(map (rn f) (subgoals sh)) in
 assert (sz:length js=length (subgoals sh)) by apply length_map;
 let H:=fresh in pose proof kids as H; rewrite <-sz in H;
 pose proof (select_child i js _ eq_refl _ _ _ _ _ fits H) as name; clear sz H.
Ltac read_moved b mv p :=
 let h:=fresh in pose proof (mv _ p) as h; rewrite pick_ren in h;
 cbn [right_term]; lazymatch b with false => eapply (read_child _ false _ _ _ _ _ Zero)|true => eapply (read_child _ true) end; [eassumption|exact h].

Theorem reflexivity_builder k (step:6<=k) : builder k original _ shape8.
Proof.
 open_rule shape8. pick_at f fits kids shape8 0 p.
 eapply (route true k); [exact step|exact M|exact fits|exact budget|exact root|].
 intros J h T mv dest src. read_moved false mv p.
Qed.
Theorem symmetry_builder k (step:6<=k) : builder k original _ shape9.
Proof.
 open_rule shape9. pick_at f fits kids shape9 0 p.
 eapply (route true k); [exact step|exact M|exact fits|exact budget|exact root|].
 intros J h T mv dest src. apply reverse. read_moved true mv p.
Qed.
Theorem transitivity_builder k (step:6<=k) : builder k original _ shape10.
Proof.
 open_rule shape10. pick_at f fits kids shape10 0 p. pick_at f fits kids shape10 1 s.
 eapply (route true k); [exact step|exact M|exact fits|exact budget|exact root|].
 intros J h T mv dest src. eapply (join _ _ _ _ _ _ (Var (h (f 5)))).
 - read_moved true mv p.
 - read_moved true mv s.
Qed.
Theorem conversion_builder k (step:6<=k) : builder k original _ shape7.
Proof.
 open_rule shape7. pick_at f fits kids shape7 1 p.
 eapply (route false k _ _ _ _ _ _ _ _ _ Zero); [exact step|exact M|exact fits|exact budget|exact root|].
 intros J h T mv dest src. eapply convert; [exact src|read_moved true mv p].
Qed.
Print Assumptions conversion_builder.
Print Assumptions reflexivity_builder.
Print Assumptions symmetry_builder.
Print Assumptions transitivity_builder.
