(** An original four-child packet before substitution suffices for the
    returned body at the caller's classifier, with its original grades. *)
From SubstitutionBinders Require Import Ops.
From NormalEntry Require Import Schema.
From TreePilot Require Complete.
From ParallelDigit Require Spine.
From SelectedOriginal Require Fields.
From RetainedCut Require Cut Strict.
From LocalLookup Require PassMatchedBeta PassFormedApp PassInstance PassCallee PassOne
  AppGuards ProjectionRows StoredRows LogWidth PublicWidth.
From PublicBeta Require ObservedBody.
From PTSrk.SelfConsistency Require Import ArithmeticProjectedRawInput ArithmeticTermTowerBounds
 ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation ap := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation rn := rename_term.
Local Abbreviation mem M W := (Projected.member M (Succ W)).
Local Abbreviation width v i := (LogWidth.wide (PublicWidth.base v) i).

Definition inputs Q R M d D n ds A B t x ac av bc bv :=
 Fields.packet (Strict.frame Q R M) (Strict.vector d D n ds A B t x ac bc av bv).

Lemma inputs_ren Q R M d D n ds A B t x ac av bc bv f :
 rename_formula f (inputs Q R M d D n ds A B t x ac av bc bv) =
 inputs (rn f Q) (rn f R) (rn f M) (rn f d) (rn f D) (rn f n) (rn f ds)
        (rn f A) (rn f B) (rn f t) (rn f x) (rn f ac) (rn f av) (rn f bc) (rn f bv).
Proof. unfold inputs. rewrite Fields.packet_ren. reflexivity. Qed.

Section Contract.
Context (G : list formula) (v i Q K N R S M d D n ds A B f u t x C Y ac av bc bv H P : term).
Let V := width v i.
Let W := width v (Succ i).
Let red := ap (lam A t) x.
Context (small : derives G (model Q K (Succ Q))) (proj : derives G (Projected.model Q K N))
 (paid : derives G (Le Q (ArithmeticTermTowerBounds.iterate 221 v)))
 (kids : derives G (inputs Q K N d D n ds A B t x ac av bc bv))
 (source_model : derives G (model V R (Succ V))) (dest : derives G (model W S (Succ W)))
 (tab : derives G (Projected.model W S M))
 (app : derives G (AppGuards.packet V R d D f u C n A B))
 (size : derives G (Le red V)) (scope : derives G (fact S (Succ W) Scope [n;red]))
 (end_scope : derives G (fact S (Succ W) Scope [n;Y]))
 (phys : derives G (model H P (Succ H))) (fired : derives G (fact P (Succ H) Substitute [Zero;x;t;Y]))
 (oldarg : derives G (mem M W (tj d D u A))) (compare : derives G (mem M W (ej d D u x A))).

Lemma at_value Z (value : ArithmeticProjectedRawInput.value G V n Zero x B Z) :
 derives G (And (mem M W (tj d D Y C)) (mem M W (ej d D red Y C))).
Proof.
 set (env := Strict.frame Q K N).
 set (z := Strict.vector d D n ds A B t x ac bc av bv).
 pose proof value as observed. destruct observed as [L lm family sc bound].
 pose (outputs := ObservedBody.both G env z H P _ L Y Z small proj kids phys lm fired family).
 pose (bill := Cut.ceiling G v (Succ i) Q paid).
 pose (new_body := StoredRows.retrieve _ _ _ _ _ _ (and_left _ _ _ outputs) dest tab bill).
 assert (before : derives G (Le Q V)).
 { eapply transitive; [exact paid|]. eapply transitive; [|apply PassOne.first].
   unfold PublicWidth.base. apply ArithmeticTermTowerBounds.height_monotone. lia. }
 pose (to_old := fun op xs (h : derives G (fact K (Succ Q) op xs)) =>
   ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ before small source_model h).
 pose (to_dest := fun j (h : derives G (mem N Q j)) =>
   ProjectionRows.transport _ _ _ _ _ _ _ _ small proj dest tab
     (transitive _ _ _ _ before (PassOne.later G (PublicWidth.base v) i)) h).
 pose (raw_rows := and_left _ _ _ kids). pose (rows := and_right _ _ _ kids).
 destruct (PassMatchedBeta.at_value G (PublicWidth.base v) i R S M d D n ds
   A B f u t x C Z Y ac av bc bv P H (PublicWidth.clock_floor G v) source_model dest tab app
   (to_old _ _ ltac:(slot 8 raw_rows)) (to_old _ _ ltac:(slot 6 raw_rows))
   (to_old _ _ ltac:(slot 7 raw_rows)) size scope end_scope value phys fired
   (to_dest _ ltac:(slot 0 rows)) (to_dest _ ltac:(slot 1 rows))
   (to_dest _ ltac:(slot 2 rows)) oldarg (to_dest _ ltac:(slot 3 rows)) compare)
   as [edge cast].
 exact (and_intro _ _ _ (cast new_body) edge).
Qed.
End Contract.
Print Assumptions at_value.

(** Eliminate the computed family instance in object EA. The endpoint only
    mentions the observed body and the caller's original classifier. *)
Theorem public G v i Q K N R S M d D n ds A B f u t x C Y ac av bc bv H P
 (V := width v i) (W := width v (Succ i)) (red := ap (lam A t) x)
 (small : derives G (model Q K (Succ Q))) (proj : derives G (Projected.model Q K N))
 (paid : derives G (Le Q (ArithmeticTermTowerBounds.iterate 221 v)))
 (kids : derives G (inputs Q K N d D n ds A B t x ac av bc bv))
 (source_model : derives G (model V R (Succ V))) (dest : derives G (model W S (Succ W)))
 (tab : derives G (Projected.model W S M))
 (app : derives G (AppGuards.packet V R d D f u C n A B))
 (size : derives G (Le red V)) (scope : derives G (fact S (Succ W) Scope [n;red]))
 (end_scope : derives G (fact S (Succ W) Scope [n;Y]))
 (phys : derives G (model H P (Succ H))) (fired : derives G (fact P (Succ H) Substitute [Zero;x;t;Y]))
 (oldarg : derives G (mem M W (tj d D u A))) (compare : derives G (mem M W (ej d D u x A))) :
 derives G (And (mem M W (tj d D Y C)) (mem M W (ej d D red Y C))).
Proof.
 unfold V,W,red in *.
 eapply (PassInstance.observe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source_model dest app size scope).
 intros J g Z move val. rewrite PassCallee.time_ren in val.
 cbn [rename_formula]. rewrite !Complete.member_ren, ArithmeticTypedSourceTreeViews.tj_rename,
   ArithmeticTypedSourceApplicationRules.ej_rename, !ArithmeticBinaryConstructors.binary_rename.
 cbn [rename_term]. rewrite PassCallee.time_ren.
 eapply (at_value J (rn g v) (rn g i) (rn g Q) (rn g K) (rn g N) (rn g R) (rn g S)
   (rn g M) (rn g d) (rn g D) (rn g n) (rn g ds) (rn g A) (rn g B) (rn g f)
   (rn g u) (rn g t) (rn g x) (rn g C) (rn g Y) (rn g ac) (rn g av) (rn g bc)
   (rn g bv) (rn g H) (rn g P)).
 - pose proof (move _ small) as h. rewrite model_rename in h. exact h.
 - pose proof (move _ proj) as h. rewrite Complete.projected_ren in h. exact h.
 - pose proof (move _ paid) as h. cbn [rename_formula] in h.
   rewrite ArithmeticTermTowerBounds.iterate_rename in h. exact h.
 - pose proof (move _ kids) as h. rewrite inputs_ren in h. exact h.
 - pose proof (move _ source_model) as h. rewrite model_rename in h. cbn [rename_term] in h.
   rewrite PassCallee.time_ren in h. exact h.
 - pose proof (move _ dest) as h. rewrite model_rename in h. cbn [rename_term] in h.
   rewrite PassCallee.time_ren in h. exact h.
 - pose proof (move _ tab) as h. rewrite Complete.projected_ren, PassCallee.time_ren in h. exact h.
 - pose proof (move _ app) as h. rewrite AppGuards.packet_ren, PassCallee.time_ren in h. exact h.
 - pose proof (move _ size) as h. cbn [rename_formula] in h.
   rewrite !ArithmeticBinaryConstructors.binary_rename, PassCallee.time_ren in h. exact h.
 - pose proof (move _ scope) as h. rewrite fact_rename in h. cbn [map rename_term] in h.
   rewrite !ArithmeticBinaryConstructors.binary_rename, PassCallee.time_ren in h. exact h.
 - pose proof (move _ end_scope) as h. rewrite fact_rename in h. cbn [map rename_term] in h.
   rewrite PassCallee.time_ren in h. exact h.
 - pose proof (move _ phys) as h. rewrite model_rename in h. exact h.
 - pose proof (move _ fired) as h. rewrite fact_rename in h. exact h.
 - pose proof (move _ oldarg) as h. rewrite Complete.member_ren, ArithmeticTypedSourceTreeViews.tj_rename in h.
   cbn [rename_term] in h. rewrite PassCallee.time_ren in h. exact h.
 - pose proof (move _ compare) as h. rewrite Complete.member_ren, ArithmeticTypedSourceApplicationRules.ej_rename in h.
   cbn [rename_term] in h. rewrite PassCallee.time_ren in h. exact h.
 - exact val.
Qed.
Print Assumptions public.
