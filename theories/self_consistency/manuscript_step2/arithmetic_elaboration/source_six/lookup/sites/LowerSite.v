(** A physical predecessor lookup supplies the missing source scope. Its
    own weakening edge supplies the zero-rank graph on both endpoints. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceCoherence Require Untagged UntaggedView UntaggedRows UntaggedFunction UntaggedShift ShiftPacket.
From ManuscriptUntaggedErasure Require Erasure Window.
From ManuscriptUntaggedEquality Require Sites.
From PTSrk.SelfConsistency Require Import ArithmeticLookupScope ArithmeticScopeCarrier ArithmeticCallArguments
 ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation width:=UntaggedRows.width.
Local Abbreviation row W R op args:=(fact R (Succ W) op args).

Lemma width_ren W f : rn f (width W)=width(rn f W).
Proof. rewrite <-(ArithmeticSubstitutionComposition.term_variables (width W) f),
 UntaggedRows.width_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma fee_ren B V f : rn f (Window.width B V)=Window.width (rn f B) (rn f V).
Proof. rewrite <-(ArithmeticSubstitutionComposition.term_variables (Window.width B V) f),
 Window.width_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.

Definition tables W H U P S K j:=nth j [width W;H;U;P;S;K] Zero.

Lemma tagged_shift G W R H U P V T x y v Z
 (raw:derives G (model W R (Succ W))) (tags:derives G (Untagged.table (width W) H))
 (dst:derives G (model U P (Succ U))) (fits:derives G (Le (Workspace.price (width W)) U))
 (external:derives G (Untagged.table V T)) (chosen:derives G (Untagged.row V T y v))
 (step:derives G (row W R Shift [Zero;x;y]))
 (use:forall J f t,mv G J f ->
  derives J (Untagged.row (rn f (width W)) (rn f H) (rn f x) t) ->
  derives J (row (rn f U) (rn f P) Shift [Zero;t;rn f v]) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 pose (packet:=UntaggedShift.from_shift _ _ _ _ _ _ _ _ _ raw tags dst fits step).
 eapply ShiftPacket.take;[exact packet|].
 intros J f a b m left right image.
 pose proof (m _ tags) as M;pose proof (m _ external) as E;rewrite UntaggedView.table_ren in M,E.
 rewrite width_ren in M. pose proof (m _ chosen) as C;rewrite UntaggedView.row_ren in C.
 pose (eq:=UntaggedFunction.unique _ _ _ _ _ _ _ _ M E (and_left _ _ _ right) C).
 apply (use J f a m);[rewrite width_ren;exact (and_left _ _ _ left)|].
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|exact eq|exact image].
Qed.

Theorem from_lookup G W R H B T U P S K V E n D i x y v Z
 (raw:derives G (model W R (Succ W))) (tags:derives G (Untagged.table (width W) H))
 (scope_model:derives G (model B T (Succ B))) (scope_room:derives G (Le (ArithmeticScopeCarrier.scope_limit W) B))
 (dst:derives G (model U P (Succ U))) (six:derives G (TypingProgram.model S P (Succ U) K))
 (shift_room:derives G (Le (Workspace.price (width W)) U))
 (room_raw:derives G (Le (Window.width B (width W)) U)) (room_six:derives G (Le (Window.width B (width W)) S))
 (external:derives G (Untagged.table V E)) (chosen:derives G (Untagged.row V E y v))
 (context_row:derives G (row W R Context [n;D])) (lookup:derives G (row W R Lookup [D;i;x]))
 (step:derives G (row W R Shift [Zero;x;y]))
 (use:forall J f t a,mv G J f ->
  derives J (Sites.site (act f (tables W H U P S K)) (rn f n) (rn f x) t a) ->
  derives J (row (rn f U) (rn f P) Shift [Zero;t;rn f v]) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 pose (sc:=ArithmeticLookupScope.scope_lookup _ _ _ _ _ _ _ _ _ scope_room raw scope_model context_row lookup).
 eapply tagged_shift;[exact raw|exact tags|exact dst|exact shift_room|exact external|exact chosen|exact step|].
 intros J f t m tag edge.
 pose proof (m _ scope_model) as B0;pose proof (m _ dst) as U0;rewrite model_rename in B0,U0.
 pose proof (m _ six) as S0;rewrite TypingViews.model_ren in S0.
 pose proof (m _ tags) as T0;rewrite UntaggedView.table_ren in T0.
 pose proof (m _ sc) as sx;rewrite fact_rename in sx.
 pose proof (m _ room_raw) as ru;pose proof (m _ room_six) as rs;cbn [rename_formula] in ru,rs;rewrite fee_ren in ru,rs.
 pose (obtained:=Erasure.from_rows _ _ _ _ _ _ _ _ _ (rn f n) (rn f x) t B0 T0 U0 S0 ru rs sx tag).
 eapply Window.open_result;[exact obtained|].
 intros I g inc a data. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (h:=fun j=>g(f j)).
 assert (both:mv G I h) by (intros F d;unfold h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (inc _ (m _ d))).
 pose proof (inc _ tag) as tg;rewrite UntaggedView.row_ren,!rename_term_comp in tg.
 pose proof (inc _ edge) as ed;rewrite fact_rename in ed;cbn [map rename_term] in ed;rewrite !rename_term_comp in ed.
 apply (use I h (rn g t) a both);[|exact ed].
 change (derives I (And (Untagged.row (rn h(width W)) (rn h H) (rn h x) (rn g t))
  (And (row (rn h S) (rn h K) Code [rn h n;rn g t;a]) (row (rn h U) (rn h P) Scope [rn h n;a])))).
 apply and_intro;[exact tg|].
 pose proof (and_left _ _ _ data) as code;pose proof (and_left _ _ _ (and_right _ _ _ data)) as scope.
 change (derives I (row (rn g(rn f S)) (rn g(rn f K)) Code [rn g(rn f n);rn g t;a])) in code.
 change (derives I (row (rn g(rn f U)) (rn g(rn f P)) Scope [rn g(rn f n);a])) in scope.
 rewrite !rename_term_comp in code,scope.
 exact (and_intro _ _ _ code scope).
Qed.
Print Assumptions tagged_shift.
Print Assumptions from_lookup.
