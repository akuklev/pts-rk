(** Keep the identical five allocated tables for both residual keys. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptHigherApplication Require Complete.
From ManuscriptPaddedHit Require Allocation Choice Padding Site.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sh:=shift_term.
Local Abbreviation ctx:=ArithmeticBoundedQuantifierBlocks.context.
Local Opaque Padding.depth Site.old_depth Room.six.
Definition result B m:=
 let m1:=sh m in let m2:=sh m1 in let m3:=sh m2 in let m4:=sh m3 in let m5:=sh m4 in
 BEx(Supply.price Site.raw_width)(BEx(Supply.price(Room.six m1))(BEx(Supply.price(Room.six m2))
 (BEx(Supply.price(Room.six m3))(BEx(Supply.price(Room.six m4))
 (And(Allocation.matrix B m5 (Var 4)(Var 3)(Var 2)(Var 1)(Var 0))
     (Choice.ordinary B m5 (Var 2)(Var 1)(Var 0))))))).
Lemma lift_fee B G a X m (fee:derives G(Le(Site.middle B)m)):
 derives(X::ctx 1 a G)(Le(Site.middle B)(sh m)).
Proof. pose proof(Complete.lift G a X _ fee)as q.
 change(derives(X::ctx 1 a G)(Le(sh(Site.middle B))(sh m)))in q.
 rewrite Allocation.middle_closed in q;exact q. Qed.
Theorem at_board B G m (base:Padding.val Site.clean<=B)
 (fee:derives G(Le(Site.middle B)m)):derives G(result B m).
Proof.
 pose(start:=Allocation.at_board B G m fee).
 unfold result. eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact start]. clear start.
 do 4 (
   match goal with |-derives (?X::ctx 1 ?a ?J) _ =>
    let next:=fresh "next" in pose proof(lift_fee B J a X _ fee)as next;clear fee;rename next into fee end;
   eapply(ArithmeticBoundedBlockMapping.map_block 1);[|apply here]).
 match goal with |-derives (?X::ctx 1 ?a ?J) _ =>
   pose(last:=lift_fee B J a X _ fee);pose(all_rows:=here(ctx 1 a J)X)end.
 apply and_intro;[exact all_rows|].
 pose(tail:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ all_rows)))).
 exact(and_left _ _ _(Choice.both _ B _ _ _ _ _ base last (and_left _ _ _ tail)(and_right _ _ _ tail))).
Qed.
Print Assumptions at_board.
