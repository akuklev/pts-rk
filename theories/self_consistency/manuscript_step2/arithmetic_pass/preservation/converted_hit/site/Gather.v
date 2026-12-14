(** Internally allocate all four case tables once. Each incoming processed
    child may use its own raw, six and label models. Each incoming signed
    path may independently use its own raw and six models. *)
From Stdlib Require Import List Lia.
From ManuscriptHitSite Require Import Site Paths Physical.
From ManuscriptHitCommon Require Edge.
From ManuscriptConvertedHit Require Case.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Principal.
From ManuscriptCompactHit Require Shared Children.
From ManuscriptCompactGuards Require Guards.
From ManuscriptOperandWeakening Require Install.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation md W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).

Record children G e a F L U N ofn oarg : Type := {
 fn_bank : env; arg_bank : env;
 fn_pair : derives G(Site.child fn_bank(a 0)(a 1)(a 2)ofn F L(HitTyping.product a)(a 13));
 arg_pair : derives G(Site.child arg_bank(a 0)(a 1)(a 2)oarg U N(a 5)(a 11));
 fn_paid : derives G(Le ofn(Children.key_bound(e 20)));
 arg_paid : derives G(Le oarg(Children.key_bound(e 20)))
}.
Record donor G B n s t : Type := {
 raw_width : term; raw_number : term; six_width : term; six_number : term;
 old_raw : derives G(md raw_width raw_number);
 old_six : derives G(six six_width six_number raw_width raw_number);
 edge_room : ((derives G(Le raw_width B) * derives G(Le six_width B)) + derives G(Le(Guards.width six_width)B))%type;
 edge_row : derives G(Edge.path six_width six_number n s t)
}.
Definition optional (both:bool) G B n s t : Type:=if both then donor G B n s t else unit.
Definition included (both:bool) e a:=if both then Case.operator_edge e a else Eq Zero Zero.
Lemma install G J f B n s t P H (m:ArithmeticSourceModelWitnesses.extends G J f)(d:donor G B n s t)
 (r:derives J(md(rn f B)P))(j:derives J(six(rn f B)H(rn f B)P)):
 derives J(Edge.path(rn f B)H(rn f n)(rn f s)(rn f t)).
Proof.
 destruct d as [W R V K old src paid path].
 pose proof(m _ old)as o;rewrite model_rename in o.
 pose proof(m _ src)as h;rewrite TypingViews.model_ren in h.
 pose proof(m _ path)as moved;rewrite Edge.path_ren in moved.
 destruct paid as [[wr vr]|compact].
 - exact(Paths.by_inclusion _ _ _ _ _ _ _ _ _ _ _ o h r j(m _ wr)(m _ vr)moved).
 - pose proof(m _ compact)as fee;cbn [rename_formula] in fee;unfold Guards.width in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
   exact(Paths.at_receiver _ _ _ _ _ _ _ _ _ _ _ o h r j fee moved).
Qed.

(** One explicit sufficient width works even when no path source is
    related to the positive-pass slot. Callers with an existing width can
    instead use the two separate inequalities in from_hit. *)
Definition width digit arg op:=Add(Children.width digit)(Guards.width(Add arg op)).
Lemma paid G digit arg op:
 (derives G(Le(Children.width digit)(width digit arg op)) *
 (derives G(Le(Guards.width arg)(width digit arg op)) * derives G(Le(Guards.width op)(width digit arg op))))%type.
Proof.
 split;[apply ArithmeticAdditionCancellation.extend_right|];split.
 all:unfold width,Guards.width;
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone|apply ArithmeticDigitBounds.extend_left];
 first[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.

Theorem from_hit both G e a h v F L U N x y cf cu c B ofn oarg Z
 (base:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a h v F L U N x y cf cu c)
 (kids:children G e a F L U N ofn oarg)(room:derives G(Le(Children.width(e 20))B))
 (arg:donor G B(a 0)(a 8)U)(op:optional both G B(a 0)(a 7)F)
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall P H M PH,
 let b:=rn f B in let src:=Site.frame b P H M(act f a) in
 let args:=Site.registers b PH(Succ(rn f(e 4)))(act f a)(rn f F)(rn f L)(rn f U)(rn f N)(rn f x)(rn f y)(rn f ofn)(rn f oarg) in
 Install.fit J(Supply.price b)[P;H;M;PH]->Case.site J src args->derives J(included both src args)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Shared.allocate G B Z);intros J f m P H M PH fee tables.
 destruct kids as [fb ab fp ap fpay apay].
 pose proof(m _ fp)as fn;rewrite Site.child_ren,Principal.product_ren in fn.
 pose proof(m _ ap)as ar;rewrite Site.child_ren in ar.
 pose proof(m _ fpay)as fk;pose proof(m _ apay)as ak;pose proof(m _ room)as cap;
 cbn [rename_formula] in fk,ak,cap;unfold Children.width in cap;unfold Children.key_bound in fk,ak;
 rewrite ArithmeticTermTowerBounds.iterate_rename in fk,ak,cap.
 pose proof(m _ base)as bs;rewrite HitTyping.models_ren in bs.
 pose proof(m _ fund)as fs;rewrite Physical.funds_ren in fs.
 destruct tables as [[[raw six0]label]pass].
 pose(operand:=install _ _ _ _ _ _ _ _ _ m arg raw six0).
 apply(use J f m P H M PH fee).
 - eapply(Site.at_models J (act f e)(act f a)(rn f h)(rn f v)(rn f F)(rn f L)(rn f U)(rn f N)
  (rn f x)(rn f y)(rn f cf)(rn f cu)(rn f c)(rn f B)P H M PH(act f fb)(act f ab)(rn f ofn)(rn f oarg)
   bs fs (Physical.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hit) fn ar fk ak cap (((raw,six0),label),pass) operand).
 - destruct both;[exact(install _ _ _ _ _ _ _ _ _ m op raw six0)|apply eq_reflexivity].
Qed.
Print Assumptions from_hit.
Print Assumptions paid.
