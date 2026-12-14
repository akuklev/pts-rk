(** The R formula asserting that the same relation represents the query on
    every admitted valuation and every assignment coding that valuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelData Require Lookup.
From ModelChoice Require Rows Selected.
From ModelQuery Require Import Physical World Syntax Ports Layout Binder Encode Compiler.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation tr := (trename fsucc).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Definition read_digit {n}(b:nat->term n)e i x:=Lookup.row(b 13)(b 14)
 (addition(multiplication(addition e(numeral i))(addition e(numeral i)))e)x.
Fixpoint coords {n}(b:nat->term n)e i (rho:list(term n)) := match rho with
 | []=>equal zero zero
 | x::xs=>conjunction(read_digit b e i x)(coords b e(S i)xs)end.
Definition test {n}(b:nat->term n)p r rho:formula n :=
 conjunction
  (existential(conjunction(less_equal v0(tr(b 1)))(coords(lifted b)v0 0(map tr rho))))
  (universal(implication(less_equal v0(tr(b 1)))
   (implication(coords(lifted b)v0 0(map tr rho))
    (iff(Lookup.row(tr(b 3))(tr(b 4))(tr r)v0)(direct(lifted b)p(map tr rho)))))).
Fixpoint vectors {n}(b:nat->term n)p r d rho := match d with
 |0=>test b p r rho
 |S k=>universal(implication(less_equal v0(tr(b 0)))
       (vectors(lifted b)p(tr r)k(Rows.stack rho))) end.
Definition statement {n}(b:nat->term n)p d :=
 existential(conjunction(less_equal v0(tr(b 2)))(vectors(lifted b)p v0 d [])).
Lemma coords_sub {n m}(f:Fin n->term m)b v e i rho(frame:forall j,tsubst f(b j)=v j):
 fsubst f(coords b e i rho)=coords v(tsubst f e)i(map(tsubst f)rho).
Proof. revert i;induction rho;intros;cbn [coords map fsubst];[reflexivity|].
 unfold read_digit;rewrite Lookup.row_sub,IHrho,!frame;cbn [tsubst];now rewrite subst_numeral. Qed.
Lemma coords_ren {n m}(f:Fin n->Fin m)b v e i rho(frame:forall j,trename f(b j)=v j):
 frename f(coords b e i rho)=coords v(trename f e)i(map(trename f)rho).
Proof. revert i;induction rho;intros;cbn [coords map frename];[reflexivity|].
 unfold read_digit;rewrite Lookup.row_ren,IHrho,!frame;cbn [trename];now rewrite rename_numeral. Qed.
Lemma lifts_sub {n m}(f:Fin n->term m)rho :
 map(tsubst(lift_sub f))(map tr rho)=map tr(map(tsubst f)rho).
Proof. rewrite !map_map;apply map_ext;apply lift_tm. Qed.
Lemma lifts_ren {n m}(f:Fin n->Fin m)rho :
 map(trename(weak f))(map tr rho)=map tr(map(trename f)rho).
Proof. rewrite !map_map;apply map_ext;apply Cut.lift_rename. Qed.
Lemma vectors_sub d {n m}(f:Fin n->term m)b v p r rho(frame:forall j,tsubst f(b j)=v j):
 fsubst f(vectors b p r d rho)=vectors v p(tsubst f r)d(map(tsubst f)rho).
Proof.
 revert n m f b v r rho frame;induction d;intros.
 all:assert(raised:forall i,tsubst(lift_sub f)(lifted b i)=lifted v i)
   by(intro;unfold lifted;now rewrite lift_tm,frame).
 - unfold vectors,test,iff;cbn [fsubst tsubst].
   rewrite !coords_sub with(v:=lifted v) by exact raised;rewrite direct_sub with(v:=lifted v) by exact raised.
   now rewrite !Lookup.row_sub,!lift_tm,!frame,lifts_sub.
 - cbn [vectors fsubst tsubst];rewrite IHd with(v:=lifted v) by exact raised.
   now rewrite Rows.stack_sub,!lift_tm,frame.
Qed.
Lemma vectors_ren d {n m}(f:Fin n->Fin m)b v p r rho(frame:forall j,trename f(b j)=v j):
 frename f(vectors b p r d rho)=vectors v p(trename f r)d(map(trename f)rho).
Proof.
 revert n m f b v r rho frame;induction d;intros.
 all:assert(raised:forall i,trename(weak f)(lifted b i)=lifted v i)
   by(intro;unfold lifted;now rewrite Cut.lift_rename,frame).
 - unfold vectors,test,iff;cbn [frename trename].
   rewrite !coords_ren with(v:=lifted v) by exact raised;rewrite direct_ren with(v:=lifted v) by exact raised.
   now rewrite !Lookup.row_ren,!Cut.lift_rename,!frame,lifts_ren.
 - cbn [vectors frename trename];rewrite IHd with(v:=lifted v) by exact raised.
   now rewrite Rows.stack_ren,!Cut.lift_rename,frame.
Qed.
Lemma statement_ren {n m}(f:Fin n->Fin m)b v p d(frame:forall j,trename f(b j)=v j):
 frename f(statement b p d)=statement v p d.
Proof. unfold statement;cbn [frename trename];rewrite vectors_ren with(v:=lifted v)
 by(intro;unfold lifted;now rewrite Cut.lift_rename,frame);now rewrite Cut.lift_rename,frame. Qed.
Lemma put_coords w e i rho (full:forall j,j<length rho -> proves w(read_digit(bank w)e(i+j)(at_slot rho j))):
 proves w(coords(bank w)e i rho).
Proof.
 revert i full;induction rho as [|x xs ih];intros;[apply equality_refl|].
 apply conjunction_intro;[replace i with(i+0)by lia;exact(full 0 ltac:(cbn;lia))|].
 apply ih;intros j hj;replace(S i+j)with(i+S j)by lia;exact(full(S j)ltac:(cbn;lia)).
Qed.
Lemma get_coords w e i rho (ok:proves w(coords(bank w)e i rho)) j (fit:j<length rho):
 proves w(read_digit(bank w)e(i+j)(at_slot rho j)).
Proof. revert i j fit ok;induction rho;intros i j fit ok;[cbn in fit;lia|].
 destruct j;[rewrite Nat.add_0_r;exact(lhs ok)|].
 replace(i+S j)with(S i+j)by lia;exact(IHrho _ j ltac:(cbn in fit;lia)(rhs ok)).
Qed.
Lemma write_test w p d r rho (ok:represents w p d r)(size:length rho=d)
 (cv:proves w(literal w certificate))(width:room w d)(vals:admitted w rho):
 proves w(test(bank w)p r rho).
Proof.
 apply conjunction_intro.
 - apply(Encode.run w rho _ cv vals ltac:(now rewrite size)).
   intros j f e ee lo. cbn [frename].
   apply(existential_intro _ _ _ e);unfold instantiate;cbn [fsubst tsubst fin_match trename].
   rewrite coords_ren with(v:=lifted(bank j)) by(intro;unfold lifted;rewrite Cut.lift_rename,fields;reflexivity).
   rewrite Cut.lift_rename,fields,lifts_ren.
   rewrite coords_sub with(v:=bank j) by(intro;apply instance_shift_term).
   rewrite instance_shift_term,Selected.unlift;apply conjunction_intro;[exact ee|].
   apply put_coords;intros i hi;exact(proj2(lo i hi)).
 - apply universal_intro,implication_intro,implication_intro.
   pose(bx:=cap(up w)1 v0). pose(K:=World.extend w bx).
   pose(rho':=map tr rho). pose(C:=coords(bank K)v0 0 rho').
   pose(j:=World.push K C).
   assert(inc:Moves.include(ctx w)(ctx j)fsucc)by(intros A ha;right;right;now apply in_map).
   pose(f:=M w j fsucc inc (fun _=>eq_refl)).
   apply(ok j f v0 rho');[unfold rho';now rewrite length_map|apply under,here_rule|].
   intros i hi;split.
   + change(proves j(cap j 0(at_slot(map(trename(ren f))rho)i)));rewrite <- (nth_map (trename(ren f))rho i eq_refl).
     apply(fit_move f),vals. unfold at_slot;apply nth_In;unfold rho' in hi;now rewrite length_map in hi.
   + exact(get_coords j v0 0 rho' (here_rule _ C)i hi).
Qed.
Lemma write_vectors k : forall w p d r rho, k+length rho=d ->
 represents w p d r -> proves w(literal w certificate) -> room w d -> admitted w rho ->
 proves w(vectors(bank w)p r k rho).
Proof.
 induction k;intros w p d r rho size ok cv width vals.
 - apply(write_test _ _ d);assumption.
 - apply universal_intro,implication_intro.
   pose(bx:=cap(up w)0 v0). pose(j:=World.extend w bx). pose(f:=enter w bx).
   apply(IHk j p d (tr r)(Rows.stack rho));[unfold Rows.stack;cbn;rewrite length_map;lia|
   exact(later f _ _ _ ok)|exact(keep f _ cv)|exact(room_move f _ width)|].
   intros t [<-|old];[apply here_rule|].
   apply in_map_iff in old as [u [<- hu]];exact(fit_move f _ _ (vals u hu)).
Qed.
Theorem compile w p d (scope:scoped p d) (cv:proves w(literal w certificate))
 (width:room w(d+depth p)) :proves w(statement(bank w)p d).
Proof.
 apply(Compiler.run p w d _ scope cv width).
 intros j f r small rep. rewrite statement_ren with(v:=bank j) by apply fields.
 apply(existential_intro _ _ _ r);unfold instantiate;cbn [fsubst tsubst fin_match].
 rewrite vectors_sub with(v:=bank j) by(intro;apply instance_shift_term).
 rewrite instance_shift_term;apply conjunction_intro;[exact small|].
 apply(write_vectors d j p d r []);[cbn;lia|exact rep|exact(keep f _ cv)|
 apply(room_move f);intros i hi;apply width;lia|intros t h;contradiction].
Qed.
Print Assumptions compile.
