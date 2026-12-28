From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixGatherReads RadixScatterNextResolve
 RadixScatterNextMultiPiece RadixScatterNextAffineRows.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixReplyValues RadixGatherPorts RadixScatterNextLinearTrace RadixScatterNextAffinePorts RadixScatterNextAffine RadixScatterNextDonor RadixOpenPorts RadixScatterNextGeometry.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module D:=RadixScatterNextDonor.
Module F:=RadixScatterNextAffinePorts.

(** The first scan builds two low instructions at once. The second
    scans the common block number. The third prepares two key suffixes
    and two destinations. The final scan shares the midpoint. *)
Inductive cmd:Set:=
 |ReadId(tag carry:bool)|ReadParent(tag carry i:bool)|ReadCap(tag carry i a:bool)
 |EndParent|EndCap|Restore(a g c:bool)|Base
 |Block(tag u v:bool)|ReturnHigh(b:bool)|High
 |Group|Put(g:bool)|Groups
 |Left|Mid(x:bool)|Right(x y:bool)|Clip(x y e:bool)|EndY|EndE|EndC
 |Prepend(x y e c:bool)|Fixed|Finish|Done.
Inductive symbol:Set:=Old(a:D.symbol)|Code(k:F.cmd)|Cmd(c:cmd).
Definition sort s:=Old(D.Sort s).
Definition affine s:=match s with F.Sort a=>sort a|F.Cmd c=>Code c end.
Definition positive s:=match s with Old a=>D.positive a|Code k=>F.positive(F.Cmd k)
 |Cmd Base|Cmd High|Cmd Groups|Cmd Fixed|Cmd Done=>true|_=>false end.
Definition arity s:=match s with Old a=>D.arity a|Code k=>F.aux(F.Cmd k)
 |Cmd(ReadId _ _)|Cmd(ReadParent _ _ _)|Cmd(ReadCap _ _ _ _)|Cmd Base|Cmd EndC|Cmd Fixed=>5
 |Cmd EndParent|Cmd Groups=>4
 |Cmd EndCap|Cmd(Block _ _ _)|Cmd High|Cmd Group=>3
 |Cmd Left|Cmd(Mid _)|Cmd(Right _ _)|Cmd(Clip _ _ _)|Cmd Done=>8
 |Cmd EndY=>7|Cmd EndE|Cmd Finish=>6|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition code {A:Set} c(ws:list(term symbol A)):=node(Code c)ws.
Definition common {A:Set} c(ws:list(term symbol A)):=node(Old(D.Cmd c))ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition single {A:Set}(k x:term symbol A):=node(sort RadixPorts.Single)[k;x].
Definition job {A:Set} x y c (t:term symbol A):=code(F.DigitJob(RadixScatterNextAffine.Fixed x y c))[t].
Definition extra(p:symbol)(n:cmd):option(graph symbol nat):= match p,n with
 |Old(D.Sort(RadixPorts.Digit i)),ReadId t k=>
    Some(equation(v 1)(bus(ReadParent t k(t && i))[v 0;v 2;v 3;v 4;v 5]))
 |Old(D.Sort RadixPorts.EndKey),ReadId _ _=>Some(equation(v 0)(bus EndParent[v 1;v 2;v 3;v 4]))
 |Old(D.Sort(RadixPorts.Digit x)),ReadParent t k i=>
    Some(equation(v 2)(bus(ReadCap t k i(if t then i else x))[v 1;v 0;v 3;v 4;v 5]))
 |Old(D.Sort RadixPorts.EndKey),EndParent=>Some(equation(v 0)(bus EndCap[v 1;v 2;v 3]))
 |Old(D.Sort(RadixPorts.Digit c)),ReadCap t k i a=>
    Some(equation(v 1)(bus(ReadId t(i && k))[v 2;v 0;code(F.Value c i)[v 3];code(F.Value c i)[v 4];bus(Restore a(xorb i k)c)[v 5]]))
 |Old(D.Sort RadixPorts.EndKey),EndCap=>Some(equation(bus Base[z;z;z;v 0;v 1])(v 2))
 |Cmd Base,Restore a g c=>Some(equation(bus Base[bit a(v 0);bit g(v 1);bit c(v 2);v 3;v 4])(v 5))
 |Old(D.Sort(RadixPorts.Digit b)),Block t l r=>let k:=t && b in
    Some(equation(v 0)(bus(Block t k k)[code(F.Top l)[v 1];code(F.Top r)[v 2];bus(ReturnHigh k)[v 3]]))
 |Old(D.Sort RadixPorts.EndKey),Block _ _ _=>Some(equation(bus High[z;v 0;v 1])(v 2))
 |Cmd High,ReturnHigh b=>Some(equation(bus High[bit b(v 0);v 1;v 2])(v 3))
 |Old(D.Sort(RadixPorts.Digit g)),Group=>Some(equation(v 0)(bus Group[v 1;v 2;bus(Put g)[v 3]]))
 |Old(D.Sort RadixPorts.EndKey),Group=>Some(equation(bus Groups[z;z;v 0;v 1])(v 2))
 |Cmd Groups,Put g=>Some(equation(bus Groups[bit g(v 0);bit g(v 1);bit g(v 2);bit g(v 3)])(v 4))
 |Old(D.Sort(RadixPorts.Digit x)),Left=>Some(equation(v 1)(bus(Mid x)[v 0;v 2;v 3;v 4;v 5;v 6;v 7;v 8]))
 |Old(D.Sort(RadixPorts.Digit y)),Mid x=>Some(equation(v 2)(bus(Right x y)[v 1;v 0;v 3;v 4;v 5;v 6;v 7;v 8]))
 |Old(D.Sort(RadixPorts.Digit e)),Right x y=>Some(equation(v 3)(bus(Clip x y e)[v 1;v 2;v 0;v 4;v 5;v 6;v 7;v 8]))
 |Old(D.Sort(RadixPorts.Digit c)),Clip x y e=>
    Some(equation(v 1)(bus Left[v 2;v 3;v 0;v 4;v 5;v 6;v 7;bus(Prepend x y e c)[v 8]]))
 |Old(D.Sort RadixPorts.EndKey),Left=>Some(equation(v 0)(bus EndY[v 1;v 2;v 3;v 4;v 5;v 6;v 7]))
 |Old(D.Sort RadixPorts.EndKey),EndY=>Some(equation(v 0)(bus EndE[v 1;v 2;v 3;v 4;v 5;v 6]))
 |Old(D.Sort RadixPorts.EndKey),EndE=>Some(equation(v 0)(bus EndC[v 1;v 2;v 3;v 4;v 5]))
 |Old(D.Sort RadixPorts.EndKey),EndC=>Some(equation(bus Fixed[v 0;v 1;z;v 2;v 3])(v 4))
 |Cmd Fixed,Prepend x y e c=>
    Some(equation(bus Fixed[bit x(v 0);bit y(v 1);bit c(v 2);job x y c(v 3);job y e c(v 4)])(v 5))
 |Cmd Fixed,Finish=>
    Some(equation(bus Done[v 5;v 2;v 6;v 7;single(bit true(v 0))(v 8);single(bit true(v 1))(v 9);
      code F.DirLeaf[v 3];code F.DirLeaf[v 4]])(v 10))
 |_,_=>None end.
Definition table x y:=match y with Cmd n=>extra x n|Old b=>match x with Old a=>option_map(place Old)(D.table a b)|_=>None end|Code _=>None end.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?7)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[s|j]|j|j],c;try destruct s;try destruct j;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 7.
Proof. intros x y g E;destruct y as[b|b|c];[destruct x as[a|a|a];try discriminate|discriminate|].
 - assert(H:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old D.positive positive D.arity arity D.table 6 a b g (fun _=>eq_refl)(fun _=>eq_refl)D.signature);exact E).
   change(option_map(place Old)(D.table a b)=Some g)in E;destruct(D.table a b)as[r|]eqn:R;try discriminate;inversion E;subst;unfold intact in H;rewrite regraph_size;destruct(@D.signature _ _ _ R)as(_&_&_&_&_&Size);assert(size r<=7)by lia;tauto.
 - pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Definition suffix {A:Set} p:term symbol A:=RadixReplyTraversal.material(RadixOpenPorts.lit affine(F.final_program p)).
Fixpoint highs {A:Set} xs(t:term symbol A):=match xs with []=>t|b::tl=>code(F.Top b)[highs tl t]end.
Fixpoint lows {A:Set} (xs:list(bool*bool))(t:term symbol A):=match xs with []=>t|(c,i)::tl=>code(F.Value c i)[lows tl t]end.
Fixpoint fixeds {A:Set} cols(t:term symbol A):=match cols with []=>t|a::tl=>code(F.DigitJob a)[fixeds tl t]end.
Lemma low_app {A:Set} xs ys(t:term symbol A):lows(xs++ys)t=lows xs(lows ys t).
Proof. induction xs as[|[c b]xs IH];cbn;congruence. Qed.
Lemma high_app {A:Set} xs ys(t:term symbol A):highs(xs++ys)t=highs xs(highs ys t).
Proof. induction xs;cbn;congruence. Qed.

Lemma sub_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma base_word {A:Set} bs:rename Old(@D.word A bs)=word bs.
Proof. unfold D.word;rewrite rename_twice;reflexivity. Qed.
Lemma glued {A:Set} ls gs(o:term symbol A):line(equation(word ls)(common D.Glue[word gs;o]))(2*length ls+1)
 (equation(common D.Glued[word(ls++gs)])o).
Proof. pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old D.positive positive D.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Old))E)(fun _=>o)_ _ _ (@D.glue unit ls gs(var tt)))as H.
 cbn [graft place sub_graph D.bus rename sub_term map]in H;now rewrite !base_word,!sub_word in H. Qed.
Definition bottom {A:Set} f id c:=@lows A(rev(combine(digits f c)(digits f id)))(code(F.Head true)[]).
Definition top {A:Set} f b id c:=highs(rev(digits f b))(@bottom A f id c).

Lemma sub_lows {A B:Set}(t:A->term symbol B) xs u:
 sub_term t(lows xs u)=lows xs(sub_term t u).
Proof. induction xs as[|[c i]xs IH];[reflexivity|].
 change(code(F.Value c i)[sub_term t(lows xs u)]=code(F.Value c i)[lows xs(sub_term t u)]);now rewrite IH. Qed.
Lemma sub_highs {A B:Set}(t:A->term symbol B) xs u:
 sub_term t(highs xs u)=highs xs(sub_term t u).
Proof. induction xs as[|b xs IH];[reflexivity|].
 change(code(F.Top b)[sub_term t(highs xs u)]=code(F.Top b)[highs xs(sub_term t u)]);now rewrite IH. Qed.
Lemma sub_bottom {A B:Set}(t:A->term symbol B) f id c:
 sub_term t(bottom f id c)=bottom f id c.
Proof. unfold bottom;rewrite sub_lows;reflexivity. Qed.
Lemma sub_top {A B:Set}(t:A->term symbol B) f b id c:
 sub_term t(top f b id c)=top f b id c.
Proof. unfold top;now rewrite sub_highs,sub_bottom. Qed.

(** Return group zero for an original and the successor of the
    identifier for a window. Both child programs use the same digits. *)
Definition mask (tag:bool) (x:nat):=if tag then x else 0.
Lemma decompose tag n:mask tag n=Nat.b2n(tag && Nat.odd n)+2*mask tag(Nat.div2 n).
Proof. destruct tag;[cbn [mask andb];pose proof(Nat.div2_odd n);lia|reflexivity]. Qed.
Lemma mask_bits tag f n:
 digits(S f)(mask tag n)=(tag && Nat.odd n)::digits f(mask tag(Nat.div2 n)).
Proof. destruct tag;reflexivity. Qed.
Lemma parent_bits (tag:bool) f i p:
 digits(S f)(if tag then i else p)=
 (if tag then tag && Nat.odd i else Nat.odd p)::digits f(if tag then Nat.div2 i else Nat.div2 p).
Proof. destruct tag;reflexivity. Qed.
Lemma group_bits tag f i k:
 digits(S f)(mask tag i+Nat.b2n k)=xorb(tag && Nat.odd i)k::
 digits f(mask tag(Nat.div2 i)+Nat.b2n((tag && Nat.odd i)&&k)).
Proof. rewrite (decompose tag i)at 1;apply RadixScatterNextGeometry.inc_word. Qed.
Lemma block_bits tag f b u:
 digits(S f)(2*mask tag b+Nat.b2n u)=u::
 digits f(2*mask tag(Nat.div2 b)+Nat.b2n(tag && Nat.odd b)).
Proof. rewrite (decompose tag b)at 1;apply RadixScatterNextGeometry.shift_word. Qed.

Lemma lower {A:Set} (tag:bool) f:forall id p c k (arg o:term symbol A),
 let l:=if tag then id else p in let g:=mask tag id+Nat.b2n k in
 let u:=lows(rev(combine(digits f c)(digits f(mask tag id))))arg in
 line(equation(word(digits f id))(bus(ReadId tag k)[word(digits f p);word(digits f c);arg;arg;o]))
 (4*f+3) (equation(bus Base[word(digits f l);word(digits f g);word(digits f c);u;u])o).
Proof.
 induction f as[|f IH];intros id p c k arg o;cbn zeta.
 - do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - rewrite parent_bits,group_bits,mask_bits.
   cbn [digits combine rev];rewrite low_app.
   replace(4*S f+3)with(S(S(S((4*f+3)+1))))by lia.
   do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]).
   set(i:=tag && Nat.odd id).
   eapply RadixScatterNextLinearTrace.join.
   + apply(IH(Nat.div2 id)(Nat.div2 p)(Nat.div2 c)(i && k)(code(F.Value(Nat.odd c)i)[arg])
      (bus(Restore(if tag then i else Nat.odd p)(xorb i k)(Nat.odd c))[o])).
   + apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.
Theorem base_pass {A:Set} (tag:bool) f id p c(o:term symbol A):
 let lo:=if tag then id else p in let g:=if tag then S id else 0 in let k:=if tag then id else 0 in
 line(equation(word(digits f id))(bus(ReadId tag tag)[word(digits f p);word(digits f c);code(F.Head true)[];code(F.Head true)[];o]))
 (4*f+3) (equation(bus Base[word(digits f lo);word(digits f g);word(digits f c);bottom f k c;bottom f k c])o).
Proof.
 pose proof(@lower A tag f id p c tag(code(F.Head true)[])o)as L.
 destruct tag;cbn [mask Nat.b2n] in L.
 - rewrite Nat.add_1_r in L;exact L.
 - exact L.
Qed.

(** The two child block numbers are shifts of the same word. The
    initial low bits differ only for windows. The return stack restores
    the high field of the parent slot. *)
Lemma upper {A:Set} tag f:forall b u v(l r o:term symbol A),
 let h:=mask tag b in let a:=highs(rev(digits f(2*h+Nat.b2n u)))l in
 let a':=highs(rev(digits f(2*h+Nat.b2n v)))r in
 line(equation(word(digits f b))(bus(Block tag u v)[l;r;o]))
 (2*f+1) (equation(bus High[word(digits f h);a;a'])o).
Proof.
 induction f as[|f IH];intros b u v l r o;cbn zeta.
 - apply RadixScatterNextLinearTrace.once;reflexivity.
 - rewrite mask_bits,!block_bits. cbn [rev];rewrite !high_app.
   replace(2*S f+1)with(S((2*f+1)+1))by lia.
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
   set(k:=tag && Nat.odd b).
   eapply RadixScatterNextLinearTrace.join.
   + apply(IH(Nat.div2 b)k k(code(F.Top u)[l])(code(F.Top v)[r])(bus(ReturnHigh k)[o])).
   + apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.
Theorem high_pass {A:Set} (tag:bool) f b id c(o:term symbol A):
 let hi:=if tag then b else 0 in let u:=if tag then 2*b else 0 in let v:=if tag then S(2*b)else 0 in
 line(equation(word(digits f b))(bus(Block tag false tag)[bottom f id c;bottom f id c;o]))
 (2*f+1) (equation(bus High[word(digits f hi);top f u id c;top f v id c])o).
Proof.
 pose proof(@upper A tag f b false tag(bottom f id c)(bottom f id c)o)as H.
 destruct tag;cbn [mask Nat.b2n] in H.
 - rewrite Nat.add_0_r,(Nat.add_1_r(2*b)) in H;exact H.
 - exact H.
Qed.

(** The two keys end with their common group. The payloads start
    with the same group but end with different row numbers. *)
Lemma groups {A:Set} gs:forall vs ws(o:term symbol A),
 line(equation(word gs)(bus Group[word vs;word ws;o]))
 (2*length gs+1)(equation(bus Groups[word gs;word gs;word(gs++vs);word(gs++ws)])o).
Proof.
 induction gs as[|g gs IH];intros vs ws o.
 - apply RadixScatterNextLinearTrace.once;reflexivity.
 - cbn [length];replace(2*S(length gs)+1)with(S((2*length gs+1)+1))by lia.
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[apply(IH vs ws(bus(Put g)[o]))|].
   apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.
Theorem group_pass {A:Set} f g hs0 hs1(o:term symbol A):
 line(equation(word(digits f g))(bus Group[word hs0;word hs1;o]))
 (2*f+1) (equation(bus Groups[word(digits f g);word(digits f g);word(digits f g++hs0);word(digits f g++hs1)])o).
Proof. pose proof(@groups A(digits f g)hs0 hs1 o)as H;now rewrite digits_length in H. Qed.

Fixpoint specs (ps es cs:bytes):list RadixScatterNextAffine.fixed_bits:=match ps,es,cs with p::ps,e::es,c::cs=>RadixScatterNextAffine.Fixed p e c::specs ps es cs|_,_,_=>[]end.

(** Each column supplies both keys, both instruction streams and the
    restored cap. The middle bit is the limit on the left and the
    position on the right. *)
Lemma fixed {A:Set} xs:forall ys es cs gs(l r o:term symbol A),
 length xs=length ys->length xs=length es->length xs=length cs->
 line(equation(word xs)(bus Left[word ys;word es;word cs;word gs;word gs;l;r;o]))
 (5*length xs+4)(equation(bus Fixed[word(xs++gs);word(ys++gs);word cs;
   fixeds(specs xs ys cs)l;fixeds(specs ys es cs)r])o).
Proof.
 induction xs as[|x xs IH];intros [|y ys][|e es][|c cs] gs l r o Y E C;try discriminate.
 - do 4(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length specs];replace(5*S(length xs)+4)with(S(S(S(S((5*length xs+4)+1)))))by lia.
   do 4(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]).
   eapply RadixScatterNextLinearTrace.join.
   + apply(IH ys es cs gs l r(bus(Prepend x y e c)[o]));cbn [length]in *;lia.
   + apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.
Lemma reversed_pairs (cs:bytes):forall (ids:bytes),length cs=length ids->rev(combine cs ids)=combine(rev cs)(rev ids).
Proof. induction cs as[|c cs IH];intros[|i ids]E;try discriminate;[reflexivity|].
 cbn [combine rev];rewrite combine_app by(rewrite !length_rev;cbn[length]in E;lia);rewrite IH by(cbn[length]in E;lia);reflexivity. Qed.
Lemma high_text {A:Set} hs p:suffix(F.high_code hs p)=highs hs(@suffix A p).
Proof. induction hs;[reflexivity|change(@code A(F.Top a)[suffix(F.high_code hs p)]=code(F.Top a)[highs hs(suffix p)]);now rewrite IHhs]. Qed.
Lemma low_text {A:Set} ps tag:@suffix A(F.low_code ps tag)=lows ps(code(F.Head tag)[]).
Proof. induction ps as[|[c b]ps IH];[reflexivity|change(@code A(F.Value c b)[suffix(F.low_code ps tag)]=code(F.Value c b)[lows ps(code(F.Head tag)[])]);now rewrite IH]. Qed.
Lemma fixed_text {A:Set} ps fin:RadixReplyTraversal.material(RadixOpenPorts.lit affine(@F.code ps fin))=
 @fixeds A ps(code F.EndDigits[suffix fin]).
Proof. induction ps;[reflexivity|change(@code A(F.DigitJob a)[RadixReplyTraversal.material(RadixOpenPorts.lit affine(F.code ps fin))]=code(F.DigitJob a)[fixeds ps(code F.EndDigits[suffix fin])]);now rewrite IHps]. Qed.
Lemma columns_bits f:forall p e c,specs(digits f p)(digits f e)(digits f c)=map fst(fields f p e c 0 0 0).
Proof. induction f;intros;[reflexivity|cbn[specs fields digits map fst];now rewrite IHf]. Qed.
Definition pair f g p hs:cursor bytes:=(true::digits f p++digits f g,false::false::digits f g++hs).
Definition script_leaf {A:Set}(row:F.row):term symbol A:=RadixReplyTraversal.material(RadixOpenPorts.lit affine(F.directory(Leaf row))).

Lemma program {A:Set} f p e c id blk:
 code F.DirLeaf[fixeds(specs(digits f p)(digits f e)(digits f c))(code F.EndDigits[top f blk id c])]=
 @script_leaf A(component f p e c id blk false 0 0 0).
Proof.
 change(@code A F.DirLeaf[fixeds(specs(digits f p)(digits f e)(digits f c))(code F.EndDigits[top f blk id c])]=code F.DirLeaf[RadixReplyTraversal.material(RadixOpenPorts.lit affine(F.code(map fst(fields f p e c 0 0 0))(fallback f c id blk)))]).
 rewrite fixed_text;unfold fallback,F.script;rewrite high_text,low_text;unfold top,bottom.
 rewrite reversed_pairs,columns_bits by(now rewrite !digits_length);reflexivity.
Qed.
Theorem fixed_pass {A:Set} f g c x y e id b0 b1 hs0 hs1 (w h slot o:term symbol A):
 line(equation(word(digits f x))(bus Left[word(digits f y);word(digits f e);word(digits f c);word(digits f g);word(digits f g);
   code F.EndDigits[top f b0 id c];code F.EndDigits[top f b1 id c];
   bus Finish[w;h;slot;word(false::false::digits f g++hs0);word(false::false::digits f g++hs1);o]]))
 (5*f+4+1) (equation(bus Done[w;word(digits f c);h;slot;
   single(word(fst(pair f g x hs0)))(word(snd(pair f g x hs0)));
   single(word(fst(pair f g y hs1)))(word(snd(pair f g y hs1)));
   script_leaf(component f x y c id b0 false 0 0 0);script_leaf(component f y e c id b1 false 0 0 0)])o).
Proof.
 set(u:=code F.EndDigits[top f b0 id c]:term symbol A).
 set(v:=code F.EndDigits[top f b1 id c]:term symbol A).
 set(k:=bus Finish[w;h;slot;word(false::false::digits f g++hs0);word(false::false::digits f g++hs1);o]).
 pose proof(@fixed A(digits f x)(digits f y)(digits f e)(digits f c)(digits f g)u v k
   ltac:(now rewrite !digits_length)ltac:(now rewrite !digits_length)ltac:(now rewrite !digits_length))as T.
 rewrite digits_length in T;eapply RadixScatterNextLinearTrace.join;[exact T|].
 apply RadixScatterNextLinearTrace.once;rewrite <-!program;reflexivity.
Qed.
Lemma private_probe f h g p i:g<2^f->p<2^f->
 pair f g p(digits h i)=RadixGatherPorts.private (keywidth f)(group_cmp f)(RadixScatterNextInputs.tag_field(keywidth f))(column_value f)(request f h g p i).
Proof. intros G P;unfold pair,request,RadixGatherPorts.private,RadixReplyRows.encoded.
 destruct(@D.packet_bytes f true g p(digits h i))as[K M];rewrite K.
 change(RadixLookup.ask(packet f true g p(digits h i)))with true;unfold RadixSortedRead.emit,RadixReplyValues.ask_raw;cbn [fst snd];rewrite M.
 destruct(@parsed f true g p(digits h i)G P)as[_ [_ T]];now rewrite T. Qed.

Print Assumptions signature.
Print Assumptions base_pass.
Print Assumptions high_pass.
Print Assumptions group_pass.
Print Assumptions fixed_pass.
