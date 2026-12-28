From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseViewNames RadixGatherReads RadixScatterNextMultiPiece RadixScatterNextGeometry.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixReplyValues RadixGatherPorts RadixReplyTraversal RadixOpenPorts
 RadixScatterNextLinearTrace RadixOperandScalar RadixScatterNextDonor RadixScatterNextProbe RadixScatterNextAffinePorts RadixScatterNextGeoPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module D:=RadixScatterNextDonor. Module Q:=RadixScatterNextProbe. Module G:=RadixScatterNextGeoPorts.
(** Each handoff passes the unconsumed words directly to the next scan.
    The two children are built by a single sequence of scans. *)
Inductive cmd:Set:=UseGeometry(tag:bool)|UseBase(tag:bool)|UseHigh(tag:bool)
 |Count(carry:bool)|Save(b plus:bool)|Homes|UseHome|UseParent(tag:bool)
 |Slot|UseGroups.
Inductive symbol:Set:=Main(s:Q.symbol)|Geo(c:G.cmd)|Cmd(c:cmd).
Definition sort s:=Main(Q.sort s).
Definition geom s:=match s with G.Sort a=>sort a|G.Cmd c=>Geo c end.
Definition decode s:=match s with Main(Q.Old(D.Sort a))=>Some(G.Sort a)|Geo c=>Some(G.Cmd c)|_=>None end.
Definition positive s:=match s with Main a=>Q.positive a|Geo c=>G.positive(G.Cmd c)|Cmd Slot|Cmd Homes=>true|_=>false end.
Definition arity s:=match s with
 |Main a=>Q.arity a|Geo c=>G.arity(G.Cmd c)
 |Cmd(UseGeometry _)=>5|Cmd(UseBase _)=>7|Cmd(UseHigh _)=>9
 |Cmd Homes=>3|Cmd UseHome|Cmd(UseParent _)|Cmd UseGroups=>10|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition donor {A:Set} c(ws:list(term symbol A)):=node(Main(Q.Old(D.Cmd c)))ws.
Definition ask {A:Set} c(ws:list(term symbol A)):=node(Main(Q.Cmd c))ws.
Definition code {A:Set} c(ws:list(term symbol A)):=node(Main(Q.Code c))ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition alg x y:=match decode x,decode y with Some a,Some b=>option_map(place geom)(G.table a b)|_,_=>None end.
Definition extra(x:symbol)(y:cmd):option(graph symbol nat):=match x,y with
 |Main(Q.Old(D.Sort(RadixPorts.Digit b))),Count c=>Some(equation(v 0)(bus(Count(b && c))[bus(Save b(xorb b c))[v 1]]))
 |Main(Q.Old(D.Sort RadixPorts.EndKey)),Count _=>Some(equation(bus Homes[z;z;z])(v 0))
 |Cmd Homes,Save b p=>Some(equation(bus Homes[bit b(v 0);bit b(v 1);bit p(v 2)])(v 3))
 |Geo G.Ready,UseGeometry tag=>Some(equation(v 6)
   (ask (Q.ReadId tag tag)[v 1;v 8;code(Q.F.Head true)[];code(Q.F.Head true)[];
     bus(UseBase tag)[v 0;v 2;v 3;v 4;v 5;v 7;v 9]]))
 |Main(Q.Cmd Q.Base),UseBase tag=>Some(equation(v 9)
   (ask (Q.Block tag false tag)[v 3;v 4;bus(UseHigh tag)[v 5;v 6;v 7;v 8;v 0;v 1;v 2;v 10;v 11]]))
 |Main(Q.Cmd Q.High),UseHigh tag=>Some(equation(v 7)
   (donor D.Glue[v 0;bus(UseParent tag)[v 3;v 4;v 5;v 6;v 8;v 9;v 10;v 1;v 2;v 11]]))
 |Main(Q.Old(D.Cmd D.Glued)),UseParent tag=>Some(equation(v 7)
   (bus(Count true)[bus UseHome[v 1;v 2;v 3;v 4;v 5;v 6;v 8;v 9;bus Slot[bit tag(v 0)];v 10]]))
 |Cmd Homes,UseHome=>Some(equation(v 7)(ask Q.Group[bit false(v 0);bit true(v 1);
    bus UseGroups[v 3;v 4;v 5;v 6;v 8;v 9;v 10;v 11;v 2;v 12]]))
 |Main(Q.Cmd Q.Groups),UseGroups=>Some(equation(v 5)
   (ask Q.Left[v 6;v 7;v 8;v 0;v 1;code Q.F.EndDigits[v 9];code Q.F.EndDigits[v 10];
     ask Q.Finish[v 4;v 12;v 11;bit false(bit false(v 2));bit false(bit false(v 3));v 13]]))
 |_,_=>None end.
Definition table x y:=match y with Cmd c=>extra x c|Main b=>match x with Main a=>option_map(place Main)(Q.table a b)|_=>None end|Geo _=>alg x y end.
Lemma geo_pol s:positive(geom s)=G.positive s. Proof. destruct s;reflexivity. Qed.
Lemma geo_arity s:arity(geom s)=G.arity s. Proof. destruct s;reflexivity. Qed.
Lemma decode_geo s:decode(geom s)=Some s. Proof. destruct s;reflexivity. Qed.
Lemma geo_decode s a:decode s=Some a->geom a=s.
Proof. destruct s as[[[t|b]|b|b]|b|b];try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma geo_hit a b rhs:G.table a b=Some rhs->table(geom a)(geom b)=Some(place geom rhs).
Proof.
 destruct b as[b|b].
 - destruct a as[a|a].
   + destruct a,b;repeat match goal with b:bool|-_=>destruct b end;try discriminate;intros E;inversion E;subst;reflexivity.
   + destruct a,b;discriminate.
 - intro E;change(alg(geom a)(geom(G.Cmd b))=Some(place geom rhs));unfold alg;rewrite !decode_geo,E;reflexivity.
Qed.
Definition good p n rhs:=intact positive arity p n rhs /\ size rhs<=15.
Lemma copied {X:Set}(i:X->symbol)(pol:X->bool)(ar:X->nat)(src:X->X->option(graph@{Set Set Set Set} X nat))bound
 (Pol:forall s,positive(i s)=pol s)(Ar:forall s,arity(i s)=ar s)(Sig:rules_well_formed pol ar src bound):bound<=15->
 forall x y g,option_map(place i)(src x y)=Some g->good(i x)(i y)g.
Proof. intros B x y g E;split;[eapply inherit;eauto|];destruct(src x y)as[r|]eqn:R;try discriminate;inversion E;rewrite regraph_size;destruct(Sig _ _ _ R)as(_&_&_&_&_&H);lia. Qed.
Lemma geo_side x y g:alg x y=Some g->good x y g.
Proof. unfold alg;destruct(decode x)eqn:X,(decode y)eqn:Y;try discriminate;intro E;rewrite <-(geo_decode _ X),<-(geo_decode _ Y);exact(@copied _ geom _ _ _ _ geo_pol geo_arity G.signature ltac:(lia) _ _ _ E). Qed.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?15)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[[a|a]|a|a]|a|a],c;try destruct a;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 15.
Proof. intros x y g E;assert(Good:good x y g).
 { destruct y as[b|b|c];[destruct x as[a|a|a];try discriminate;eapply(@copied _ Main _ _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)Q.signature);[lia|exact E]|apply geo_side,E|].
   pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];unfold good,intact;repeat split;auto using conservation,internal_ok. } unfold good,intact in Good;tauto. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Definition single {A:Set}(xy:cursor bytes):term symbol A:=node(sort RadixPorts.Single)[word(fst xy);word(snd xy)].
Definition script {A:Set} row:=rename Main(@Q.script_leaf A row).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma sub_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma main_word {A:Set} bs:rename Main(@Q.word A bs)=word bs.
Proof. unfold Q.word;rewrite rename_twice;reflexivity. Qed.
Lemma geo_word {A:Set} bs:rename geom(@G.word A bs)=word bs.
Proof. unfold G.word;rewrite rename_twice;reflexivity. Qed.
Lemma sub_script {A B:Set}(t:A->term symbol B) r:sub_term t(script r)=script r.
Proof. unfold script,Q.script_leaf;rewrite !RadixOpenPorts.lit_term;apply RadixReplyTraversal.sub_material. Qed.
Definition begin_geo {A:Set} tag f k p(o:term symbol A):=
 equation(word(digits f(2^(k-1))))(node(Geo(G.Read tag initial))[word(digits f p);o]).
Lemma geo_run {A:Set} tag f k p b(o:term symbol A):0<k<=f->p<2^f->b<2^f->(tag=true->b=p/2^k)->
 line(begin_geo tag f k p o)(3*f+2)(equation(node(Geo G.Ready)
   (map(fun r=>word(expected tag f k p b p r))G.fields))o).
Proof. intros K P B E;pose proof(@G.coordinates unit tag f k p b(var tt)K P B E)as Run.
 pose proof(@RadixScatterNextLinearTrace.install _ _ unit A geom G.positive positive G.table table geo_pol geo_hit(fun _=>o)_ _ _ Run)as R.
 cbn [graft place sub_graph G.start G.begin_at G.stop G.bus rename sub_term map G.fields]in R.
 rewrite !geo_word,!sub_word in R;exact R. Qed.
Lemma home_count {A:Set} bs:forall car(o:term symbol A),
 line(equation(word bs)(bus(Count car)[o]))(2*length bs+1)
 (equation(bus Homes[word bs;word bs;word(digits(length bs)(number bs+Nat.b2n car))])o).
Proof. induction bs as[|b bs IH];intros;[apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length number];rewrite inc_word;replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IH(b && car)(bus(Save b(xorb b car))[o]))|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Lemma glue {A:Set} ls gs(o:term symbol A):line(equation(word ls)(donor D.Glue[word gs;o]))(2*length ls+1)
 (equation(donor D.Glued[word(ls++gs)])o).
Proof. pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Main Q.positive positive Q.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Main))E)(fun _=>o)_ _ _ (@Q.glued unit ls gs(var tt)))as H.
 cbn [graft place sub_graph Q.common rename sub_term map]in H;now rewrite !main_word,!sub_word in H. Qed.
Lemma lift_query {X A:Set} (f:X->term symbol A) g n h :
 RadixScatterNextLinearTrace.line Q.positive Q.table g n h ->
 line (graft Main f g) n (graft Main f h).
Proof. exact (@RadixScatterNextLinearTrace.install _ _ X A Main Q.positive positive Q.table table (fun _=>eq_refl)
 (fun p q a E=>f_equal(option_map(place Main))E) f g n h). Qed.

Definition bottom {A:Set} f id c:=rename Main(@Q.bottom A f id c).
Definition top {A:Set} f b id c:=rename Main(@Q.top A f b id c).
Lemma sub_bottom {A B:Set}(t:A->term symbol B) f id c:sub_term t(rename Main(Q.bottom f id c))=bottom f id c.
Proof. unfold bottom,Q.bottom. generalize (rev (combine (digits f c) (digits f id))).
 induction l as [|[a b]l IH];[reflexivity|].
 cbn [Q.lows Q.code sub_term rename map] in *;now rewrite IH. Qed.
Lemma sub_top {A B:Set}(t:A->term symbol B) f b id c:sub_term t(rename Main(Q.top f b id c))=top f b id c.
Proof. unfold top,Q.top. generalize (rev (digits f b)).
 induction l as [|x l IH];[apply sub_bottom|].
 cbn [Q.highs Q.code sub_term rename map] in *;now rewrite IH. Qed.
Lemma low_run {A:Set} (tag:bool) f id p c(o:term symbol A):
 let lo:=if tag then id else p in let g:=if tag then S id else 0 in let k:=if tag then id else 0 in
 line(equation(word(digits f id))(ask(Q.ReadId tag tag)[word(digits f p);word(digits f c);code(Q.F.Head true)[];code(Q.F.Head true)[];o]))
 (4*f+3) (equation(ask Q.Base[word(digits f lo);word(digits f g);word(digits f c);bottom f k c;bottom f k c])o).
Proof.
 pose proof (lift_query (fun _:unit=>o) (@Q.base_pass unit tag f id p c (var tt))) as H.
 cbn [graft place sub_graph Q.bus Q.code rename sub_term map] in H.
 rewrite !main_word,!sub_word in H. rewrite !sub_bottom in H.
 exact H. Qed.
Lemma high_run {A:Set} (tag:bool) f b id c(o:term symbol A):
 let hi:=if tag then b else 0 in let u:=if tag then 2*b else 0 in let v:=if tag then S(2*b)else 0 in
 line(equation(word(digits f b))(ask(Q.Block tag false tag)[bottom f id c;bottom f id c;o]))
 (2*f+1) (equation(ask Q.High[word(digits f hi);top f u id c;top f v id c])o).
Proof.
 pose proof (lift_query (fun _:unit=>o) (@Q.high_pass unit tag f b id c (var tt))) as H.
 cbn [graft place sub_graph Q.bus Q.code rename sub_term map] in H.
 rewrite !main_word,!sub_word,!sub_bottom,!sub_top in H. exact H. Qed.
Lemma groups_run {A:Set} f g hs0 hs1(o:term symbol A):
 line(equation(word(digits f g))(ask Q.Group[word hs0;word hs1;o]))
 (2*f+1) (equation(ask Q.Groups[word(digits f g);word(digits f g);word(digits f g++hs0);word(digits f g++hs1)])o).
Proof.
 pose proof (lift_query (fun _:unit=>o) (@Q.group_pass unit f g hs0 hs1 (var tt))) as H.
 cbn [graft place sub_graph Q.bus rename sub_term map] in H.
 rewrite !main_word,!sub_word in H. exact H. Qed.
Lemma fixed_run {A:Set} f g c x y e id b0 b1 hs0 hs1 (w h slot o:term symbol A):
 line(equation(word(digits f x))(ask Q.Left[word(digits f y);word(digits f e);word(digits f c);word(digits f g);word(digits f g);
   code Q.F.EndDigits[top f b0 id c];code Q.F.EndDigits[top f b1 id c];
   ask Q.Finish[w;h;slot;word(false::false::digits f g++hs0);word(false::false::digits f g++hs1);o]]))
 (5*f+4+1) (equation(ask Q.Done[w;word(digits f c);h;slot;
   single(Q.pair f g x hs0);single(Q.pair f g y hs1);
   script(RadixScatterNextAffineRows.component f x y c id b0 false 0 0 0);
   script(RadixScatterNextAffineRows.component f y e c id b1 false 0 0 0)])o).
Proof.
 pose (t:=fun i:nat=>match i with 0=>w|1=>h|2=>slot|_=>o end).
 pose proof (lift_query t (@Q.fixed_pass nat f g c x y e id b0 b1 hs0 hs1 (var 0)(var 1)(var 2)(var 3))) as H.
 cbn [graft place sub_graph Q.bus Q.code Q.single rename sub_term map] in H.
 rewrite !main_word,!sub_word,!sub_top in H.
 assert(Eall:forall r,sub_term t(rename Main(Q.script_leaf r))=script r)by(intro r;apply sub_script).
 rewrite !Eall in H. exact H. Qed.

Definition lo_site tag f k p b:=off tag f k p b.
Definition child_point (tag:bool) f k p b id (right:bool):=let w:=2^(k-1)in
 Point(if tag then S id else 0)(lo_site tag f k p b+if right then w else 0)
 (if tag then id else 0)(if tag then 2*b+if right then 1 else 0 else 0).
Definition par_site tag p b id:=if tag:bool then Window id b else Original p.
Definition begin_parent {A:Set} tag f k p b id h i c(o:term symbol A):=begin_geo tag f k p(bus(UseGeometry tag)[word(digits f b);word(digits f id);word(digits h i);word(digits f c);o]).
Definition packet {A:Set} f h i x:term symbol A:=single(Q.pair f(group x)(offset x)(digits h i)).
Definition program {A:Set} f c w x:term symbol A:=script(alu_row f c w x None).
Definition done_parent {A:Set} tag f k p b id h i c(o:term symbol A):=let w:=2^(k-1)in let l:=child_point tag f k p b id false in let r:=child_point tag f k p b id true in
 equation(ask Q.Done[word(digits f w);word(digits f c);word(digits h(S i));bus Slot[word(RadixLevelGather.bits f(par_site tag p b id))];
 packet f(S h)(2*i)l;packet f(S h)(S(2*i))r;program f c w l;program f c w r])o.
Lemma home {A:Set} h i(o:term symbol A):i<2^h->line(equation(word(digits h i))(bus(Count true)[o]))(2*h+1)
 (equation(bus Homes[word(digits h i);word(digits h i);word(digits h(S i))])o).
Proof. intro Fit;pose proof(@home_count A(digits h i)true o)as H;rewrite digits_length,digits_number in H by assumption;
 change(Nat.b2n true)with 1 in H;rewrite (Nat.add_1_r i)in H;exact H. Qed.
Lemma glue_fields {A:Set} f x y(o:term symbol A):line(equation(word(digits f x))(donor D.Glue[word(digits f y);o]))(2*f+1)
 (equation(donor D.Glued[word(digits f x++digits f y)])o).
Proof. pose proof(@glue A (digits f x)(digits f y)o)as H;now rewrite digits_length in H. Qed.
Lemma left_home h i:digits(S h)(2*i)=false::digits h i.
Proof. exact(RadixOperandScalar.digits_bit h false i). Qed.
Lemma right_home h i:digits(S h)(S(2*i))=true::digits h i.
Proof. exact(RadixOperandScalar.digits_bit h true i). Qed.
Definition fin {A:Set} tag f k p b id h i c(o:term symbol A):=
 let w:=2^(k-1)in let pos:=off tag f k p b in let g:=if tag then S id else 0 in let fk:=if tag then id else 0 in
 let bk:=if tag then 2*b else 0 in let bk':=if tag then S(2*b)else 0 in
 let hlo:=false::digits h i in let hhi:=true::digits h i in
 equation(ask Q.Done[word(digits f w);word(digits f c);word(digits h(S i));
 bus Slot[word(tag::digits f(if tag then id else p)++digits f(if tag then b else 0))];
 single(Q.pair f g pos hlo);single(Q.pair f g(pos+w)hhi);
 script(RadixScatterNextAffineRows.component f pos(pos+w)c fk bk false 0 0 0);
 script(RadixScatterNextAffineRows.component f(pos+w)(pos+2*w)c fk bk' false 0 0 0)])o.
Lemma final_readback {A:Set} tag f k p b id h i c(o:term symbol A):fin tag f k p b id h i c o=done_parent tag f k p b id h i c o.
Proof. unfold fin,done_parent,packet,program,child_point,par_site,lo_site,alu_row;destruct tag;
 cbn [group offset fallback_id fallback_block RadixLevelGather.bits];rewrite !Nat.add_0_r,?Nat.add_1_r,left_home,right_home;
 replace(off true f k p b+2*2^(k-1))with(off true f k p b+2^(k-1)+2^(k-1))by lia ||
 replace(off false f k p b+2*2^(k-1))with(off false f k p b+2^(k-1)+2^(k-1))by lia;try reflexivity.
 replace(off false f k p b+2*2^(k-1))with(off false f k p b+2^(k-1)+2^(k-1))by lia;reflexivity. Qed.
Theorem parent_row {A:Set} tag f k p b id h i c(o:term symbol A):0<k<=f->p<2^f->b<2^f->id<2^f->(tag=true->b=p/2^k)->i<2^h->
 line(begin_parent tag f k p b id h i c o)(18*f+2*h+20)(done_parent tag f k p b id h i c o).
Proof. intros K P B I Eq Home;rewrite <-final_readback.
 replace(18*f+2*h+20)with((3*f+2)+S((4*f+3)+S((2*f+1)+S((2*f+1)+S((2*h+1)+S((2*f+1)+S(5*f+4+1)))))))by lia.
 eapply RadixScatterNextLinearTrace.join;[apply (@geo_run A tag f k p b (bus(UseGeometry tag)
   [word(digits f b);word(digits f id);word(digits h i);word(digits f c);o]));assumption|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply (@low_run A tag f id p c)|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply (@high_run A tag f b (if tag then id else 0) c)|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply glue_fields|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply home;assumption|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply (@groups_run A f (if tag then S id else 0)(false::digits h i)(true::digits h i))|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 unfold fin. apply (@fixed_run A f (if tag then S id else 0) c (off tag f k p b)
   (off tag f k p b+2^(k-1)) (off tag f k p b+2*2^(k-1)) (if tag then id else 0)
   (if tag then 2*b else 0) (if tag then S(2*b)else 0) (false::digits h i)(true::digits h i)).
Qed.

Print Assumptions signature.
Print Assumptions parent_row.
Lemma points tag f j p b id side:child_point tag f(S j)p b id side=locate(2^j)(child(2^j)(par_site tag p b id)side).
Proof. unfold child_point,par_site,lo_site,off;replace(S j-1)with j by lia;destruct tag,side;cbn [child locate];f_equal;rewrite ?Nat.pow_succ_r';nia. Qed.
Lemma real_packet {A:Set} f h i x:group x<2^f->offset x<2^f->
 @packet A f h i x=single(RadixGatherPorts.private(keywidth f)(group_cmp f)(RadixScatterNextInputs.tag_field(keywidth f))(column_value f)(request f h(group x)(offset x)i)).
Proof. intros G P;unfold packet;rewrite Q.private_probe by assumption;reflexivity. Qed.
Print Assumptions points.
