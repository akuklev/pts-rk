(** One Euclidean ledger serves both signed runs at the attained parameters. *)
From Interpretation_of_R.functional Require Import DirectRFirstOrder.
From Pi1Limits Require Export FiniteCostReadModel.
From Pi1Limits Require FirstOrderModel GroundEmitModel GroundEmitTape GroundEmitLedgerEA FiniteCostDiagram.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
Open Scope pack_scope.
Unset Implicit Arguments.

Section Emit.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Local Abbreviation E:=(@expr M).
Definition shared (bits top per data:E) g p:=
 bits<=power(unary 0%nat(GroundEmitLedgerEA.key data data data)) /\
 GroundEmitModel.covered bits data /\
 GroundEmitModel.run bits top per data 0 (GroundEmitTape.guard g) /\
 ~GroundEmitModel.run bits top per data 0 (GroundEmitTape.query p).
Theorem produce top per data g p (receipt:signed top per data g p):
 exists bits,shared bits top per data g p.
Proof.
 destruct(GroundEmitModel.produce classic hm data)as [bits [fit coverage]].
 pose(left:=GroundEmitModel.readback classic hm bits(GroundEmitTape.guard g) 3
   (frame top per data)vtop vper vdata FirstOrder.zero coverage).
 pose(right:=GroundEmitModel.readback classic hm bits(GroundEmitTape.query p) 3
   (frame top per data)vtop vper vdata FirstOrder.zero coverage).
 rewrite GroundEmitTape.guard_type in left;rewrite GroundEmitTape.query_type in right.
 exists bits;split;[exact fit|split;[exact coverage|split;[exact(proj2 left(proj1 receipt))|]]].
 intro hit;exact(proj2 receipt(proj1 right hit)).
Qed.
Theorem from_tuple margin arity q (bd:bounded q)(wf:formula_wf TPred q=true)
 (sc:scoped arity q=true)(cls:closed(hfm_prefix arity q)=true)
 x (inside:eas_domain M superexp_cut_template x) params
 (below:forall i,(i<arity)%nat -> er_order M(params i)x)
 (bad:~sum_rel_denote M(eas_domain M superexp_cut_template)params q)b:
 let g:=Prefix.stage b in let p:=full_nat_translation margin(hfm_prefix arity q) in
 exists top per data D height cap bits,er_successor M top D /\
 eaa_index_span M(overhead(slots_of g p)(FiniteCostDiagram.vocabulary g p)+S margin)x height /\
 eas_domain M superexp_cut_template height /\ ent_bounded_tower M height cap /\
 er_order M per cap /\ er_order M data cap /\ shared bits(lit top)(lit per)(lit data)g p /\
 signed(lit top)(lit per)(lit data)g p /\ ~FirstOrderModel.formula_at (arithmetic(M:=M)) empty_env(Reading.close g p).
Proof.
 intros g p;destruct(FiniteCostReadModel.from_tuple classic hm margin arity q bd wf sc cls x inside params below bad b)
   as(top & per & data & D & height & cap & base & span & funded & tower & sp & sd & signed_pair & fail).
 destruct(produce _ _ _ _ _ signed_pair)as [bits rows].
 exists top,per,data,D,height,cap,bits;split;[exact base|split;[exact span|split;[exact funded|split;[exact tower|
 split;[exact sp|split;[exact sd|split;[exact rows|auto]]]]]]].
Qed.
End Emit.
Print Assumptions produce.
Print Assumptions from_tuple.
