import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickHullGapSharedCanonicalProgram


/-! # §4.31 Original argument columns of the shared Skolem program -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

section Syntax

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

set_predicate_rule js_original_shared_entry := Formula.satisfies_orderedPairMem_iff
set_predicate_rule js_original_shared_pair := OrderedPairConvention.Interpretation.satisfies_code_iff

/-- Read an actual argument graph out of the original key at a numbered application. -/
set_predicate Js_gap_original_shared_args_d / js_gap_original_shared_args_m
    (listing rows K p args) in M using J :=
  ⟪∃ x key label,
    js_original_shared_entry(p, x, listing) ∧
    js_original_shared_entry(x, key, rows) ∧
    js_original_shared_pair(key, label, args) ∧
    js_original_shared_entry(key, x, K)⟫

/-- The filled column has the domain of the original finite argument graph. -/
set_predicate Js_gap_original_shared_column_d / js_gap_original_shared_column_m
    (ω point originals p f) in M using J :=
  ⟪∃ args arity, js_original_shared_entry(p, args, originals) ∧
    Formula.satisfies_isDomain_iff(arity, args) ∧
    senv_fill_sat_l(ω, point, arity, args, f)⟫

/-- The real-witness branch of the original canonical choice at a numbered application. -/
set_predicate Js_gap_original_shared_real_d / js_gap_original_shared_real_m
    (ω source X point listing rows K originals p) in M using J :=
  ⟪∃ x key label args a i,
    js_original_shared_entry(p, x, listing) ∧
    js_original_shared_entry(x, key, rows) ∧
    js_original_shared_entry(p, args, originals) ∧
    js_original_shared_pair(key, label, args) ∧ js_original_shared_entry(key, x, K) ∧
    js_original_shared_pair(label, a, i) ∧
    ssk_wit_sat_l(ω, source, X, point, a, i, args, x)⟫

/-- The copy maps determine the witness coordinate and the raw program root. -/
set_predicate Js_gap_original_shared_root_d / js_gap_original_shared_root_m
    (members p data j v) in M using J :=
  ⟪∃ saved coordinate map label route a i H r,
    js_original_shared_entry(p, saved, members) ∧
    js_original_shared_pair(saved, coordinate, map) ∧
    js_original_shared_pair(data, label, route) ∧
    js_original_shared_pair(label, a, i) ∧ js_original_shared_pair(a, H, r) ∧
    js_original_shared_entry(i, j, coordinate) ∧ js_original_shared_entry(r, v, map)⟫

/-- The compiled existential reads the branch indicated by the original colour. -/
private set_predicate Js_gap_original_shared_branch_test_d / js_gap_original_shared_branch_test_m
    (X R E n F records members real p f) in M using J :=
  ⟪∃ data j v, js_original_shared_entry(p, data, records) ∧
    Js_gap_original_shared_root_d(members, p, data, j, v) ∧
    (p ∈ real ↔ ∃ z ∈ X, ∃ h,
      senv_update_sat_l(f, j, z, h) ∧ ssat_sat_l(X, R, E, F, n, v, h))⟫

/-- A set-sized family of the original branches as read in one assignment. -/
set_predicate Js_gap_original_shared_hit_d / js_gap_original_shared_hit_m
    (X R E n F records members p f) in M using J :=
  ⟪∃ data j v, js_original_shared_entry(p, data, records) ∧
    Js_gap_original_shared_root_d(members, p, data, j, v) ∧
    ∃ z ∈ X, ∃ h, senv_update_sat_l(f, j, z, h) ∧ ssat_sat_l(X, R, E, F, n, v, h)⟫

private set_predicate Js_gap_original_shared_branch_prefix_d / js_gap_original_shared_branch_prefix_m
    (ω X R E n F records members real u Q s b m G r) in M using J :=
  ⟪sfm_sat_l(ω, m, G) ∧ Formula.satisfies_isRestriction_iff(Q, G, u) ∧ r ∈ m ∧
    ∀ f ∈ E, (ssat_sat_l(X, R, E, G, m, r, f) ↔
      ssat_sat_l(X, R, E, Q, u, s, f) ∧
      ∀ p ∈ b, ∀ data, js_original_shared_entry(p, data, records) →
        Js_gap_original_shared_branch_test_d(X, R, E, n, F, records, members, real, p, f))⟫

end Syntax

variable (V : M.Models ZFC)

private theoremₛ js_gap_original_shared_arity_l
    {ω source X point T D K seed hull trace value nodes active ranks rows
      x key label args : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (xKey : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows) (keyCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes key label args) :
    ∃ arity, M.mem arity ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity nodes := by
  obtain_dep ⟨_, _, _, arity, other, tag, _, _, _, inOmega, fn, _, code, _, descent⟩ :=
    (certificate.row x key xKey).1
  have same := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective keyCode code).2
  subst other
  refine ⟨arity, inOmega, fn.1, fn.2.1, fun i hi => ?_⟩
  obtain_dep ⟨y, _, iy⟩ := fn.2.2 i hi
  obtain_dep ⟨j, _, yj⟩ := descent i y iy
  exact ⟨y, certificate.rankFunction.input_mem_of_pairMember yj, iy⟩

/-- The domain is precisely the set of active slots. Every column is the actual
finite argument graph of its old key, with all values in the closed dependency graph. -/
theoremₛ Js_gap_internal_finite_dependency_d.original_shared_arguments_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages root : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root)
    (hullX : M.MemberSubset hull X) :
    ∃ originals, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) originals applications S ∧
      (∀ p args, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p args originals ↔
        M.mem p applications ∧ Js_gap_original_shared_args_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows K p args) ∧
      ∀ p args, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p args originals →
        ∃ arity, M.mem arity ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity nodes := by
  have nodesX : M.MemberSubset nodes X :=
    fun x hx => hullX x (certificate.subsetHull x hx)
  obtainₛ originals, fn, read := ⟪p ∈ applications ↦ args ∈ S |
    Js_gap_original_shared_args_d(listing, rows, K, p, args)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro p hp
    obtain_dep ⟨_, x, px, xActive⟩ := (layout.applications p).mp hp
    obtain_dep ⟨key, _, xKey⟩ := certificate.rowFunction.2.2 x xActive
    obtain_dep ⟨_, _, _, _, args, label, _, _, _, _, _, _, code, chosen, _⟩ :=
      (certificate.row x key xKey).1
    exact ⟨args, x, key, label, px, xKey, code, chosen⟩
  case unique =>
    intro p _ args other h h'
    obtain_dep ⟨x, key, _, px, xKey, code, _⟩ := h
    obtain_dep ⟨y, otherKey, _, py, yKey, otherCode, _⟩ := h'
    have sameNode := layout.listing.1.1.1.2 p x y px py
    subst y
    have sameKey := certificate.rowFunction.1.2 x key otherKey xKey yKey
    subst otherKey
    exact ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code otherCode).2
  case bound =>
    intro p args _ h
    obtain_dep ⟨x, key, _, _, xKey, code, _⟩ := h
    obtain_dep ⟨arity, arityω, argsFn⟩ := js_gap_original_shared_arity_l V certificate xKey code
    exact (skolem.params args).mpr ⟨arity, arityω, argsFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) nodesX⟩
  refine ⟨originals, fn, read, fun p args pa => ?_⟩
  obtain_dep ⟨x, key, _, _, xKey, code, _⟩ := ((read p args).mp pa).2
  exact js_gap_original_shared_arity_l V certificate xKey code

/-- Fill directly from the archived columns of the old Skolem keys. -/
private theoremₛ js_gap_original_shared_columns_l
    {ω X E point originals applications S nodes : M.Domain}
    (originalsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) originals applications S)
    (arities : ∀ p args, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p args originals →
      ∃ arity, M.mem arity ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity nodes)
    (nodesX : M.MemberSubset nodes X) (pointX : M.mem point X)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) :
    ∃ columns, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) columns applications E ∧
      ∀ p f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f columns ↔
        M.mem p applications ∧ Js_gap_original_shared_column_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point originals p f := by
  have existsColumn p (hp : M.mem p applications) :
      ∃ f, M.mem f E ∧ Js_gap_original_shared_column_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point originals p f := by
    obtain_dep ⟨args, _, pa⟩ := originalsFn.2.2 p hp
    obtain_dep ⟨arity, _, argsFn⟩ := arities p args pa
    obtain_dep ⟨f, fill, fFn⟩ :=
      senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) (argsFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) nodesX) pointX
    exact ⟨f, (space f).mpr fFn, args, arity, pa, argsFn.2.1, fill⟩
  have unique p f g (h : Js_gap_original_shared_column_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point originals p f)
      (h' : Js_gap_original_shared_column_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point originals p g) : f = g := by
    obtain_dep ⟨args, arity, pa, dom, fill⟩ := h
    obtain_dep ⟨other, n, pb, otherDom, otherFill⟩ := h'
    have sameArgs := originalsFn.1.2 p args other pa pb
    subst other
    have sameArity := dom.eq (ZFC.models_zf_l V).1 otherDom
    subst n
    exact senv_fill_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 fill otherFill
  obtainₛ columns, fn, read := ⟪p ∈ applications ↦ f ∈ E |
    Js_gap_original_shared_column_d(ω, point, originals, p, f)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case bound =>
    intro p f hp hf
    obtain_dep ⟨g, gE, hg⟩ := existsColumn p hp
    exact (unique p g f hg hf) ▸ gE
  exact ⟨columns, fn, read⟩

include V in
/-- Recover the exact routing equality when the low slots retain their original values. -/
private theoremₛ js_gap_original_shared_route_l
    {nodes slots ω X base numbering route args arity : M.Domain}
    (baseFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X)
    (numberFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering nodes slots)
    (oldValues : ∀ x p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)
    (layout : Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering args route)
    (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity nodes) :
    Js_gap_internal_argument_slots_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base route args := by
  refine ⟨argsFn.1.1, fun i y => ⟨?_, ?_⟩⟩
  · intro iy
    obtain_dep ⟨p, _, yp⟩ := numberFn.2.2 y (argsFn.output_mem_of_pairMember iy)
    exact ⟨p, (layout.2 i p).mpr ⟨y, iy, yp⟩, oldValues y p yp⟩
  · rintro ⟨p, ip, py⟩
    obtain_dep ⟨x, ix, xp⟩ := (layout.2 i p).mp ip
    exact baseFn.1.2 p x y (oldValues x p xp) py ▸ ix

/-- The original columns supply the input rows of the joined program. -/
private theoremₛ js_gap_original_shared_inputs_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages root records alphabet base E : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root)
    (hullX : M.MemberSubset hull X) (baseFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X)
    (oldValues : ∀ x p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (recordsRead : ∀ p data, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records →
      Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data) :
    ∃ originals columns, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) originals applications S ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) columns applications E ∧
      (∀ p args, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p args originals ↔
        M.mem p applications ∧ Js_gap_original_shared_args_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows K p args) ∧
      (∀ p f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f columns →
        Js_gap_join_inputs_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point base records p f) := by
  obtain_dep ⟨originals, originalsFn, originalsRead, arities⟩ :=
    certificate.original_shared_arguments_l V skolem layout hullX
  have nodesX : M.MemberSubset nodes X :=
    fun x hx => hullX x (certificate.subsetHull x hx)
  obtain_dep ⟨columns, columnsFn, columnsRead⟩ :=
    js_gap_original_shared_columns_l V originalsFn arities nodesX skolem.point space
  refine ⟨originals, columns, originalsFn, columnsFn, originalsRead, fun p f pf => ?_⟩
  obtain_dep ⟨hp, args, arity, pa, dom, fill⟩ := (columnsRead p f).mp pf
  obtain_dep ⟨data, _, pd⟩ := recordsFn.2.2 p hp
  obtain_dep ⟨x, key, _, _, _, n, original, label, route, px, _, row, code, routeFn,
    routes, _⟩ := certificate.numbered_row_reads_l V skolem layout (recordsRead p data pd)
  have po := (originalsRead p original).mpr
    ⟨hp, x, key, label, px, row.rowEntry, row.labelCode, row.output⟩
  have sameArgs := originalsFn.1.2 p args original pa po
  subst original
  have sameArity := dom.eq (ZFC.models_zf_l V).1 row.argsFunction.2.1
  subst arity
  have argsNodes : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args n nodes := by
    refine ⟨row.argsFunction.1, row.argsFunction.2.1, fun i hi => ?_⟩
    obtain_dep ⟨y, _, iy⟩ := row.argsFunction.2.2 i hi
    obtain_dep ⟨j, _, yj⟩ := row.descent i y iy
    exact ⟨y, certificate.rankFunction.input_mem_of_pairMember yj, iy⟩
  exact ⟨data, label, route, n, args, pd, code, routeFn.2.1,
    js_gap_original_shared_route_l V baseFn layout.numbering.1.1 oldValues routes argsNodes, fill⟩

include V in
private theoremₛ js_gap_original_shared_colour_read_l
    {ω source X point listing rows K originals applications real p x key label args a i : M.Domain}
    (listingFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing) (rowsFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows)
    (originalsFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) originals)
    (colour : ∀ p, M.mem p real ↔ M.mem p applications ∧
      Js_gap_original_shared_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point listing rows K originals p)
    (hp : M.mem p applications) (px : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x listing)
    (xKey : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows) (pa : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p args originals)
    (keyCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes key label args) (chosen : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key x K)
    (labelCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes label a i) :
    M.mem p real ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point a i args x := by
  constructor
  · intro h
    obtain_dep ⟨y, other, tag, otherArgs, b, j, py, yKey, pb, code, _, tagCode, wit⟩ := ((colour p).mp h).2
    have sameNode := listingFn.2 p x y px py
    subst y
    have sameKey := rowsFn.2 x key other xKey yKey
    subst other
    have sameArgs := originalsFn.2 p args otherArgs pa pb
    subst otherArgs
    have sameLabel := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective keyCode code).1
    subst tag
    obtain ⟨sameFormula, sameCoordinate⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective labelCode tagCode
    subst b
    subst j
    exact wit
  · intro wit
    exact (colour p).mpr ⟨hp, x, key, label, args, a, i, px, xKey, pa, keyCode, chosen, labelCode, wit⟩

/-- Read the endpoints of one copied row and their uniqueness from its two maps. -/
private theoremₛ js_gap_original_shared_root_l
    {ω width records n F members p data : M.Domain}
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (pWidth : M.mem p width) (pd : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records) :
    ∃ j v, Js_gap_original_shared_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j v ∧ M.mem j ω ∧ M.mem v n ∧
      ∀ j' v', Js_gap_original_shared_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j' v' → j' = j ∧ v' = v := by
  obtain_dep ⟨saved, ps, row⟩ := joined.lookup_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pWidth pd
  obtain_dep ⟨label, route, a, i, _, H, r, _, _, j, coordinate, map, v, dataCode, labelCode,
    original, _, savedCode, column, ij, _, copy, rv, hv, _⟩ := row.root_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V)
  refine ⟨j, v, ⟨saved, coordinate, map, label, route, a, i, H, r, ps, savedCode, dataCode,
    labelCode, original.1, ij, rv⟩, column.1.1.output_mem_of_pairMember ij, hv, ?_⟩
  rintro j' v' ⟨saved', coordinate', map', label', route', a', i', H', r', ps', savedCode',
    dataCode', labelCode', formulaCode', ij', rv'⟩
  have sameSaved := joined.1.2.1.2 p saved saved' ps ps'
  subst saved'
  obtain ⟨sameColumn, sameMap⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective savedCode savedCode'
  subst coordinate'
  subst map'
  have sameLabel := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective dataCode dataCode').1
  subst label'
  obtain ⟨sameFormula, sameWitness⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective labelCode labelCode'
  subst a'
  subst i'
  have sameRoot := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective original.1 formulaCode').2
  subst r'
  exact ⟨column.1.1.1.2 i j' j ij' ij, copy.2.1.1.1.2 r v' v rv' rv⟩

/-- Install the original argument columns in the existing joined program. The
colour is read from each original Skolem choice and from the copied row of
that same program. It records existence even when the selected value equals
the default point. -/
private theoremₛ js_gap_instantiate_original_shared_l
    {ω source X R point L C S T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages root records alphabet routeSpace
      base E n F members : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root)
    (hullX : M.MemberSubset hull X) (baseFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X)
    (oldValues : ∀ x p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (recordsRead : ∀ p data, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records →
      Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace)
    (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members) :
    ∃ originals columns real g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) originals applications S ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) columns applications E ∧ M.MemberSubset real applications ∧ M.mem g E ∧
      (∀ p, M.mem p real ↔ M.mem p applications ∧
        Js_gap_original_shared_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point listing rows K originals p) ∧
      (∀ p x, M.mem p width → (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x g ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)) ∧
      (∀ p saved coordinate map f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p saved members → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes saved coordinate map →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f columns → Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g) ∧
      (∀ p f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f columns → Js_gap_join_inputs_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point base records p f) ∧
      ∀ p data x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x listing →
        ∃ j v,
          Js_gap_original_shared_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j v ∧ M.mem j ω ∧ M.mem v n ∧
          (M.mem p real ↔ ∃ z, M.mem z X ∧ ∃ h,
            Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g j z h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) ∧
          ((M.mem p real ∧ (∃ h, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g j x h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) ∧
            ¬ ∃ z, M.mem z X ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z x L ∧ ∃ h,
              Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g j z h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) ∨
            (¬ M.mem p real ∧ x = point)) := by
  obtain_dep ⟨originals, columns, originalsFn, columnsFn, originalsRead, inputs⟩ :=
    js_gap_original_shared_inputs_l V certificate table.skolem layout hullX baseFn oldValues
      space recordsFn recordsRead
  obtainₛ real, colour := ⟪p ∈ applications |
    Js_gap_original_shared_real_d(ω, source, X, point, listing, rows, K, originals, p)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨g, gE, low, agree, _⟩ :=
    js_gap_join_shared_env_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω layout.widthMem layout.widthMem joined recordsFn space baseFn columnsFn
  refine ⟨originals, columns, real, g, originalsFn, columnsFn, fun p hp => ((colour p).mp hp).1,
    gE, colour, low, agree, inputs, fun p data x pd px => ?_⟩
  have hp := recordsFn.input_mem_of_pairMember pd
  have pWidth := layout.slotsBelow p ((layout.applications p).mp hp).1
  have slotsω : M.MemberSubset slots ω :=
    fun q hq => hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width layout.widthMem q (layout.slotsBelow q hq)
  obtain_dep ⟨f, _, pf⟩ := columnsFn.2.2 p hp
  obtain_dep ⟨y, key, label, original, route, py, yKey, oldCode, dataCode, oldRoute⟩ := recordsRead p data pd
  have sameNode := layout.listing.1.1.1.2 p x y px py
  subst y
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, chosen, _⟩ := (certificate.row x key yKey).1
  have pa := (originalsRead p original).mpr ⟨hp, x, key, label, px, yKey, oldCode, chosen⟩
  obtain_dep ⟨arity, _, argsFn⟩ := js_gap_original_shared_arity_l V certificate yKey oldCode
  have composition :=
    js_gap_original_shared_route_l V baseFn layout.numbering.1.1 oldValues oldRoute argsFn
  obtain_dep ⟨saved, ps, compiled⟩ := joined.lookup_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pWidth pd
  obtain_dep ⟨tag, route', a, i, _, H, r, _, renamed, j, coordinate, map, v, code, labelCode,
    form, renamedForm, savedCode, column, ij, renamedRows, copied, rv, vIn, _⟩ := compiled.root_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V)
  obtain ⟨sameLabel, sameRoute⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective dataCode code
  subst tag
  subst route'
  obtain_dep ⟨_, _, other, routeIn, code'⟩ := (product data).mp (recordsFn.output_mem_of_pairMember pd)
  have sameRoute := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective dataCode code').2
  subst other
  obtain_dep ⟨arity', arityω, routeFn⟩ := (routes route).mp routeIn
  obtain_dep ⟨args, actualFn, argsRead, fill⟩ := (inputs p f pf).read_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V)
    recordsFn pd dataCode routeFn slotsω baseFn
  have sameArgs := argsRead.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 composition.1
    (fun k z => (argsRead.2 k z).trans (composition.2 k z).symm)
  subst args
  have witness (z : M.Domain) (hz : M.mem z X) :=
    js_gap_join_updated_root_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) model form renamedForm renamedRows copied rv column.1 ij
      arityω actualFn table.skolem.point fill space gE (agree p saved coordinate map f ps savedCode pf) hz
  have rootSpec : Js_gap_original_shared_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j v :=
    ⟨saved, coordinate, map, label, route, a, i, H, r, ps, savedCode, dataCode, labelCode, form.1, ij, rv⟩
  have jω := column.1.1.output_mem_of_pairMember ij
  have realRead := js_gap_original_shared_colour_read_l V layout.listing.1.1.1
    certificate.rowFunction.1 originalsFn.1 colour hp px yKey pa oldCode chosen labelCode
  have existsRead := exists_congr fun z => and_congr_right fun hz => witness z hz
  have xX := baseFn.output_mem_of_pairMember (oldValues x p ((layout.inverse p x).mp px))
  rcases table.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) labelCode oldCode chosen with ⟨atX, noEarlier⟩ | ⟨noWitness, same⟩
  · have realP := realRead.mpr atX
    refine ⟨j, v, rootSpec, jω, vIn, ?_,
      Or.inl ⟨realP, (witness x xX).mp atX, ?_⟩⟩
    · exact ⟨fun _ => ⟨x, xX, (witness x xX).mp atX⟩, fun _ => realP⟩
    · rintro ⟨z, hz, previous, hzWit⟩
      exact noEarlier ⟨z, hz, previous, (witness z hz).mpr hzWit⟩
  · have noReal : ¬ M.mem p real := fun h => noWitness ⟨x, xX, realRead.mp h⟩
    exact ⟨j, v, rootSpec, jω, vIn,
      ⟨fun h => (noReal h).elim, fun h => (noWitness (existsRead.mpr h)).elim⟩,
      Or.inr ⟨noReal, same⟩⟩

/-- Compile all the original branch tests into the same program, keeping its raw rows. -/
private theoremₛ js_gap_append_original_shared_colour_l
    {ω X R E width applications alphabet records members real n F u Q s : M.Domain}
    (hω : M.IsOmega ω) (widthω : M.mem width ω) (appsBelow : M.MemberSubset applications width)
    (raw : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (body : Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F u Q s)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω u Q m G k ∧ ∀ f, M.mem f E →
      (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G m k f ↔ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E Q u s f ∧
        ∀ p, M.mem p applications →
          Js_gap_original_shared_branch_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members real p f) := by
  classical
  have program (p data : M.Domain) (pd : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records)
      (j v : M.Domain) (origin : Js_gap_original_shared_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j v)
      (unique : ∀ j' v', Js_gap_original_shared_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j' v' → j' = j ∧ v' = v)
      (f : M.Domain) :
      Js_gap_original_shared_branch_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members real p f ↔
        (M.mem p real ↔ ∃ z, M.mem z X ∧ ∃ h,
          Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f j z h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) := by
    constructor
    · rintro ⟨d, j', v', pd', other, truth⟩
      have same := recordsFn.1.2 p data d pd pd'
      subst d
      obtain ⟨sameJ, sameV⟩ := unique j' v' other
      subst j'
      subst v'
      exact truth
    · exact fun truth => ⟨data, j, v, pd, origin, truth⟩
  have all : ∀ b, M.mem b ω → M.MemberSubset b width →
      ∃ m G k, Js_gap_original_shared_branch_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
        ω X R E n F records members real u Q s b m G k := by
    apply hω.induction
    · obtainₛ good, read := ⟪b ∈ ω | b ⊆ width → ∃ m G r,
        Js_gap_original_shared_branch_prefix_d(ω, X, R, E, n, F, records, members, real, u, Q, s, b, m, G, r)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      exact ⟨good, read⟩
    · intro zero empty _
      have self : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Q Q u :=
        ⟨body.program.2.1.2.1.1, fun r d =>
          ⟨fun rd => ⟨(body.program.2.1.2.2 r).mpr ⟨d, rd⟩, rd⟩, And.right⟩⟩
      exact ⟨u, Q, s, body.program, self, body.root, fun f _ =>
        ⟨fun truth => ⟨truth, fun p hp => (empty p hp).elim⟩, And.left⟩⟩
    · intro b bω ih next succ nextBelow
      have bBelow : M.MemberSubset b width := fun p hp =>
        nextBelow p ((succ p).mpr (Or.inl hp))
      obtain_dep ⟨m, G, r, here, cut, rIn, read⟩ := ih bBelow
      have old : Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω u Q m G r :=
        ⟨here, cut, sfm_prefix_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) body.program here cut, rIn⟩
      have actual := body.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) old
      by_cases active : M.mem b applications
      · obtain_dep ⟨data, _, bd⟩ := recordsFn.2.2 b active
        obtain_dep ⟨j, v, origin, jω, vn, unique⟩ :=
          js_gap_original_shared_root_l V joined (appsBelow b active) bd
        obtain_dep ⟨u, H, s, existsBuild, readExists⟩ :=
          sfm_ex_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω here jω (actual.span v vn)
        have readHit f (fE : M.mem f E) :
            Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E H u s f ↔ ∃ z, M.mem z X ∧ ∃ h,
              Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f j z h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h := by
          refine (readExists X R E f fE).trans ⟨?_, ?_⟩
          · rintro ⟨z, h, hz, update, truth⟩
            exact ⟨z, hz, h, update, (actual.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) raw vn X R E h).mpr truth⟩
          · rintro ⟨z, hz, h, update, truth⟩
            exact ⟨z, h, hz, update, (actual.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) raw vn X R E h).mp truth⟩
        obtain_dep ⟨l, P, t, test, readTest⟩ :
            ∃ l P t, Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω m G l P t ∧ ∀ f, M.mem f E →
              (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E P l t f ↔
                Js_gap_original_shared_branch_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members real b f) := by
          by_cases hb : M.mem b real
          · refine ⟨u, H, s, existsBuild, fun f fE => (readHit f fE).trans ?_⟩
            exact ⟨fun hit => (program b data bd j v origin unique f).mpr ⟨fun _ => hit, fun _ => hb⟩,
              fun hit => ((program b data bd j v origin unique f).mp hit).mp hb⟩
          · obtain_dep ⟨l, P, t, neg, readNeg⟩ :=
              sfm_neg_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω existsBuild.program existsBuild.root
            refine ⟨l, P, t, existsBuild.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) neg, fun f fE =>
              (readNeg X R E f fE).trans ((not_congr (readHit f fE)).trans ?_)⟩
            exact ⟨fun absent => (program b data bd j v origin unique f).mpr
              ⟨fun h => (hb h).elim, fun hit => (absent hit).elim⟩,
              fun h hit => hb (((program b data bd j v origin unique f).mp h).mpr hit)⟩
        obtain_dep ⟨q, Q, z, both, readBoth⟩ :=
          sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω test.program (test.span r rIn) test.root
        refine ⟨q, Q, z, both.program, (old.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (test.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) both)).cut, both.root, ?_⟩
        intro f fE
        refine (readBoth X R E f fE).trans
          ((and_congr ((test.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) here rIn X R E f).symm.trans (read f fE)) (readTest f fE)).trans ?_)
        constructor
        · rintro ⟨⟨bodyTruth, earlier⟩, last⟩
          refine ⟨bodyTruth, fun p hp d dp => ?_⟩
          rcases (succ p).mp hp with small | sameMembers
          · exact earlier p small d dp
          · have same := (ZFC.models_zf_l V).1.eq_of_same_members p b sameMembers
            exact same.symm ▸ last
        · rintro ⟨bodyTruth, allTests⟩
          exact ⟨⟨bodyTruth, fun p hp d dp => allTests p ((succ p).mpr (Or.inl hp)) d dp⟩,
            allTests b succ.predecessor_mem data bd⟩
      · refine ⟨m, G, r, here, cut, rIn, fun f fE => (read f fE).trans (and_congr_right fun _ => ?_)⟩
        constructor
        · intro earlier p hp d dp
          rcases (succ p).mp hp with small | sameMembers
          · exact earlier p small d dp
          · have same := (ZFC.models_zf_l V).1.eq_of_same_members p b sameMembers
            exact (active (same ▸ recordsFn.input_mem_of_pairMember dp)).elim
        · exact fun allTests p hp d dp => allTests p ((succ p).mpr (Or.inl hp)) d dp
  obtain_dep ⟨m, G, k, built, cut, root, read⟩ := all width widthω (fun _ hp => hp)
  refine ⟨m, G, k, ⟨built, cut, sfm_prefix_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) body.program built cut, root⟩,
    fun f fE => (read f fE).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun h p hp =>
    let ⟨data, _, pd⟩ := recordsFn.2.2 p hp
    h p (appsBelow p hp) data pd,
    fun h p _ _ pd => h p (recordsFn.input_mem_of_pairMember pd)⟩

private theoremₛ js_gap_original_shared_witness_agree_l
    {ω X R E n F b f g j v z : M.Domain}
    (program : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (support : Sbound_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F b) (vIn : M.mem v n)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (fE : M.mem f E) (gE : M.mem g E)
    (jω : M.mem j ω) (zX : M.mem z X) (agree : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b f g) :
    (∃ k, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f j z k ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v k) ↔
      ∃ k, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g j z k ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v k := by
  have transfer {left right : M.Domain}
      (leftE : M.mem left E) (rightE : M.mem right E) (same : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b left right)
      (hit : ∃ k, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) left j z k ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v k) :
      ∃ k, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) right j z k ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v k := by
    obtain_dep ⟨k, update, truth⟩ := hit
    obtain_dep ⟨l, put, lFn⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) ((space right).mp rightE) jω zX
    have kE := (space k).mpr (update.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ((space left).mp leftE) jω zX)
    exact ⟨l, put, (ssat_agree_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) program support space vIn kE ((space l).mpr lFn)
      (same.update_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) update put)).mp truth⟩
  exact ⟨transfer fE gE agree, transfer gE fE (agree.symm_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))))⟩

private theoremₛ js_gap_patch_original_shared_l
    {ω X E width slots b point pointSlot links records members columns
      applications alphabet T routeSpace n F base g : M.Domain}
    (hω : M.IsOmega ω) (widthω : M.mem width ω) (bω : M.mem b ω) (widthB : M.mem width b)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (gE : M.mem g E)
    (baseFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X)
    (pointRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point base) (pointOutside : ¬ M.mem pointSlot b)
    (slotsBelow : M.MemberSubset slots width)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace) (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (columnsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) columns applications E)
    (inputs : ∀ p f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f columns → Js_gap_join_inputs_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point base records p f)
    (agree : ∀ p saved coordinate map f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p saved members → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes saved coordinate map →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p f columns → Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g)
    (low : ∀ p x, M.mem p width → (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x g ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base))
    (linkRead : ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links ↔ M.mem j b ∧
      Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q) :
    ∃ f, M.mem f E ∧ Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b base f ∧ Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b f g ∧
      (∀ p x, M.mem p width → (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)) ∧
      ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links →
        ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x f := by
  have slotsω : M.MemberSubset slots ω := fun q hq =>
    hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) width widthω q (slotsBelow q hq)
  have hColumn {p data saved coordinate map : M.Domain}
      (pd : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records) (ps : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p saved members)
      (code : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes saved coordinate map) :
      Js_gap_join_column_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width p coordinate := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, other, _, _, _, _, _, otherCode, column, _, _, _⟩ :=
      joined.2 p data saved pd ps
    exact ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective otherCode code).1 ▸ column
  obtain_dep ⟨f, fFn, head, tail⟩ :=
    senv_patch_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) baseFn ((space g).mp gE) (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) b bω)
  have fLow p x (hp : M.mem p width) : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base :=
    (head p x ((hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) b bω).transitive width widthB p hp)).symm.trans (low p x hp)
  refine ⟨f, (space f).mpr fFn, tail, fun j x jb => (head j x jb).symm, fLow, fun j q jq x => ?_⟩
  obtain_dep ⟨jb, p, data, label, route, saved, coordinate, map, i, pd, code, ps, savedCode, ij, src⟩ :=
    (linkRead j q).mp jq
  obtain_dep ⟨fCol, fColE, pf⟩ := columnsFn.2.2 p (recordsFn.input_mem_of_pairMember pd)
  obtain_dep ⟨_, _, other, inSpace, pair⟩ := (product data).mp (recordsFn.output_mem_of_pairMember pd)
  have sameRoute := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code pair).2
  subst other
  obtain_dep ⟨arity, _, routeFn⟩ := (routes route).mp inSpace
  obtain_dep ⟨args, _, argRows, fill⟩ :=
    (inputs p fCol pf).read_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) recordsFn pd code routeFn slotsω baseFn
  have iω := (hColumn pd ps savedCode).1.1.input_mem_of_pairMember ij
  have value := (head j x jb).symm.trans
    ((agree p saved coordinate map fCol ps savedCode pf i j x ij).symm.trans (fill.2 i x))
  rcases src with iq | ⟨none, same⟩
  · have inside := routeFn.input_mem_of_pairMember iq
    refine value.trans (Iff.trans (?_ : _ ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x base)
      (fLow q x (slotsBelow q (routeFn.output_mem_of_pairMember iq))).symm)
    constructor
    · rintro ⟨_, ⟨_, ix⟩ | ⟨outside, _⟩⟩
      · obtain_dep ⟨q', iq', q'x⟩ := (argRows.2 i x).mp ix
        exact (routeFn.1.2 i q' q iq' iq) ▸ q'x
      · exact (outside inside).elim
    · exact fun qx => ⟨iω, Or.inl ⟨inside, (argRows.2 i x).mpr ⟨q, iq, qx⟩⟩⟩
  · subst q
    have outside : ¬ M.mem i arity := fun hi =>
      let ⟨q, _, iq⟩ := routeFn.2.2 i hi
      none ⟨q, iq⟩
    refine value.trans (Iff.trans (?_ : _ ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot x base)
      (tail pointSlot (baseFn.input_mem_of_pairMember pointRow) pointOutside x))
    constructor
    · rintro ⟨_, ⟨inside, _⟩ | ⟨_, rfl⟩⟩
      · exact (outside inside).elim
      · exact pointRow
    · exact fun px => ⟨iω, Or.inr ⟨outside, baseFn.1.2 pointSlot x point px pointRow⟩⟩

private theoremₛ js_gap_reflect_original_shared_colour_l
    {ω source X R point C S T D K E N base f b width applications alphabet
      records members real n F u Q s : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (subN : M.MemberSubset N X) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K N)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (fE : M.mem f E)
    (baseTail : Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b base f)
    (tailOld : ∀ j x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x base → ¬ M.mem j b → M.mem x N)
    (bω : M.mem b ω) (widthω : M.mem width ω) (appsBelow : M.MemberSubset applications width)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (raw : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (body : Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F u Q s) (bodyTruth : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E Q u s f)
    (initial : ∀ p, M.mem p applications →
      Js_gap_original_shared_branch_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members real p f) :
    ∃ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω N ∧ Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b base g ∧
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E Q u s g ∧
      ∀ p, M.mem p applications →
        (M.mem p real ↔ Js_gap_original_shared_hit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members p g) := by
  obtain_dep ⟨m, G, k, colour, readColour⟩ := js_gap_append_original_shared_colour_l V
    (X := X) (R := R) (E := E) (real := real) hω widthω appsBelow raw body recordsFn joined
  have old fSlot x (row : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) fSlot x f) (outside : ¬ M.mem fSlot b) : M.mem x N :=
    tailOld fSlot x ((baseTail fSlot (((space f).mp fE).input_mem_of_pairMember row) outside x).mpr row) outside
  have truth := (readColour f fE).mpr ⟨bodyTruth, initial⟩
  obtain_dep ⟨g, gFn, tail, reflected⟩ :=
    js_thick_gap_internal_prefix_witness_l V hω model skolem subN closed space fE colour.program
      colour.root bω old truth
  have gE := (space g).mpr (gFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) subN)
  obtain ⟨reflectedBody, branchTests⟩ := (readColour g gE).mp reflected
  refine ⟨g, gFn, fun j hj outside x =>
    (baseTail j hj outside x).trans (tail j hj outside x), reflectedBody, fun p hp => ?_⟩
  obtain_dep ⟨data, j, v, pd, origin, branch⟩ := branchTests p hp
  obtain_dep ⟨j₀, v₀, _, _, _, unique⟩ := js_gap_original_shared_root_l V joined (appsBelow p hp) pd
  exact branch.trans ⟨fun hit => ⟨data, j, v, pd, origin, hit⟩, fun hit => by
    obtain_dep ⟨d, j', v', pd', other, witness⟩ := hit
    have sameData := recordsFn.1.2 p data d pd pd'
    subst d
    obtain ⟨leftJ, leftV⟩ := unique j v origin
    obtain ⟨rightJ, rightV⟩ := unique j' v' other
    exact (rightV.trans leftV.symm) ▸ (rightJ.trans leftJ.symm) ▸ witness⟩

/-- Construct the original finite argument columns and the real-witness
colour on the same slots as the joined program. One reflection carries both
the original program body and the colour to the old hull. -/
theoremₛ Js_gap_internal_finite_dependency_d.reflect_original_shared_colour_l
    {ω source X R point L C S T D K seed hull trace value nodes active ranks rows
      width slots leaves applications numbering listing stages root records alphabet routeSpace
      N base E pointSlot b links n F members u Q s : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (layout : Js_gap_internal_dependency_layout_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω seed value nodes active ranks
      width slots leaves applications numbering listing stages root)
    (hullX : M.MemberSubset hull X)
    (subN : M.MemberSubset N X) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K N)
    (baseFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω X)
    (oldValues : ∀ x p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x p numbering → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)
    (pointRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point base) (pointOutside : ¬ M.mem pointSlot b)
    (tailOld : ∀ j x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x base → ¬ M.mem j b → M.mem x N)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X)
    (recordsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records applications alphabet)
    (recordsRead : ∀ p data, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records →
      Js_gap_internal_numbered_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) listing rows numbering p data)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) alphabet T routeSpace)
    (routes : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω slots routeSpace)
    (raw : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (joined : Js_gap_join_members_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω width records width n F members)
    (bω : M.mem b ω) (widthB : M.mem width b) (support : Sbound_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F b)
    (linkRead : ∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links ↔ M.mem j b ∧
      Js_gap_shared_slot_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) records members pointSlot j q)
    (body : Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F u Q s)
    (initialBody : ∀ f, M.mem f E → Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b base f →
      (∀ p x, M.mem p width → (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x base)) →
      (∀ j q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j q links → ∀ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j x f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x f) →
      (∀ p data x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p data records → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x listing →
        ∃ j v, Js_gap_original_shared_root_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) members p data j v ∧ M.mem j ω ∧ M.mem v n ∧
          (((∃ h, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f j x h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) ∧
            ¬ ∃ z, M.mem z X ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z x L ∧ ∃ h,
              Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f j z h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) ∨
           ((¬ ∃ z, M.mem z X ∧ ∃ h, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f j z h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) ∧ x = point))) →
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E Q u s f) :
    ∃ originals real g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) originals applications S ∧
      (∀ p, M.mem p real ↔ M.mem p applications ∧
        Js_gap_original_shared_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point listing rows K originals p) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω N ∧ Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b base g ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E Q u s g ∧
      ∀ p, M.mem p applications →
        (M.mem p real ↔ Js_gap_original_shared_hit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members p g) := by
  obtain_dep ⟨originals, columns, real, g, originalsFn, columnsFn, _, gE, colour, low, agree, inputs, read⟩ :=
    js_gap_instantiate_original_shared_l V hω model certificate table layout hullX baseFn oldValues
      space recordsFn recordsRead product routes joined
  obtain_dep ⟨f, fE, baseTail, same, fLow, linksHold⟩ :=
    js_gap_patch_original_shared_l V hω layout.widthMem bω widthB space gE baseFn pointRow pointOutside
      layout.slotsBelow recordsFn product routes joined columnsFn inputs agree low linkRead
  have hitEquiv {j v : M.Domain} (jω : M.mem j ω) (vIn : M.mem v n) :
      ∀ z, M.mem z X → ((∃ h, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g j z h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) ↔
        ∃ h, Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f j z h ∧ Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n v h) :=
    fun z hz => js_gap_original_shared_witness_agree_l V raw support vIn space gE fE
      jω hz (same.symm_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))))
  have fColour (p : M.Domain) (hp : M.mem p applications) :
      Js_gap_original_shared_branch_test_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E n F records members real p f := by
    obtain_dep ⟨data, _, pd⟩ := recordsFn.2.2 p hp
    obtain_dep ⟨_, x, px, _⟩ := (layout.applications p).mp hp
    obtain_dep ⟨j, v, origin, jω, vIn, branch, _⟩ := read p data x pd px
    exact ⟨data, j, v, pd, origin, branch.trans (exists_congr fun z =>
      and_congr_right (hitEquiv jω vIn z))⟩
  have fBody := initialBody f fE baseTail fLow linksHold (by
    intro p data x pd px
    obtain_dep ⟨j, v, origin, jω, vIn, branch, choice⟩ := read p data x pd px
    have xX := baseFn.output_mem_of_pairMember (oldValues x p ((layout.inverse p x).mp px))
    rcases choice with ⟨_, hit, least⟩ | ⟨noReal, eq⟩
    · exact ⟨j, v, origin, jω, vIn, Or.inl ⟨(hitEquiv jω vIn x xX).mp hit, fun ⟨z, hz, before, witness⟩ =>
        least ⟨z, hz, before, (hitEquiv jω vIn z hz).mpr witness⟩⟩⟩
    · exact ⟨j, v, origin, jω, vIn, Or.inr ⟨fun ⟨z, hz, witness⟩ =>
        noReal (branch.mpr ⟨z, hz, (hitEquiv jω vIn z hz).mpr witness⟩), eq⟩⟩)
  have appsBelow : M.MemberSubset applications width :=
    fun p hp => layout.slotsBelow p ((layout.applications p).mp hp).1
  obtain_dep ⟨old, oldFn, tail, truth, readOld⟩ :=
    js_gap_reflect_original_shared_colour_l V hω model table.skolem subN closed space fE baseTail tailOld
      bω layout.widthMem appsBelow recordsFn raw joined body fBody fColour
  exact ⟨originals, real, old, originalsFn, colour, oldFn, tail, truth, readOld⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

