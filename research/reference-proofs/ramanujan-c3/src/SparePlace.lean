import FiberDensity
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E]

theorem place_above (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (v : Ramanujan.Place F) :
    ∃ w : Ramanujan.Place E, w.val.comap (algebraMap F E) = v.val := by
  let := v.property
  by_contra! h
  apply properDVR v.val
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := Algebra.trace_surjective F E x
  exact fiber_integral v y fun w e => (h w e).elim

include k in
theorem spare_place (hb : PlaceRestriction below) (v : Ramanujan.Place F) :
    ∃ w, below w ≠ v := by
  let := v.property
  obtain ⟨w,hw⟩ := place_above E v
  obtain ⟨b,hb',hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field v.val)
  have hlt := (v.val.valuation_lt_one_iff b).mp hb'
  by_contra! h
  let x := algebraMap F E b.val
  have hi (u : Ramanujan.Place E) : x ∈ u.val := by
    have e := (hb u).trans (congrArg Subtype.val (h u))
    exact ValuationSubring.mem_comap.mp (e.symm ▸ b.property)
  have hn : x ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr (fun e => hb0 (Subtype.ext e))
  apply hn
  apply diagonalSmall w k
  refine ⟨fun u => (embed_integral u x).mpr (hi u),?_⟩
  change Valued.v.restrict (embedLocal w x) < 1
  rw [Valuation.restrict_lt_one_iff,localValue]
  apply lt_of_le_of_ne ((w.val.valuation_le_one_iff _).mpr (hi w))
  intro e
  have hmem : b.val⁻¹ ∈ v.val := by
    apply (show w.val.comap (algebraMap F E) ≤ v.val from hw.le)
    rw [ValuationSubring.mem_comap,map_inv₀,← w.val.valuation_le_one_iff]
    change w.val.valuation x⁻¹ ≤ 1
    rw [map_inv₀,e,inv_one]
  have le := (v.val.valuation_le_one_iff _).mpr hmem
  rw [map_inv₀,inv_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm
    (v.val.valuation.ne_zero_iff.mpr (fun e => hb0 (Subtype.ext e)))))] at le
  exact hlt.not_ge le
