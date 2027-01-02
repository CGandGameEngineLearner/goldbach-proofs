import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Picard

namespace UR

open Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldIdeleDegree
open Liuxiv.FunctionFieldRiemannRochBounds Liuxiv.FunctionFieldLocalDegreeBound

set_option maxHeartbeats 400000 in
private theorem pole_raw {k F : Type} [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (v₀ : GlobalFunctionFieldPlace k F) (S : Finset (GlobalFunctionFieldPlace k F)) :
    ∃ s : Fˣ, (∀ v : GlobalFunctionFieldPlace k F, v ≠ v₀ → (s : F) ∈ v.valSubring) ∧
      ∀ v ∈ S, v ≠ v₀ → (↑(s⁻¹) : F) ∉ v.valSubring := by
  classical
  obtain ⟨g,hg⟩ := ICCDL.riemann_ineq h
  let E : GlobalFunctionFieldPlace k F →₀ ℤ := Finsupp.indicator S (fun _ _ => 1)
  let m := max (g + weighted E) 0
  let D := Finsupp.single v₀ m - E
  have hD : g ≤ weighted D := by
    have hd : (1 : ℤ) ≤ v₀.degree := by exact_mod_cast degree_pos v₀ h
    have hm := le_mul_of_one_le_left (show 0 ≤ m from le_max_right _ _) hd
    unfold D
    rw [map_sub, weighted_single]
    have : g + weighted E ≤ m := le_max_left _ _
    omega
  have hell : 0 < ell h D := by
    have hc := hg D
    unfold defect at hc
    omega
  have hne : ∃ y : F, y ≠ 0 ∧ y ∈ space h D := by
    by_contra! hall
    have hbot : space h D = ⊥ := eq_bot_iff.mpr fun y hy => by
      by_contra h0
      exact hall y h0 hy
    rw [ell,hbot,finrank_bot] at hell
    exact lt_irrefl 0 hell
  obtain ⟨y,hy0,hy⟩ := hne
  let u : Fˣ := Units.mk0 y hy0
  have hd (v : GlobalFunctionFieldPlace k F) (hv : v ≠ v₀) :
      E v ≤ divisor h (diagonalUnitsEmbedding h u) v := by
    have hh := (mem_space_unit h D u).mp hy v
    unfold D at hh
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hv] at hh
    omega
  refine ⟨u,?_,?_⟩
  · intro v hv
    have he : 0 ≤ E v := by
      simp only [E, Finsupp.indicator_apply]
      split <;> simp
    have hdi := he.trans (hd v hv)
    rw [divisor_apply, ordAt_nonneg_iff] at hdi
    exact (v.mem_localIntegers_iff u.val).mp hdi
  · intro v hv hne
    have he : 0 < E v := by simp [E, Finsupp.indicator_apply, hv]
    have hlt := he.trans_le (hd v hne)
    rw [divisor_apply, ordAt_pos_iff] at hlt
    change Valued.v (algebraMap F v.localField u.val) < 1 at hlt
    rw [v.valuation_algebraMap] at hlt
    exact (v.valSubring.mem_nonunits_iff_or.mp
      (v.valSubring.mem_nonunits_iff.mpr hlt)).resolve_left u.ne_zero

theorem pole {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v₀ : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (S : Finset {v : ValuationSubring F // IsDiscreteValuationRing v}) :
    ∃ s : Fˣ, (∀ v : {v : ValuationSubring F // IsDiscreteValuationRing v},
      v ≠ v₀ → (s : F) ∈ v.val) ∧ ∀ v ∈ S, v ≠ v₀ → (↑(s⁻¹) : F) ∉ v.val := by
  classical
  letI : Algebra (ZMod p) F := Algebra.compHom F (algebraMap (ZMod p) (RatFunc (ZMod p)))
  letI : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let k := ICCDL.constSubfield p F
  letI : Algebra (RatFunc k) F := (ICCDL.constRatFuncHom p F).toAlgebra
  have h : IsGlobalFunctionField k F := ICCDL.isGlobalFunctionField_constSubfield p F
  let e := ICCDL.placeEquiv h
  obtain ⟨x,hx,hs⟩ := pole_raw h (e v₀) (S.image e)
  exact ⟨x, fun v hv => hx (e v) (e.injective.ne hv),
    fun v hv hne => hs (e v) (Finset.mem_image_of_mem _ hv) (e.injective.ne hne)⟩

end UR
