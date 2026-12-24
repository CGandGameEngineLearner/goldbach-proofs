import Mathlib

open NumberField Filter
namespace ClearByPowers
variable {K : Type} [Field K] [NumberField K]

lemma integral_iff (x : K) : IsIntegral ℤ x ↔ ∀ v : FinitePlace K, v x ≤ 1 := by
  constructor
  · intro hx v
    rw [← FinitePlace.norm_embedding_eq v]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x,hx⟩ : 𝓞 K)
  intro h
  have hint : x ∈ (algebraMap (𝓞 K) K).range := by
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    apply (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp
    have b := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at b
    exact_mod_cast b
  obtain ⟨a,rfl⟩ := hint
  exact a.2

/-- A fixed integral nonzero element clears exactly the finite-place
    denominators supported on its own divisor. -/
lemma clearing (b x : K) (hb : IsIntegral ℤ b) (ne : b ≠ 0) :
    (∃ n : ℕ, IsIntegral ℤ (b^n*x)) ↔ ∀ v : FinitePlace K, v b = 1 → v x ≤ 1 := by
  constructor
  · rintro ⟨n,h⟩ v e
    simpa [map_mul,map_pow,e] using (integral_iff _).mp h v
  intro h
  let S := Function.mulSupport fun v : FinitePlace K => v b
  have fin : S.Finite := FinitePlace.hasFiniteMulSupport ne
  have ev : ∀ᶠ n : ℕ in atTop, ∀ v ∈ S, v (b^n*x) ≤ 1 := by
    refine (eventually_all_finite fin).mpr ?_
    intro v hv
    have lt : v b < 1 := lt_of_le_of_ne ((integral_iff _).mp hb v) hv
    have p := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ v b from apply_nonneg _ _) lt).mul_const (v x)
    rw [zero_mul] at p
    filter_upwards [p.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [map_mul,map_pow]
    exact le_of_lt hn
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨n,(integral_iff _).mpr fun v => ?_⟩
  by_cases e : v b = 1
  · simpa [map_mul,map_pow,e] using h v e
  exact hn v e
end ClearByPowers

theorem Conjectures.CenterManuscripts.UnitPlaceCriterion : (by
  classical
  exact let W := fun {K : Type} [Field K] [NumberField K] (m : ℕ) (x : K) => x ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v (m : K) = 1 → v x = 1; ∀ (K : Type) [Field K] [NumberField K], ∀ m : ℕ, 0 < m → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x⁻¹); ∀ x : K, (U x ↔ W m x)) := by
  intro W K _ _ m hm U x
  have hb : IsIntegral ℤ (m:K) := isIntegral_natCast m
  have ne : (m:K) ≠ 0 := by exact_mod_cast hm.ne'
  have c := ClearByPowers.clearing (m:K) x hb ne
  have d := ClearByPowers.clearing (m:K) x⁻¹ hb ne
  constructor
  · rintro ⟨hx,h,g⟩
    refine ⟨hx,fun v e => le_antisymm (c.mp h v e) ?_⟩
    have inv := d.mp g v e
    rw [map_inv₀] at inv
    exact (inv_le_one₀ (FinitePlace.pos_iff.mpr hx)).mp inv
  rintro ⟨hx,h⟩
  exact ⟨hx,c.mpr fun v e => (h v e).le,d.mpr fun v e => by rw [map_inv₀,h v e,inv_one]⟩
