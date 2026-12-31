import Mathlib

namespace V1Assembly.TraceRoute
open MeasureTheory MeasureTheory.Measure Topology

variable {N : Type} [Group N]

theorem torsionRight [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (tor : ∀ x : N, IsOfFinOrder x) (μ : Measure N) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  constructor
  intro x
  obtain ⟨n, hn, hx⟩ := (tor x).exists_pow_eq_one
  have one : modularCharacterFun x = 1 := by
    apply (pow_eq_one_iff_of_nonneg (modularCharacterFun_pos x).le hn.ne').mp
    change modularCharacter x ^ n = 1
    rw [← map_pow, hx, map_one]
  rw [modularCharacterFun_eq_haarScalarFactor μ] at one
  rw [isMulLeftInvariant_eq_smul (map (· * x) μ) μ, one, one_smul]

theorem torsionDegree {n : ℕ} (tor : ∀ x : N, IsOfFinOrder x)
    (h : N →* Multiplicative (Fin n → ℤ)) (x : N) : h x = 1 := by
  obtain ⟨m, hm, hx⟩ := (tor x).exists_pow_eq_one
  exact IsOfFinOrder.eq_one' (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, hm, by rw [← map_pow, hx, map_one]⟩)

#print axioms torsionRight
#print axioms torsionDegree
end V1Assembly.TraceRoute
