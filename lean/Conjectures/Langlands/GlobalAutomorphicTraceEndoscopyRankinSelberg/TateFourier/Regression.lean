
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Normalized
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.LaurentThree


/-! Exact regressions on Laurent series, with Haar measure and residue character instantiated. -/

noncomputable section
namespace LFInfra.TateFourier.Regression

open scoped Laurent

local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩


/-- Two disjoint cosets at different levels with different coefficients. -/
def packet (p : ℕ) [Fact p.Prime] : LaurentSeries (ZMod p) → ℂ :=
  (Laurent.datum p).basic 1 1 - (2 : ℂ) • (Laurent.datum p).basic 0 2

theorem packet_test (p : ℕ) [Fact p.Prime] : Test (packet p) :=
  ((Laurent.datum p).basic_test 1 1).sub (((Laurent.datum p).basic_test 0 2).smul _)

theorem packet_nonzero (p : ℕ) [Fact p.Prime] : packet p 1 = 1 := by
  let D := Laurent.datum p
  have h : (1 : LaurentSeries (ZMod p)) ∉ D.B 2 :=
    fun he => D.one_unit.2 (D.mono (by decide : (0:ℤ)+1 ≤ 2) he)
  change D.basic 1 1 1 - 2 * D.basic 0 2 1 = 1
  simp [D.basic_apply,h]

theorem binary (x : LaurentSeries (ZMod 2)) :
    (Laurent.datum 2).FT ((Laurent.datum 2).FT (packet 2)) x = packet 2 (-x) :=
  (Laurent.datum 2).inversion (packet_test 2) x

theorem ternary (x : LaurentSeries (ZMod 3)) :
    (Laurent.datum 3).FT ((Laurent.datum 3).FT (packet 3)) x = packet 3 (-x) :=
  (Laurent.datum 3).inversion (packet_test 3) x

theorem quinary (x : LaurentSeries (ZMod 5)) :
    (Laurent.datum 5).FT ((Laurent.datum 5).FT (packet 5)) x = packet 5 (-x) :=
  (Laurent.datum 5).inversion (packet_test 5) x

open LaurentThree

theorem reflection (u : ℂ) (hu : u ≠ 0) (h : 1 - u ≠ 0)
    (h' : 1 - (3 : ℂ)⁻¹ * u⁻¹ ≠ 0) :
    (1 - u) / (1 - (3 : ℂ)⁻¹ * u⁻¹) * ((1 - (3 : ℂ)⁻¹ * u⁻¹) / (1 - u)) = 1 := by
  have hq : fieldData.Q = 3 := by norm_num [Datum.Q, fieldData, Laurent.datum]
  have hs : fieldData.starParam u = (3 : ℂ)⁻¹ * u⁻¹ := by rw [Datum.starParam,hq]
  let ω : K →*₀ ℂ := extend (1 : Kˣ →* ℂˣ)
  have he : ω fieldData.p = 1 := by
    exact (extend_apply (1 : Kˣ →* ℂˣ) (Units.mk0 _ fieldData.hp)).trans rfl
  have ht := fieldData.gamma_reflection ω hu (by rwa [he,one_mul])
    (by rwa [Datum.dual_apply,he,inv_one,one_mul,hs])
  rw [Datum.gamma₀, Datum.gamma₀, fieldData.star_star hu] at ht
  simp only [Datum.dual_apply, he, inv_one, one_mul, hs] at ht
  exact ht

theorem quadratic_dual : Datum.dual χ = χ := by
  ext x
  exact chi_inv x

theorem quadratic_epsilon (u : ℂ) : fieldData.epsilon χ R 1 u = g * u := by
  rw [Datum.epsilon, gauss_eq, chi_uniformizer, one_mul, zpow_one]

/-- This identity is on the full local field, for every test function. -/
theorem quadratic_FE {f : K → ℂ} (hf : Test f) {u : ℂ} (hu : u ≠ 0) :
    fieldData.zeta χ (fieldData.FT f) ((3 : ℂ)⁻¹ * u⁻¹) =
      (ζ - ζ⁻¹) * u * fieldData.zeta χ f u := by
  have ht := fieldData.ramified_FE primitive residues hf hu
  have hq : fieldData.Q = 3 := by norm_num [Datum.Q, fieldData, Laurent.datum]
  rw [quadratic_dual, quadratic_epsilon, Datum.starParam, hq] at ht
  exact ht

theorem quadratic_newvector (u : ℂ) :
    fieldData.zeta χ (fieldData.basic 1 1) u = 1/2 := by
  rw [fieldData.zeta_newvector_card primitive residues]
  norm_num [R, one_ne_minus]

theorem quadratic_transform {u : ℂ} (hu : u ≠ 0) :
    fieldData.zeta χ (fieldData.FT (fieldData.basic 1 1)) ((3 : ℂ)⁻¹ * u⁻¹) =
      (ζ - ζ⁻¹) * u / 2 := by
  rw [quadratic_FE (fieldData.basic_test 1 1) hu, quadratic_newvector]
  ring

theorem quadratic_square (u : ℂ) : fieldData.epsilon χ R 1 u ^ 2 = -3 * u ^ 2 := by
  rw [quadratic_epsilon, mul_pow, g_sq]

end LFInfra.TateFourier.Regression
