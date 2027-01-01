
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Ramified
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Unramified
import Mathlib.Analysis.Real.Sqrt


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

namespace Datum
variable (D : Datum F) {f g : F → ℂ}

variable {χ : F →*₀ ℂ} {c : ℤ} {R : Finset F} {u : ℂ}

/-- Dual parameter and unramified Euler factors. -/
def starParam (u : ℂ) : ℂ := D.Q⁻¹ * u⁻¹

def L (χ : F →*₀ ℂ) (u : ℂ) : ℂ :=
  if Unramified D χ then (1 - χ D.p * u)⁻¹ else 1

def gamma₀ (χ : F →*₀ ℂ) (u : ℂ) : ℂ :=
  (1 - χ D.p * u) / (1 - (χ D.p)⁻¹ * D.starParam u)

def rootNumber (χ : F →*₀ ℂ) (R : Finset F) (c : ℤ) : ℂ :=
  gauss R χ D.ψ (D.p ^ (-c)) / (Real.sqrt D.q : ℂ) ^ c

/-- With raw `u = q^(-s)`, the central coordinate is `√q * u`. -/
def epsilon (χ : F →*₀ ℂ) (R : Finset F) (c : ℤ) (u : ℂ) : ℂ :=
  gauss R χ D.ψ (D.p ^ (-c)) * (χ D.p * u) ^ c

theorem epsilon_centered (χ : F →*₀ ℂ) (R : Finset F) (c : ℤ) (u : ℂ) :
    D.epsilon χ R c u =
      D.rootNumber χ R c * ((Real.sqrt D.q : ℂ) * (χ D.p * u)) ^ c := by
  have hq : 0 < (D.q : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans D.hq)
  have hs : (Real.sqrt D.q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  rw [epsilon, rootNumber, mul_zpow (Real.sqrt D.q : ℂ), ← mul_assoc, div_mul_cancel₀ _ (zpow_ne_zero _ hs)]

theorem star_star (hu : u ≠ 0) : D.starParam (D.starParam u) = u := by
  have := D.Q_ne
  unfold starParam
  field_simp

theorem dual_coordinate (χ : F →*₀ ℂ) (u : ℂ) :
    dual χ D.p * D.starParam u = D.Q⁻¹ * (χ D.p * u)⁻¹ := by
  simp [dual_apply, starParam, mul_comm, mul_left_comm, mul_assoc]

theorem gamma_reflection (χ : F →*₀ ℂ) (hu : u ≠ 0)
    (h : 1 - χ D.p * u ≠ 0) (h' : 1 - dual χ D.p * D.starParam u ≠ 0) :
    D.gamma₀ χ u * D.gamma₀ (dual χ) (D.starParam u) = 1 := by
  rw [gamma₀, gamma₀, D.star_star hu, ← dual_apply, ← dual_apply (dual χ), dual_dual]
  exact div_mul_div_cancel₀ h' |>.trans (div_self h)

theorem L_ramified (hχ : Primitive D.B D.U χ c) (u : ℂ) : D.L χ u = 1 := by
  obtain ⟨w,hw,_,hne⟩ := hχ.witness
  exact ite_eq_right (fun h => hne (h w hw))

variable [T2Space F] [IsTopologicalRing F] [BorelSpace F]

theorem unramified_FE (hχ : Unramified D χ) (hf : Test f) (hu : u ≠ 0)
    (h : 1 - χ D.p * u ≠ 0) (h' : 1 - dual χ D.p * D.starParam u ≠ 0) :
    D.zeta (dual χ) (D.FT f) (D.starParam u) = D.gamma₀ χ u * D.zeta χ f u := by
  rw [D.dual_coordinate] at h'
  rw [zeta, D.dual_coordinate, gamma₀, ← dual_apply, D.dual_coordinate]
  exact Series.unramified (D.unram_tail hχ hf)
    (D.unram_tail (D.dual_unram hχ) (D.FT_test hf)) (D.unram_diff hχ hf) D.Q_ne
    (mul_ne_zero ((map_ne_zero χ).mpr D.hp) hu) h h'

theorem unramified_normalized (hχ : Unramified D χ) (hf : Test f) (hu : u ≠ 0)
    (h : 1 - χ D.p * u ≠ 0) (h' : 1 - dual χ D.p * D.starParam u ≠ 0) :
    D.zeta (dual χ) (D.FT f) (D.starParam u) / D.L (dual χ) (D.starParam u) =
      D.zeta χ f u / D.L χ u := by
  rw [D.unramified_FE hχ hf hu h h', L, ite_eq_left (D.dual_unram hχ), L,
    ite_eq_left hχ, gamma₀, ← dual_apply]
  field_simp

theorem ramified_FE (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    (hf : Test f) (hu : u ≠ 0) :
    D.zeta (dual χ) (D.FT f) (D.starParam u) =
      D.epsilon χ R c u * D.zeta χ f u := by
  rw [zeta, D.dual_coordinate]
  exact Series.ramified (D.ramified_tail hχ hr hf)
    (D.ramified_tail (D.dual_primitive hχ) hr (D.FT_test hf))
    (D.ramified_coeff hχ hr hf) D.Q_ne (mul_ne_zero ((map_ne_zero χ).mpr D.hp) hu)

theorem ramified_normalized (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    (hf : Test f) (hu : u ≠ 0) :
    D.zeta (dual χ) (D.FT f) (D.starParam u) / D.L (dual χ) (D.starParam u) =
      D.epsilon χ R c u * (D.zeta χ f u / D.L χ u) := by
  rw [D.L_ramified hχ, D.L_ramified (D.dual_primitive hχ), div_one, div_one]
  exact D.ramified_FE hχ hr hf hu

theorem zeta_newvector_FT (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    (hu : u ≠ 0) :
    D.zeta (dual χ) (D.FT (D.basic 1 c)) (D.starParam u) =
      gauss R χ D.ψ (D.p ^ (-c)) * (χ D.p * u) ^ c * (D.Q ^ (-c) / D.mass) := by
  rw [D.ramified_FE hχ hr (D.basic_test _ _) hu, D.zeta_newvector hχ]
  rfl

theorem ramified_polynomial (hχ : Primitive D.B D.U χ c) (hf : Test f) :
    ∃ d : ℕ, ∃ p : Polynomial ℂ, ∀ u : ℂ, u ≠ 0 → D.zeta χ f u = p.eval u / u ^ d := by
  obtain ⟨_,hr⟩ := exists_residues (B := D.B) (c := c) D.unit_compact (D.opened _)
  exact Series.ramified_polynomial (D.ramified_tail hχ hr hf) _

theorem smooth_tail [IsOpenUnits F] {ω : Fˣ →* ℂˣ} (hω : IsLocallyConstant ω) (hf : Test f) :
    ∃ v, Series.Tail (D.coeff (extend ω) f) v := by
  rcases classify D hω with hχ | ⟨c,hχ⟩
  · exact ⟨_, D.unram_tail hχ hf⟩
  · obtain ⟨_,hr⟩ := exists_residues (B := D.B) (c := c) D.unit_compact (D.opened _)
    exact ⟨_, D.ramified_tail hχ hr hf⟩

theorem smooth_hasSum [IsOpenUnits F] {ω : Fˣ →* ℂˣ} (hω : IsLocallyConstant ω) (hf : Test f)
    (h : ‖extend ω D.p * u‖ < 1) :
    HasSum (fun k : ℤ => u ^ k * D.mulIntegral (fun x => f x * extend ω x) k)
      (D.zeta (extend ω) f u) := by
  obtain ⟨_,ha⟩ := D.smooth_tail hω hf
  exact D.zeta_hasSum ha h

theorem meromorphic [IsOpenUnits F] {ω : Fˣ →* ℂˣ} (hω : IsLocallyConstant ω) (hf : Test f) :
    Meromorphic (D.zeta (extend ω) f) := by
  obtain ⟨_,ha⟩ := D.smooth_tail hω hf
  exact ha.meromorphic_mul _

theorem rational [IsOpenUnits F] {ω : Fˣ →* ℂˣ} (hω : IsLocallyConstant ω) (hf : Test f) :
    ∃ d : ℕ, ∃ p : Polynomial ℂ, ∀ u : ℂ, u ≠ 0 → 1 - extend ω D.p * u ≠ 0 →
      D.zeta (extend ω) f u = p.eval u / (u ^ d * (1 - extend ω D.p * u)) := by
  obtain ⟨_,ha⟩ := D.smooth_tail hω hf
  exact ha.polynomial_mul _

/-- Inversion on one shell certifies that the two finite Gauss sums are
nonzero and fixes their sign, with no choice of square root. -/
theorem gauss_product (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R) :
    gauss R χ D.ψ (D.p ^ (-c)) * gauss R (dual χ) D.ψ (D.p ^ (-c)) =
      D.Q ^ c * dual χ (-1) := by
  have h := D.inversion (D.wave_test (D.dual_primitive hχ) hr 0) 1
  have he := D.FT_wave (D.dual_primitive hχ) hr (-c)
  rw [dual_dual, show - -c-c = 0 by omega] at he
  have hm : (-1 : F) ∈ D.U := by
    change (-1 : F) ∈ D.B 0 ∧ (-1 : F) ∉ D.B (0+1)
    simpa only [AddSubgroup.neg_mem_iff] using
      (show (1 : F) ∈ D.B 0 ∧ (1 : F) ∉ D.B (0+1) from D.one_unit)
  rw [D.FT_wave hχ hr, neg_zero, zero_sub, D.FT_smul, he, Pi.smul_apply, Pi.smul_apply,
    D.wave_at _ D.one_unit, D.wave_at _ hm] at h
  simp only [neg_zero, zpow_zero, one_mul, map_one, smul_eq_mul, mul_one, zpow_neg D.Q] at h
  have := zpow_ne_zero c D.Q_ne
  field_simp at h
  exact h

end Datum

end LFInfra.TateFourier
