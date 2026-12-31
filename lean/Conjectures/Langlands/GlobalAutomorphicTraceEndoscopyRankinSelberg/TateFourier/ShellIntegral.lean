
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.LocalFourier
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Smooth
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.TateZeta


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

namespace Datum
variable (D : Datum F) {f g : F → ℂ}

/-- The inverse quasicharacter, still extended by zero. -/
def dual (χ : F →*₀ ℂ) : F →*₀ ℂ where
  toFun x := (χ x)⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by intros; simp [mul_comm]

omit [TopologicalSpace F] [MeasurableSpace F] in
theorem dual_apply (χ : F →*₀ ℂ) (x : F) : dual χ x = (χ x)⁻¹ := rfl

omit [TopologicalSpace F] [MeasurableSpace F] in
theorem dual_dual (χ : F →*₀ ℂ) : dual (dual χ) = χ := by
  ext x
  simp [dual_apply]

variable {χ : F →*₀ ℂ} {c : ℤ}

theorem dual_unram (h : Unramified D χ) : Unramified D (dual χ) :=
  fun x hx => by simp [dual_apply, h x hx]

theorem dual_primitive (h : Primitive D.B D.U χ c) : Primitive D.B D.U (dual χ) c := by
  obtain ⟨w,hw,hb,hne⟩ := h.witness
  exact ⟨h.pos, fun x hx y hy he => congrArg Inv.inv (h.congr x hx y hy he),
    w, hw, hb, by simpa [dual_apply] using hne⟩

def mass : ℂ := 1 - D.Q⁻¹

theorem mass_ne : D.mass ≠ 0 := sub_ne_zero.mpr (by simpa using D.Q_one)

/-- Unit character projected to a shell. -/
def wave (χ : F →*₀ ℂ) (k : ℤ) : F → ℂ :=
  (D.shell k).indicator (fun x => χ (D.p ^ (-k) * x))

theorem wave_at (χ : F →*₀ ℂ) {k : ℤ} {x : F} (hx : x ∈ D.shell k) :
    D.wave χ k x = χ (D.p ^ (-k) * x) := indicator_of_mem hx _

theorem wave_off (χ : F →*₀ ℂ) {k : ℤ} {x : F} (hx : x ∉ D.shell k) :
    D.wave χ k x = 0 := indicator_of_notMem hx _

/-- Multiplicative integration on the kth shell, using
`dˣx = q^k dx / (1 - q⁻¹)` there. -/
def mulIntegral (f : F → ℂ) (k : ℤ) : ℂ :=
  D.Q ^ k / D.mass * ∫ x in D.shell k, f x ∂D.μ

def pair (f g : F → ℂ) : ℂ := ∫ x, f x * g x ∂D.μ

def coeff (χ : F →*₀ ℂ) (f : F → ℂ) (k : ℤ) : ℂ :=
  D.Q ^ k / D.mass * D.pair f (D.wave χ k)

/-- Rational continuation. The series itself is recovered by `zeta_hasSum`. -/
def zeta (χ : F →*₀ ℂ) (f : F → ℂ) (u : ℂ) : ℂ :=
  Series.Z (D.coeff χ f) (χ D.p * u)

theorem coeff_congr (χ : F →*₀ ℂ) {k : ℤ} (h : ∀ x ∈ D.shell k, f x = g x) :
    D.coeff χ f k = D.coeff χ g k := by
  unfold coeff pair
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D.shell k
  · rw [h x hx]
  · rw [D.wave_off _ hx, mul_zero, mul_zero]

theorem coeff_tail (χ : F →*₀ ℂ) (hf : Test f) (v : ℂ)
    (h : ∀ k, D.coeff χ (fun _ => 1) k = v) :
    Series.Tail (D.coeff χ f) (f 0 * v) := by
  obtain ⟨L,hL⟩ := D.bounded hf
  obtain ⟨U,hU⟩ := D.basis ((hf.1.isOpen_fiber (f 0)).mem_nhds (show f 0 = f 0 from rfl))
  constructor
  · refine ⟨L, fun k hk => ?_⟩
    rw [D.coeff_congr χ (g := fun _ => 0) (fun x hx => hL x fun he =>
      hx.2 (D.mono (show k+1 ≤ L by omega) he))]
    simp [coeff, pair]
  · refine ⟨U, fun k hk => ?_⟩
    rw [D.coeff_congr χ (g := fun _ => f 0) (fun _ hx => hU (D.mono hk hx.1)), ← h k]
    simp only [coeff, pair, one_mul, integral_const_mul]
    ring

theorem pair_smul (a : ℂ) : D.pair f (a • g) = a * D.pair f g := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]

variable [BorelSpace F]

theorem shell_term (χ : F →*₀ ℂ) (f : F → ℂ) (k : ℤ) (u : ℂ) :
    u ^ k * D.mulIntegral (fun x => f x * χ x) k =
      (χ D.p * u) ^ k * D.coeff χ f k := by
  have hs : MeasurableSet (D.shell k) :=
    (D.opened k).measurableSet.diff (D.opened _).measurableSet
  have he : D.pair f (D.wave χ k) =
      χ D.p ^ (-k) * ∫ x in D.shell k, f x * χ x ∂D.μ := by
    rw [pair, ← integral_indicator hs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D.shell k
    · rw [D.wave_at _ hx, indicator_of_mem hx, map_mul, map_zpow₀, mul_left_comm]
    · rw [D.wave_off _ hx, indicator_of_notMem hx, mul_zero, mul_zero]
  rw [coeff, mulIntegral, he, mul_zpow, zpow_neg]
  have hn := zpow_ne_zero k ((map_ne_zero χ).mpr D.hp)
  field_simp

theorem zeta_hasSum {v u : ℂ} (ha : Series.Tail (D.coeff χ f) v)
    (h : ‖χ D.p * u‖ < 1) :
    HasSum (fun k : ℤ => u ^ k * D.mulIntegral (fun x => f x * χ x) k)
      (D.zeta χ f u) := by
  simp_rw [D.shell_term]
  exact ha.hasSum_disk h

theorem zeta_finite (ha : Series.Tail (D.coeff χ f) 0) (u : ℂ) :
    HasSum (fun k : ℤ => u ^ k * D.mulIntegral (fun x => f x * χ x) k)
      (D.zeta χ f u) := by
  simp_rw [D.shell_term]
  exact Series.hasSum_finite ha _

variable [IsTopologicalRing F]

omit [IsTopologicalRing F] in
theorem pair_sub (hf : Test f) {h : F → ℂ} (hg : Test g) (hh : Test h) :
    D.pair f (g - h) = D.pair f g - D.pair f h := by
  let := D.haar
  simp only [pair, Pi.sub_apply, mul_sub]
  exact integral_sub (hf.mul hg.1).integrable (hf.mul hh.1).integrable

theorem pair_FT (hf : Test f) (hg : Test g) :
    D.pair (D.FT f) g = D.pair f (D.FT g) := by
  let := D.secondCountable
  exact (D.parseval hf hg).symm

end Datum

end LFInfra.TateFourier
