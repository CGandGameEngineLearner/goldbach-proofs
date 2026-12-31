-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.GaloisMarks.Means

noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Filter Real Topology
open Integers (PrimePlace placesOver window primesIn)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {ε ε' a b P : ℝ} {Q Q' Q'' : L.Place → ℝ → Prop}

theorem withError_affine (h : WithError D p ε Q) (a b : ℝ) (pos : 0 ≤ a) (l : a * ε + b ≤ ε')
    (k : ∀ᵐ v ∂placesOver D p, ∀ η, Q v η → Q' v (a * η + b)) : WithError D p ε' Q' := by
  obtain ⟨η, i, m, e⟩ := h
  refine ⟨fun v => a * η v + b, (i.const_mul a).add (integrable_const b), ?_, by filter_upwards [e, k] with v e k using k _ e⟩
  grw [integral_add (i.const_mul a) (integrable_const b), integral_const_mul, m]; simpa

theorem withError_mono (h : WithError D p ε Q) (l : ε ≤ ε') (k : ∀ᵐ v ∂placesOver D p, ∀ η, Q v η → Q' v η) : WithError D p ε' Q' :=
  withError_affine h 1 0 zero_le_one (by simpa) (by simpa)

theorem withError_add (h : WithError D p a Q) (h' : WithError D p b Q') (l : a + b ≤ ε) (k : ∀ v x y, Q v x → Q' v y → Q'' v (x + y)) :
    WithError D p ε Q'' := by
  obtain ⟨η, i, m, e⟩ := h; obtain ⟨η', i', m', e'⟩ := h'
  exact ⟨fun v => η v + η' v, i.add i', by rw [integral_add i i']; linarith, by filter_upwards [e, e'] with v using k _ _ _⟩

theorem integral_window_le {f : PrimePlace L → ℝ} (i : Integrable f (window D 1 P)) (h : ∀ p ∈ primesIn 1 P, WithError D p ε fun v η => f (p, v) ≤ η) :
    ∫ ω, f ω ∂window D 1 P ≤ (window D 1 P).real univ * ε := by
  rw [Marks.window_eq_loads] at i ⊢
  rw [integral_loads (Marks.weights_nonneg _ _) Marks.support_weights.subset i, loads_real_univ (Marks.weights_nonneg _ _),
    Marks.degree_eq Marks.support_weights.subset, Finset.sum_mul]
  refine Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left ?_ (Marks.weights_nonneg ..)
  obtain ⟨η, j, l, e⟩ := h p m
  exact (integral_mono_ae (integrable_loads.1 i p (Marks.weights_of_mem m ▸ Integers.weight_pos p)) j e).trans l

variable (D) in
theorem eventually_window [PrimeWeights] : ∀ᶠ j in atTop, ∀ P, Far j P → (window D 1 P).real univ ∈ Icc 2⁻¹ 2 := by
  simpa only [Marks.window_eq_loads, loads_real_univ (Marks.weights_nonneg _ _), Marks.degree_weights] using
    ((PrimeWeights.tendsto_sum zero_le_one).eventually_mem (Icc_mem_nhds (a := 2⁻¹) (by norm_num) one_lt_two)).far

variable (D p) in
theorem ae_thick_pos : ∀ᵐ v ∂placesOver D p, ∀ h ξ, 0 < h → 0 < D.thick h ξ (p, v) :=
  (ae_ord_pos D p).mono fun _ o _ _ k => mul_pos (mul_pos (mul_pos k (Integers.log_prime_pos p)) (exp_pos _)) o

theorem sqrt_le_affine {x s : ℝ} (h : 0 ≤ x) (p : 0 < s) : √(4 * x) ≤ s⁻¹ * x + s := by
  obtain ⟨y, rfl⟩ : ∃ y, x = s * y := ⟨x / s, by field_simp⟩
  rw [sqrt_le_left (by positivity), inv_mul_cancel_left₀ p.ne']; nlinarith [sq_nonneg (y - s)]

theorem exists_tiny_sq {f : ℕ → ℝ} (h : Tiny f) : ∃ s, Tiny s ∧ ∀ᶠ j in atTop, 0 < s j ∧ f j ≤ s j ^ 2 :=
  exists_tiny (P := fun j s => f j ≤ s ^ 2) fun k => (h (k * 2)).mono fun _ l => by simpa [pow_mul] using le_of_abs_le l

end GaussianFoundations.Motives.Boxes
