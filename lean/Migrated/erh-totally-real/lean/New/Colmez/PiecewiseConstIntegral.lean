import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

/-!
# The integral of a function that is constant on the pieces of a countable partition

`hasSum_integral_of_const_on_partition`: let `s n` (`n : ℕ`) be pairwise disjoint measurable sets
of finite measure covering the space, `f = a n` on `s n`, and `∑ ‖a n‖ · μ(s n) < ∞`.  Then `f` is
integrable and `∫ f = ∑ a n · μ(s n)`.

Used for radial functions on a non-archimedean local field (the shells `|b| = q^k`): the local
intertwining integral of Yuan–Zhang §7.1 (YZZ Proposition 6.1).
-/

noncomputable section

namespace ERH.Colmez

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem hasSum_integral_of_const_on_partition (s : ℕ → Set X) (hm : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (Function.onFun Disjoint s)) (hU : ⋃ n, s n = univ)
    (hfin : ∀ n, μ (s n) ≠ ⊤) (f : X → ℂ) (a : ℕ → ℂ) (hf : ∀ n, ∀ x ∈ s n, f x = a n)
    (hsum : Summable fun n ↦ ‖a n‖ * μ.real (s n)) :
    Integrable f μ ∧ HasSum (fun n ↦ a n * (μ.real (s n) : ℂ)) (∫ x, f x ∂μ) := by
  have hi : ∀ n, IntegrableOn f (s n) μ := fun n ↦
    (integrableOn_const (C := a n) (hfin n)).congr_fun (fun x hx ↦ (hf n x hx).symm) (hm n)
  have hnorm : ∀ n, ∫ x in s n, ‖f x‖ ∂μ = ‖a n‖ * μ.real (s n) := fun n ↦ by
    rw [setIntegral_congr_fun (hm n) (g := fun _ ↦ ‖a n‖) fun x hx ↦ by
      change ‖f x‖ = ‖a n‖
      rw [hf n x hx], setIntegral_const, smul_eq_mul, mul_comm]
  have hint : IntegrableOn f (⋃ n, s n) μ :=
    integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [hnorm] using hsum)
  have hval : ∀ n, ∫ x in s n, f x ∂μ = a n * (μ.real (s n) : ℂ) := fun n ↦ by
    rw [setIntegral_congr_fun (hm n) (g := fun _ ↦ a n) fun x hx ↦ hf n x hx, setIntegral_const,
      Complex.real_smul, mul_comm]
  have h := hasSum_integral_iUnion hm hd hint
  rw [hU, setIntegral_univ] at h
  rw [hU, integrableOn_univ] at hint
  exact ⟨hint, by simpa only [hval] using h⟩

/-- The same with a bounded factor: if `f = a n * g` on `s n` with `‖g‖ ≤ 1`, then `f` is
integrable and `∫ f = ∑ a n · ∫_{s n} g`. -/
theorem hasSum_integral_of_mul_on_partition (s : ℕ → Set X) (hm : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (Function.onFun Disjoint s)) (hU : ⋃ n, s n = univ)
    (hfin : ∀ n, μ (s n) ≠ ⊤) (f g : X → ℂ) (a : ℕ → ℂ) (hg : AEStronglyMeasurable g μ)
    (hgb : ∀ x, ‖g x‖ ≤ 1) (hf : ∀ n, ∀ x ∈ s n, f x = a n * g x)
    (hsum : Summable fun n ↦ ‖a n‖ * μ.real (s n)) :
    Integrable f μ ∧ HasSum (fun n ↦ a n * ∫ x in s n, g x ∂μ) (∫ x, f x ∂μ) := by
  have hgi : ∀ n, IntegrableOn g (s n) μ := fun n ↦
    Measure.integrableOn_of_bounded (hfin n) hg (M := 1) (ae_of_all _ hgb)
  have hi : ∀ n, IntegrableOn f (s n) μ := fun n ↦ by
    have h1 : IntegrableOn (fun x ↦ a n * g x) (s n) μ := (hgi n).const_mul (a n)
    exact h1.congr_fun (fun x hx ↦ (hf n x hx).symm) (hm n)
  have hnorm_le : ∀ n, ∫ x in s n, ‖f x‖ ∂μ ≤ ‖a n‖ * μ.real (s n) := fun n ↦ by
    calc ∫ x in s n, ‖f x‖ ∂μ ≤ ∫ _x in s n, ‖a n‖ ∂μ :=
          setIntegral_mono_on (hi n).norm (integrableOn_const (hfin n)) (hm n) fun x hx ↦ by
            rw [hf n x hx, norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (hgb x)
      _ = ‖a n‖ * μ.real (s n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hsum' : Summable fun n ↦ ∫ x in s n, ‖f x‖ ∂μ :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _) hnorm_le hsum
  have hint : IntegrableOn f (⋃ n, s n) μ := integrableOn_iUnion_of_summable_integral_norm hi hsum'
  have hval : ∀ n, ∫ x in s n, f x ∂μ = a n * ∫ x in s n, g x ∂μ := fun n ↦ by
    rw [setIntegral_congr_fun (hm n) (g := fun x ↦ a n * g x) fun x hx ↦ hf n x hx,
      integral_const_mul]
  have h := hasSum_integral_iUnion hm hd hint
  rw [hU, setIntegral_univ] at h
  rw [hU, integrableOn_univ] at hint
  exact ⟨hint, by simpa only [hval] using h⟩

end ERH.Colmez
