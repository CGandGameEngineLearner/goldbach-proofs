import Mathlib
import Conjectures.Goldbach.UniformCentralEndpointBv

open Filter Finset

theorem Conjectures.Goldbach.MobiusCoeffSelectorBridge : (∀ (A : ℝ), 0 < A → ∀ (E : Finset ℕ),
    let selectedCoeff : Finset ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun E c k => if k.minFac ∈ E then c k else 0
    let bvPrimeWeight : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
    let bvAPMass : (ℕ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℝ :=
      fun w x y d a => ∑ k ∈ (Finset.Ioc x y).filter (fun k => k % d = a % d), w k
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ D P : ℕ,
      (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) → N.Coprime P →
      ∀ t : ℕ, N/3 ≤ t → t ≤ (2*N-1)/3 →
        |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ P),
          selectedCoeff E (fun d => (ArithmeticFunction.moebius d : ℝ)) d *
            (bvAPMass bvPrimeWeight (N/3) t d N -
              ((t : ℝ)-((N/3:ℕ):ℝ))/d.totient)| ≤
          C*(N:ℝ)/(Real.log N)^A) := by
  intro A hA E sel w mass
  obtain ⟨C,hc,h⟩ := Conjectures.Goldbach.UniformCentralEndpointBv.2 A hA
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with N hn
  intro D P hd hp t ht hu
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hn D P hd hp t ht hu))
  apply sum_le_sum
  intro d _
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  unfold sel
  split
  · change |(ArithmeticFunction.moebius d : ℝ)| ≤ 1
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · norm_num
