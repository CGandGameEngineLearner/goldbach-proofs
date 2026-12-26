import Mathlib

theorem Conjectures.Goldbach.SurplusAffineTwist : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ N : ℕ, 2 ≤ N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let z : ℕ → ℂ := fun r => 1 - (h r:ℂ)/2 + Complex.I * (h r:ℂ)/2
    let G : ℕ → ℂ := fun n => (μ n : ℂ) * ∏ r ∈ A n, z r
    (∀ n : ℕ, ‖G n‖ ≤ 1) ∧ G 1 = 1 ∧ (∀ a b₀ : ℕ, a.Coprime b₀ → G (a*b₀) = G a * G b₀)) := by
  classical
  intro δ hδ _ N hN L c μ A h z G
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN₀ : (0 : ℝ) < N := by linarith
  have hL : 0 < L := Real.log_pos hN₁
  have hz : ∀ n r : ℕ, r ∈ A n → ‖z r‖ ≤ 1 := by
    intro n r hr
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have hr₀ : (0 : ℝ) < r := by exact_mod_cast hpr.pos
    have hlog := Real.log_le_log hr₀ (Finset.mem_filter.mp hr).2.2
    rw [Real.log_rpow hN₀] at hlog
    have hratio : Real.log (r : ℝ) / L ≤ 1/2 := by
      apply (div_le_iff₀ hL).mpr
      exact hlog.trans (mul_le_mul_of_nonneg_right
        (show c ≤ 1/2 by unfold c; linarith) hL.le)
    have hd : 0 < 1 - Real.log (r : ℝ) / L := by linarith
    have hpos : 0 ≤ h r := one_div_nonneg.mpr hd.le
    have hle : h r ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
    have heq : z r = ((1 - h r / 2 : ℝ) : ℂ) + Complex.I * ((h r / 2 : ℝ) : ℂ) := by
      dsimp [z]
      push_cast
      ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - h r / 2),
      abs_of_nonneg (by linarith : 0 ≤ h r / 2)]
    exact le_of_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hm : ‖(μ n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold μ
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    have hp : ‖∏ r ∈ A n, z r‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀
        (fun _ _ => norm_nonneg _) (hz n))
    rw [show G n = (μ n : ℂ) * ∏ r ∈ A n, z r from rfl, norm_mul]
    exact mul_le_one₀ hm (norm_nonneg _) hp
  · simp [G, μ, A]
  · intro a b hab
    have hu : A (a*b) = A a ∪ A b := by
      simp only [A, hab.primeFactors_mul, Finset.filter_union]
    have hd : Disjoint (A a) (A b) := hab.disjoint_primeFactors.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hm : μ (a*b) = μ a * μ b := by
      simp only [μ, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
        Int.cast_mul]
    simp only [G, hm, hu, Finset.prod_union hd, Complex.ofReal_mul]
    ring
