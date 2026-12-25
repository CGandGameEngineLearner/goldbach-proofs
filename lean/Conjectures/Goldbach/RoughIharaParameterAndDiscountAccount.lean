import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.RoughIharaParameterAndDiscountAccount : (by
  classical
  exact
    (∀ q h : ℝ, 1 < q → 0 < h → h < 1 / Real.sqrt q →
      let z : ℝ := h⁻¹ + q * h
      let α : ℝ := 1 - q * h ^ 2
      let m : ℝ := h / (1 - h ^ 2)
      (0 < α ∧ α < 1) ∧ 0 < m ∧
      z - 2 * Real.sqrt q = (1 - Real.sqrt q * h) ^ 2 / h ∧ 2 * Real.sqrt q < z) ∧
    (∀ (k n : ℕ) (a D D1 Z : Fin k → ℝ) (Z1 : Fin n → Fin k → ℝ) (p : Fin n → ℝ),
      1 ≤ n → (∀ i : Fin k, 0 ≤ a i ∧ 0 < D i ∧ 0 < D1 i) →
      (∀ ω : Fin n, 0 ≤ p ω) → (∑ ω : Fin n, p ω) = 1 →
      (∀ i : Fin k, D1 i * (∑ ω : Fin n, p ω * Z1 ω i) ≤ D i * Z i) →
      ∃ ω : Fin n, (∑ i : Fin k, a i * D1 i * Z1 ω i) ≤ ∑ i : Fin k, a i * D i * Z i) ∧
    (∀ (T : ℕ) (c : Fin T → ℝ), (∀ t : Fin T, 0 ≤ c t) →
      (∏ t : Fin T, (1 + c t)) ≤ Real.exp (∑ t : Fin T, c t)) ∧
    (∀ (p : ℕ), 2 ≤ p → Even p →
      (∀ x u : ℝ, 0 ≤ x → |u| ≤ 1 →
        (max (0 : ℝ) (x + u)) ^ p ≤
          x ^ p + (p : ℝ) * x ^ (p - 1) * u + (2 : ℝ) ^ p * (x ^ (p - 2) + 1) * u ^ 2) ∧
      (∀ (n : ℕ) (prob u : Fin n → ℝ) (x b μ ν : ℝ),
        0 ≤ x → 0 < b → 0 ≤ μ → 0 ≤ ν →
        (∀ ω : Fin n, 0 ≤ prob ω) → (∑ ω : Fin n, prob ω) = 1 →
        (∀ ω : Fin n, |u ω| ≤ 1) →
        (∑ ω : Fin n, prob ω * u ω) ≤ μ / b →
        (∑ ω : Fin n, prob ω * (u ω) ^ 2) ≤ ν / b ^ 2 →
        1 + (∑ ω : Fin n, prob ω * (max (0 : ℝ) (x + u ω)) ^ p) ≤
          (1 + (2 : ℝ) ^ (p + 1) * (μ / b + ν / b ^ 2)) * (1 + x ^ p)))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q h hq hh hhq
    dsimp only
    have hs : 1 < Real.sqrt q := by simpa using Real.sqrt_lt_sqrt zero_le_one hq
    have hq0 : 0 < q := by linarith
    have hs0 : 0 < Real.sqrt q := by linarith
    have hh' := (lt_div_iff₀ hs0).mp hhq
    have hh1 : h < 1 := by nlinarith
    have hs2 := Real.sq_sqrt hq0.le
    have ha : 0 < 1 - q * h ^ 2 := by
      rw [← hs2, ← mul_pow]
      nlinarith [mul_pos hs0 hh]
    have hz : h⁻¹ + q * h - 2 * Real.sqrt q = (1 - Real.sqrt q * h) ^ 2 / h := by
      field_simp
      nlinarith [congrArg (fun y : ℝ => y * h ^ 2) hs2]
    refine ⟨⟨ha, sub_lt_self _ (by positivity)⟩, div_pos hh (by nlinarith), hz, ?_⟩
    apply sub_pos.mp
    rw [hz]
    exact div_pos (pow_pos (by linarith) _) hh
  · intro k n a D D1 Z Z1 p _ ha hp hsum hZ
    let f := fun ω => ∑ i : Fin k, a i * D1 i * Z1 ω i
    let B := ∑ i : Fin k, a i * D i * Z i
    have hu : (∑ ω, p ω * f ω) ≤ B := by
      unfold f B
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      have hi := mul_le_mul_of_nonneg_left (hZ i) (ha i).1
      simp only [Finset.mul_sum] at hi
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hi
    change ∃ ω, f ω ≤ B
    by_contra! hg
    obtain ⟨j, hj, hjp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have hlt : (∑ ω, p ω * B) < ∑ ω, p ω * f ω :=
      Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hg ω).le (hp ω))
        ⟨j, hj, mul_lt_mul_of_pos_left (hg j) (lt_of_le_of_ne (hp j) (Ne.symm hjp))⟩
    rw [← Finset.sum_mul, hsum, one_mul] at hlt
    exact (not_lt_of_ge hu) hlt
  · intro T c hc
    exact Real.prod_one_add_le_exp_sum Finset.univ hc
  · intro p hp hev
    have xp {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hmn : m ≤ n) : x ^ m ≤ x ^ n + 1 := by
      rcases le_total x 1 with h | h
      · exact (pow_le_one₀ hx h).trans (le_add_of_nonneg_left (by positivity))
      · exact (pow_le_pow_right₀ h hmn).trans (le_add_of_nonneg_right zero_le_one)
    have splitSum (f : ℕ → ℝ) : (∑ i ∈ Finset.range (p + 1), f i) =
        (∑ i ∈ Finset.range (p - 1), f (i + 2)) + f 1 + f 0 := by
      rw [show p + 1 = (p - 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    have hc : (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ)) = (2 : ℝ) ^ p := by
      exact_mod_cast Nat.sum_range_choose p
    rw [splitSum] at hc
    have hc' : (∑ i ∈ Finset.range (p - 1), (p.choose (i + 2) : ℝ)) ≤ (2 : ℝ) ^ p := by
      rw [← hc]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have point (x u : ℝ) (hx : 0 ≤ x) (hu : |u| ≤ 1) :
        (max (0 : ℝ) (x + u)) ^ p ≤
          x ^ p + (p : ℝ) * x ^ (p - 1) * u + (2 : ℝ) ^ p * (x ^ (p - 2) + 1) * u ^ 2 := by
      have hm : (max (0 : ℝ) (x + u)) ^ p ≤ (u + x) ^ p := by
        rw [add_comm u x]
        rcases le_total 0 (x + u) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, zero_pow (by omega : p ≠ 0)]
          exact hev.pow_nonneg _
      apply hm.trans
      rw [add_pow, splitSum]
      have htail : (∑ i ∈ Finset.range (p - 1),
          u ^ (i + 2) * x ^ (p - (i + 2)) * (p.choose (i + 2) : ℝ)) ≤
          (2 : ℝ) ^ p * (x ^ (p - 2) + 1) * u ^ 2 := by
        apply le_trans _ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ x ^ (p - 2) + 1)) (sq_nonneg u))
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        have hi : u ^ (i + 2) ≤ u ^ 2 := by
          rw [pow_add]
          exact mul_le_of_le_one_left (sq_nonneg u) ((le_abs_self _).trans
            (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu))
        calc
          _ ≤ u ^ 2 * (x ^ (p - 2) + 1) * (p.choose (i + 2) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hi (xp hx (by omega))
              (by positivity) (sq_nonneg u)) (by positivity)
          _ = _ := by ring
      simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, pow_one, pow_zero,
        Nat.sub_zero, mul_one, one_mul]
      linarith
    refine ⟨point, ?_⟩
    intro n prob u x b μ ν hx hb hμ hν hprob hsum hu hmean hvar
    let A := (p : ℝ) * x ^ (p - 1)
    let B := (2 : ℝ) ^ p * (x ^ (p - 2) + 1)
    let K := (2 : ℝ) ^ (p + 1) * (1 + x ^ p)
    have hA : A ≤ K := by
      have hP : (p : ℝ) ≤ (2 : ℝ) ^ (p+1) := by
        exact_mod_cast (show p ≤ 2 ^ (p+1) by have : p+1 < 2 ^ (p+1) := Nat.lt_two_pow_self; omega)
      apply mul_le_mul hP _ (by positivity) (by positivity)
      rw [add_comm]; exact xp hx (by omega)
    have hB : B ≤ K := by
      unfold B K
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left (xp hx (show p-2 ≤ p by omega))
        (by positivity : (0:ℝ) ≤ 2 ^ p), show (0:ℝ) ≤ 2 ^ p * x ^ p by positivity]
    have hE : (∑ ω, prob ω * (max (0 : ℝ) (x + u ω)) ^ p) ≤
        x ^ p + A * (∑ ω, prob ω * u ω) + B * (∑ ω, prob ω * u ω ^ 2) := by
      calc
        _ ≤ ∑ ω, prob ω * (x ^ p + A * u ω + B * u ω ^ 2) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (point x _ hx (hu ω)) (hprob ω)
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
            Finset.mul_sum, mul_left_comm A, mul_left_comm B]
    have h₁ := (mul_le_mul_of_nonneg_left hmean (show 0 ≤ A by unfold A; positivity)).trans
      (mul_le_mul_of_nonneg_right hA (by positivity))
    have h₂ := (mul_le_mul_of_nonneg_left hvar (show 0 ≤ B by unfold B; positivity)).trans
      (mul_le_mul_of_nonneg_right hB (by positivity))
    apply le_trans (add_le_add (le_refl (1 : ℝ)) (hE.trans (add_le_add (add_le_add (le_refl _) h₁) h₂)))
    unfold K
    exact le_of_eq (by ring)
