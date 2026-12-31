import Conjectures.TriangleLogSaving.Gr05.Defs
import Conjectures.TriangleLogSaving.Dc04.Fourier

-- Uses our verified DC04 Fourier phase identities.
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown
namespace AbelAux

private theorem full (d b : ℕ) (hd : 0 < d) (n : ℕ) :
    |(∑ z ∈ range n, (if z % d = b % d then (1:ℝ) else 0)) - (n:ℝ)/d| ≤ d := by
  have dp : (0:ℝ) < d := by positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < d
    · have e : (∑ z ∈ range n, (if z % d = b % d then (1:ℝ) else 0)) ≤ n :=
        (sum_le_sum (g:= fun _ => (1:ℝ)) fun _ _ => by split <;> simp).trans (by simp)
      have ep : 0 ≤ ∑ z ∈ range n, (if z % d = b % d then (1:ℝ) else 0) :=
        sum_nonneg fun _ _ => by split <;> simp
      have hnd : (n:ℝ) < d := by exact_mod_cast h
      have hdiv := div_le_self (Nat.cast_nonneg (α:=ℝ) n) (by exact_mod_cast hd : (1:ℝ) ≤ d)
      exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ (n:ℝ)/d by positivity]⟩
    have e : (∑ z ∈ range d, (if z % d = b % d then (1:ℝ) else 0)) = 1 := by
      rw [sum_eq_single_of_mem (b % d) (mem_range.mpr (Nat.mod_lt b hd))]
      · simp
      · intro i hi hne
        rw [Nat.mod_eq_of_lt (mem_range.mp hi), ite_eq_right hne]
    have eq : n = d+(n-d) := by omega
    conv_lhs =>
      rw [eq, sum_range_add, e]
    simp_rw [Nat.add_mod_left]
    rw [Nat.cast_add, add_div, div_self dp.ne', add_sub_add_left_eq_sub]
    exact ih (n-d) (by omega)

theorem discrepancy (d b l u : ℕ) (hd : 0 < d) (h : l ≤ u) :
    |(∑ _z ∈ (Ico l u).filter (fun z => z % d = b % d), (1:ℝ)) -
      ((u-l:ℕ):ℝ) * (1/(d:ℝ))| ≤ 2*d := by
  rw [sum_filter, sum_Ico_eq_sub _ h, Nat.cast_sub h, ← div_eq_mul_one_div, sub_div]
  obtain ⟨a,c⟩ := abs_le.mp (full d b hd u)
  obtain ⟨e,f⟩ := abs_le.mp (full d b hd l)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem jump (β : ℝ) (l i : ℕ) :
    ‖wave β (l + (i+1)) - wave β (l+i)‖ ≤ 8 * |β| := by
  rw [← add_assoc]
  change ‖DR.e (β * ↑(l+i+1)) - DR.e (β * ↑(l+i))‖ ≤ _
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, DR.e_add, ← mul_sub_one, norm_mul,
    DR.norm_e, one_mul]
  unfold DR.e
  rw [mul_comm _ Complex.I]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem partialBound (β : ℝ) (l u d b : ℕ) (w : ℕ → ℝ) (c A : ℝ)
    (hl : l ≤ u) (hp : 0 ≤ A)
    (hs : ∀ v : ℕ, l ≤ v → v ≤ u →
      |(∑ z ∈ (Ico l v).filter (fun z => z % d = b % d), w z) -
       ((v-l:ℕ):ℝ) * c| ≤ A) :
    ‖(∑ z ∈ (Ico l u).filter (fun z => z % d = b % d), (w z:ℂ) * wave β z) -
      (∑ z ∈ Ico l u, wave β z) * (c:ℂ)‖ ≤ A + (u:ℝ) * (8 * |β| * A) := by
  let F (z : ℕ) : ℂ := ((if z % d = b % d then w z else 0 : ℝ) - c : ℝ)
  let n := u-l
  have hh (m : ℕ) (hm : m ≤ n) : ‖∑ i ∈ range m, F (l+i)‖ ≤ A := by
    have h := hs (l+m) (by omega) (by unfold n at hm; omega)
    rw [sum_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
    simp only [F, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    exact h
  rw [sum_filter, sum_mul, ← sum_sub_distrib]
  have eq (i : ℕ) : (if i % d = b % d then (w i:ℂ)*wave β i else 0) - wave β i*c =
      wave β i • F i := by
    unfold F
    split <;> simp ; ring
  simp_rw [eq]
  rw [sum_Ico_eq_sum_range]
  change ‖∑ i ∈ range n, wave β (l+i) • F (l+i)‖ ≤ _
  rw [sum_range_by_parts (fun i => wave β (l+i)) (fun i => F (l+i))]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_smul, show ‖wave β (l+(n-1))‖ = 1 from DR.norm_e _, one_mul]
    exact hh n le_rfl
  · apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ range (n-1), 8 * |β| * A := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_smul]
        exact mul_le_mul (jump β l i) (hh (i+1) (by have := mem_range.mp hi; omega))
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n-1 ≤ u by unfold n; omega))
          (by positivity)

end AbelAux
end Crown
