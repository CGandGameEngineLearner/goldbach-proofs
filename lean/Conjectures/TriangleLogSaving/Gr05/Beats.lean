import Conjectures.TriangleLogSaving.Gr05.Defs
import Conjectures.TriangleLogSaving.Dc04.Fourier

-- Uses our verified DC04 Fourier phase identities.
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem beatsAway (x : ℝ) :
    4 * |x - round x| ≤ ‖DR.e x - 1‖ := by
  let t := x - round x
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hp := Real.pi_pos
  have he : DR.e x = DR.e t := by
    have hr : DR.e (round x) = 1 := by
      unfold DR.e
      convert Complex.exp_int_mul_two_pi_mul_I (round x) using 2
      push_cast
      ring
    rw [← mul_one (DR.e t), ← hr, ← DR.e_add, show t + round x = x by unfold t; ring]
  rw [he, DR.e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * t / 2 = π * t by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := Real.mul_abs_le_abs_sin (x := π * t) (by
    rw [abs_mul, abs_of_pos hp]
    nlinarith)
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at h
  change 4 * |t| ≤ _
  linarith

private theorem beatsBound (d n : ℕ) (f : ℕ → ℂ) (w : ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hw : ∀ i, f (d+i) = w * f i) :
    ‖∑ i ∈ range n, f i‖ * ‖w - 1‖ ≤ 2*d := by
  have eq := sum_range_add f d n
  rw [Nat.add_comm d n, sum_range_add f n d] at eq
  simp_rw [hw, ← mul_sum] at eq
  have h (a : ℕ → ℕ) : ‖∑ i ∈ range d, f (a i)‖ ≤ d :=
    (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hf (a i)).trans (by simp))
  rw [← norm_mul, show (∑ i ∈ range n, f i) * (w - 1) =
      (∑ i ∈ range d, f (n+i)) - ∑ i ∈ range d, f i by
        rw [mul_sub, mul_one, mul_comm]; linear_combination -eq]
  exact (norm_sub_le _ _).trans ((add_le_add (h (n+·)) (h id)).trans (by linarith))

theorem beats : ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, Far N α → ∀ lo hi : ℕ, 13*N ≤ lo → hi ≤ 15*N → ∀ (d b : ℕ), 0 < d → (d:ℝ) ≤ (rack N)^2 →
   ‖∑ z ∈ (Icc lo hi).filter (fun (z : ℕ) => z % d = b % d), wave α z‖ * (rack N)^100 ≤ N := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  intro α ha l u _ _ d b hd hd'
  have ht : 1 ≤ rack N := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  unfold Far at ha
  have hk : 102 ≤ (500:ℕ) := by decide
  generalize (500:ℕ) = k at ha hk
  have hh := ha d (round (α*d)) hd (hd'.trans (pow_le_pow_right₀ ht (by omega)))
  let f (i : ℕ) := if (l+i) % d = b % d then wave α (l+i) else 0
  have hf (i : ℕ) : ‖f i‖ ≤ 1 := by
    unfold f
    split
    · exact (DR.norm_e _).le
    · simp
  have hw (i : ℕ) : f (d+i) = DR.e (α*d) * f i := by
    unfold f
    rw [show l+(d+i) = l+i+d by omega, Nat.add_mod_right]
    split
    · change DR.e (α * ↑(l+i+d)) = DR.e (α*d) * DR.e (α * ↑(l+i))
      rw [Nat.cast_add, mul_add, add_comm, DR.e_add]
    · simp
  rw [sum_filter, show Icc l u = Ico l (u+1) by ext; simp, sum_Ico_eq_sum_range]
  let S := ‖∑ i ∈ range (u+1-l), f i‖
  have h := beatsBound d (u+1-l) f _ hf hw
  have hs : 0 ≤ S := norm_nonneg _
  have h1 : S * (4 * |α*d - round (α*d)|) ≤ 2*d :=
    (mul_le_mul_of_nonneg_left (beatsAway _) hs).trans h
  have h2 : S * (rack N)^k ≤ N * (rack N)^2 :=
    (mul_le_mul_of_nonneg_left hh.le hs).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
  have hp : 0 < rack N := zero_lt_one.trans_le ht
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hk) hs).trans h2

end Crown
