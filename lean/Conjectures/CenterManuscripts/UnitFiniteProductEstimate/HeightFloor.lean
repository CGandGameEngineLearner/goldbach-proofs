import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.HeightBaseChange
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.MahlerDet
import Mathlib.NumberTheory.Bertrand

/-!
A weak but uniform height lower bound. We apply the determinant of
Matveev (1996) at a larger prime than in Matveev/MahlerBound.lean.
The denominator and base-field reduction are adapted from the latter file
by Javier Cobos del Álamo and the lean-matveev-theorem contributors,
https://github.com/jcobosmeta/lean-matveev-theorem v0.2.0 (Apache-2.0).
-/
namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Module Finset Real Matveev
variable {K : Type} [Field K] [NumberField K]

lemma half_log_two : 1/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  linarith

private lemma det_numeric {d p : ℕ} (hd : 0 < d) (hp : 4*d < p) (hp' : p ≤ 2*(4*d))
    {H : ℝ} (hH : 1 ≤ H)
    (h : (p:ℝ) ^ (2*d) ≤ ((2*d:ℕ):ℝ) ^ (2*d) * H ^ (2*(2*d-1)*(p+1))) :
    1 / (36*d:ℝ) ≤ log H := by
  have h0 : 0 < p := by omega
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpR : (4:ℝ)*d ≤ p := by exact_mod_cast hp.le
  have hpR' : (p:ℝ)+1 ≤ 9*d := by exact_mod_cast (show p+1 ≤ 9*d by omega)
  have hl := log_le_log (by positivity) h
  have HH : 0 < H := by linarith
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hl
  have hlp : log 2 + log (↑(2*d:ℕ):ℝ) ≤ log p := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by push_cast; linarith)
  have hc : ((2 * (2*d-1) * (p+1) : ℕ):ℝ) ≤ (2:ℝ)*(2*d)*(9*d) := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le (2*d) 1))
      (show p+1 ≤ 9*d by omega))
  have hs := mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg (2*d) (α := ℝ))
  have h1 := mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (2*d) (α := ℝ))
  have h2 := mul_le_mul_of_nonneg_right hc (log_nonneg hH)
  have hcast : (↑(2*d:ℕ):ℝ) = 2*d := by push_cast; rfl
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  rw [hcast] at hs h1 hl
  linarith only [hl, hs, h1, h2]

lemma generator_height (x : K) (hx : IntermediateField.adjoin ℚ {x} = ⊤) (hx0 : x ≠ 0)
    (hroot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    1 / (36 * finrank ℚ K : ℝ) ≤ logHeight₁ x := by
  have hd : 0 < finrank ℚ K := finrank_pos
  obtain ⟨n, hn, a, ha, hN⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  have hH := DiscHeight.mulHeight₁_eq_mul x hn ha hN
  have hM : 1 ≤ ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := one_le_prod₀ fun _ _ ↦ le_max_right _ _
  rw [logHeight₁_eq_log_mulHeight₁, hH]
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    rw [Nat.cast_one, one_mul] at ha ⊢
    subst x
    have ha0 : a ≠ 0 := fun h ↦ hx0 (by rw [h]; rfl)
    obtain ⟨p,hp,hpd,hup⟩ := Nat.exists_prime_lt_and_le_two_mul (4*finrank ℚ K) (by positivity)
    have h := MahlerDet.discr_sq_mul_le a hx ha0 hroot hp (by omega)
    have hdisc : (1:ℝ) ≤ |(discr K:ℝ)| := by
      exact_mod_cast Int.one_le_abs (discr_ne_zero K)
    exact det_numeric hd hpd hup hM ((le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ hdisc)).trans h)
  · have hdR : (1:ℝ) ≤ finrank ℚ K := by exact_mod_cast hd
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (by linarith : (2:ℝ) ≤ 36 * finrank ℚ K)).trans
      (half_log_two.trans (log_le_log (by norm_num) (hnR.trans
        (le_mul_of_one_le_right (by positivity) hM))))

theorem height_floor (x : K) (hx0 : x ≠ 0) (hroot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    1 / (36 * finrank ℚ K : ℝ) ≤ logHeight₁ x := by
  let E := IntermediateField.adjoin ℚ {x}
  let y : E := IntermediateField.AdjoinSimple.gen ℚ x
  have hy : (y : K) = x := IntermediateField.AdjoinSimple.coe_gen ℚ x
  have hgen : IntermediateField.adjoin ℚ {y} = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top, hy]
  have hy0 : y ≠ 0 := fun h ↦ hx0 (by rw [← hy, h]; rfl)
  have h1 := generator_height y hgen hy0 fun n hn h ↦ hroot n hn (by
    rw [← hy]
    have := congrArg Subtype.val h
    simpa using this)
  have h2 := HeightBaseChange.logHeight₁_ringHom' (algebraMap E K) y
  rw [show algebraMap E K y = x from hy] at h2
  have hD : (finrank ℚ E : ℝ) ≤ finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ E K]
    exact_mod_cast Nat.le_mul_of_pos_right _ finrank_pos
  have hd : 0 < finrank ℚ E := finrank_pos
  refine (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 36))).trans (h1.trans ?_)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < finrank ℚ E)
  rw [h2]
  exact mul_le_mul_of_nonneg_right hD (zero_le_logHeight₁ _)

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
