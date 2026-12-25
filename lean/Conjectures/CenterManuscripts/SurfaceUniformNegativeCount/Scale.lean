import Mathlib
import Conjectures.CenterManuscripts.SurfaceGrowthGap.PolyAsymp
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Global
namespace Twig
noncomputable section

open SurfaceCore SIO SurfaceGrowthGap
def power (r : ℕ) := 2 * (24 * (r+1))
def mult (D C r : ℕ) := (D + C*10202^r + 1) * 18^(24*(r+1))

lemma need_le {n e : ℕ} (hn : 1 ≤ n) (he : e ≤ n) :
    (1:ℝ)+e+need (n^6) ≤ 10202 * (n:ℝ)^24 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (e:ℝ) ≤ n := by exact_mod_cast he
  have h3 : (n:ℝ) ≤ (n:ℝ)^24 := le_self_pow₀ h1 (by decide)
  have h4 : (n:ℝ)^12 ≤ (n:ℝ)^24 := pow_le_pow_right₀ h1 (by decide)
  unfold need steps
  push_cast
  linarith

lemma dominate {n e C D r M : ℕ} {u : ℝ} (hn : 1 ≤ n) (he : e ≤ n) (hu : 1 ≤ u)
    (hn' : (n:ℝ) ≤ 18*u^2) (hm : mult D C r ≤ M) :
    (D:ℝ)*(n^6:ℕ) ≤ M*u^power r ∧
    (C:ℝ)*(1+e+need (n^6))^r < M*u^power r := by
  set a := 24*(r+1)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : ((D:ℝ)+C*10202^r+1)*(n:ℝ)^a ≤ M*u^power r := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn' a)
      (by positivity : 0 ≤ (D:ℝ)+C*10202^r+1)).trans ?_
    rw [mul_pow, ← mul_assoc, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  constructor
  · apply le_trans _ hh
    rw [Nat.cast_pow]
    exact mul_le_mul (by linarith [show 0 ≤ (C:ℝ)*10202^r by positivity])
      (pow_le_pow_right₀ hn1 (show 6 ≤ a by omega)) (by positivity) (by positivity)
  · have hlt : (C:ℝ)*10202^r < D+C*10202^r+1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
    apply lt_of_lt_of_le _ hh
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (need_le hn he) r) (Nat.cast_nonneg C))
    rw [mul_pow,← mul_assoc, ← pow_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn1 (show 24*r ≤ a by omega)) (by positivity))
      (mul_lt_mul_of_pos_right hlt (by positivity))

lemma large {q : Qd} {p : Tuple} (hv : Valid p) (ht : IsO q (p.2.2 0))
    (hu : 2*p.2.2 0+1 ≠ 0) {C D r M : ℕ} (hm : mult D C r ≤ M) :
    (D:ℝ)*(size p^6:ℕ) ≤ ‖Tc M (power r) p.1 p.2.1 (p.2.2 0)‖ ∧
    (C:ℝ)*(1+p.1+need (size p^6))^r < ‖Tc M (power r) p.1 p.2.1 (p.2.2 0)‖ := by
  let u := ‖Tc 1 1 p.1 p.2.1 (p.2.2 0)‖
  obtain ⟨h1,h2,h3⟩ := Tc_lower 1 1 le_rfl le_rfl p.1 p.2.1 ht hu
  change (2:ℝ)+p.1+p.2.1 ≤ u at h1
  change (1:ℝ) * ((1+p.1+‖p.2.2 0‖)/4)^1 ≤ u at h2
  have h4 : 1 ≤ u := by simpa [u] using h3
  have h5 : ‖p.2.2 0‖ ≤ 4*u := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
  have hn : (size p:ℝ) ≤ 18*u^2 := by
    unfold size
    push_cast
    rw [hv.1]
    linarith only [h1, pow_le_pow_left₀ (norm_nonneg _) h5 2, le_self_pow₀ h4 (show (2:ℕ) ≠ 0 by decide)]
  have heq : ‖Tc M (power r) p.1 p.2.1 (p.2.2 0)‖ = M*u^power r := by
    simp [u,Tc,norm_pow]
  rw [heq]
  exact dominate (n := size p) (e := p.1) (by unfold size;omega) (by unfold size;omega) h4 hn hm

def ceilingL (c H : ℕ) : ℝ := (c+2:ℝ)*(1+Real.log H)

lemma log_bound {H c n : ℕ} (hH : 2 ≤ H) {T : ℝ} (hT : 2 ≤ T)
    (h : T^n ≤ T^c * H) : (n:ℝ)+1 ≤ ceilingL c H := by
  have h1 : 2^(n-c) ≤ H := by
    by_cases hh : n ≤ c
    · rw [Nat.sub_eq_zero_of_le hh,pow_zero];omega
    have hn : T^c*T^(n-c) ≤ T^c * H := by rw [← pow_add, Nat.add_sub_of_le (by omega : c ≤ n)]; exact h
    have ht : 0 < T := by linarith
    have h2 := le_of_mul_le_mul_left hn (pow_pos ht c)
    exact_mod_cast (pow_le_pow_left₀ (by norm_num) hT (n-c)).trans h2
  have h2 := Nat.le_log_of_pow_le (by decide : 1 < 2) h1
  have h3 : (n:ℝ) ≤ c+(Nat.log 2 H:ℝ) := by exact_mod_cast (by omega : n ≤ c+Nat.log 2 H)
  unfold ceilingL
  have hl := nat_log2_le_two_log H hH
  have h4 := Real.log_nonneg (show 1 ≤ (H:ℝ) by exact_mod_cast (by omega : 1 ≤ H))
  nlinarith [Nat.cast_nonneg (α := ℝ) c]

end
end Twig
