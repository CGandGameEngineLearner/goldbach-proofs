import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Decay
namespace Twig
noncomputable section

variable {P : ℤ → Prop} {L b : ℝ} {d R : ℕ}

lemma step_count (hR : 1 ≤ R) (hP : Sep R P) (H : Bound P L d b) (hb : 20/R ≤ b) :
    Bound P L (d+(steps R+2)) (b-1/steps R) := by
  let N := steps R
  have hRN : R ≤ N := by unfold N steps; nlinarith
  have hN := hR.trans hRN
  have hb' : 0 ≤ b := (by positivity : (0:ℝ) ≤ 20/R).trans hb
  have hhelp (s : State) (x y : ℝ) (m : ℕ) (hs : Ok s) (hy : 1 ≤ y) (hxy : y ≤ x)
      (h2 : x ≤ 2*y) (hd : d+N+1 ≤ m) (hjk : s.k = 0 ∨ s.j = 0) :
      cnt P L m s x y ≤ (b-20/N)*mass L x y := by
    rcases hjk with hk|hj
    · apply (good_start hR hP H hb hs hk hy hxy (by omega : d+R ≤ m)).trans
      apply mul_le_mul_of_nonneg_right _ (mass_nn L (hy.trans hxy) hy)
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _
    have hx := hy.trans hxy
    refine useF (n := m-1) (a := 100) hx hy h2 (by omega) (by norm_num) (by norm_num) hN
      (transfer H hb' hs.goT hy (by linarith) (by linarith) hN (by omega))
      (good_start hR hP H hb hs.goF hj hx (by linarith) (by omega)) (by norm_num)
  intro s x y m hs hy hxy h2 hd
  change d+(N+2) ≤ m at hd
  have hx := hy.trans hxy
  by_cases h : s.k = 0 ∨ s.j = 0
  · apply (hhelp s x y m hs hy hxy h2 (by omega) h).trans
    apply mul_le_mul_of_nonneg_right _ (mass_nn L hx hy)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _
  have hi : s.i = 0 := by unfold Ok at hs; omega
  refine useF (n := m-1) (a := 20) hx hy h2 (by omega) (by norm_num) (by norm_num) hN
    (transfer H hb' hs.goT hy (by linarith) (by linarith) hN (by omega))
    (hhelp _ _ _ _ hs.goF hx (by linarith) (by linarith) (by omega) (Or.inr hi)) (by norm_num)

def need (R : ℕ) := steps R * (steps R + 2)

lemma thin (L : ℝ) (hR : 1 ≤ R) (hP : Sep R P) : Bound P L (need R) (20/R) := by
  let N := steps R
  have hn : 0 < N := by unfold N steps; positivity
  have h (k : ℕ) (hk : k ≤ N) :
      Bound P L (k*(N+2)) (20/R + ((N:ℝ)-k)/N) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, div_self (show (N:ℝ) ≠ 0 by positivity)]
      intro s x y m _ hy hxy _ _
      exact (trivial_count P L _ _ (hy.trans hxy) hy).trans
        (le_mul_of_one_le_left (mass_nn L (hy.trans hxy) hy) (by linarith [show (0:ℝ) ≤ 20/R by positivity]))
    | succ k ih =>
      have hk' : (k:ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
      have h0 := step_count hR hP (ih (by omega)) (le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr hk') (by positivity)))
      rw [Nat.succ_mul, Nat.cast_succ, show (N:ℝ)-(k+1) = (N:ℝ)-k-1 by ring, sub_div, ← add_sub_assoc]
      exact h0
  simpa [need,N] using h N le_rfl

end
end Twig
