import Conjectures.TriangleLogSaving.Dc06.Defs

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes
open Wdg

theorem setup : ∀ᶠ K : ℕ in atTop, let Y := 8^K
    ∀ Z N : ℕ, Y ≤ Z → N < 2*Y → Z ≤ N → 8*N ≤ 9*Z →
    Even N → (Y:ℝ)*(1+1/(log Y)^2) ≤ (N:ℝ) → Nice Z N →
    let X := N/2
    let D := (2^(K-1)*X-1).sqrt + 1
    let d := Real.sqrt ((2:ℝ)^(K-1)*X)
    Site K Z N D X ((X:ℝ)/d) d (log ((N:ℝ)/Y)/6) ∧ log Z ≤ 2*log Y := by
  obtain ⟨M, hm⟩ := eventually_atTop.mp ((scales 8).and prime)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (8:ℕ))
  filter_upwards [eventually_ge_atTop 1000000, ht.eventually (eventually_ge_atTop M)]
    with K hk hM
  intro Y Z N hy hn hz hu he hnear hgood X D d
  obtain ⟨⟨hl,hs⟩,hpr⟩ := hm Z (le_trans hM hy)
  have hly := (hm Y hM).1.1
  have g := geometry (K := K) (by omega) (Y := Y) rfl hy hn hz hu hly he hnear
  let V := (X:ℝ)/d
  have hw : 100 ≤ V := g.wide
  have hg : 2*V ≤ d := g.gap
  have dp : 0 < d := by linarith
  have yp : 0 < (Y:ℝ) := by unfold Y; positivity
  have hz' : (Y:ℝ) ≤ Z := by exact_mod_cast hy
  have hz'' : (Z:ℝ) ≤ 2*Y := by exact_mod_cast (show Z ≤ 2*Y by omega)
  have hmin := log_le_log yp hz'
  have hmax := log_le_log (yp.trans_le hz') hz''
  rw [log_mul (by norm_num) yp.ne'] at hmax
  have ly : log Y = (K:ℝ)*(3*log 2) := by
    rw [show (Y:ℝ) = ((2:ℝ)^3)^K by simp [Y]; norm_num,log_pow,log_pow]
    norm_num
  refine ⟨⟨g,hk,?_,?_,?_,?_,hgood,hpr,tone g,?_⟩,by linarith [log_two_lt_d9]⟩
  · nlinarith [log_two_gt_d9]
  · have hkr : (1000000:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith [log_two_lt_d9]
  · rw [← mul_div_assoc, eq_div_iff dp.ne', ← sq]
    exact Real.sq_sqrt (by positivity)
  · have hD : (D:ℝ) ≤ d+1 := g.high
    have hprod : V*d = X := g.prod
    have hh : (N:ℝ) = 2*X := g.half
    exact_mod_cast (show (10:ℝ)*D < N by nlinarith)
  · change (log Z)^8 ≤ V
    by_contra! hh
    have hb : (Z:ℝ) ≤ (V/2)^4 := g.big
    exact (pow_lt_pow_left₀ (show V/2 < (log Z)^8 by linarith)
      (by linarith) (by decide : 4 ≠ 0)).not_ge (hs.trans hb)

end Lanes
