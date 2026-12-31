import Conjectures.TriangleLogSaving.Gw09.Plentiful
import Conjectures.TriangleLogSaving.Gw09.Greedy
import Conjectures.TriangleLogSaving.Gw09.Counts

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ExtraS

open scoped Topology

private lemma keep {N W C L a b : ℝ} (hn : 0 < N) (hw : 1 ≤ W) (hc : 1 ≤ C) (hl : 0 < L)
    (hp : N*W ≤ C*L^2*a) (hd : (a-b)*L^((2:ℝ)+1/4) ≤ 50*N)
    (hs : 100*C ≤ L^((1:ℝ)/4)) :
    N*W ≤ 2*C*L^2*b := by
  have hc0 : 0 < C := by linarith
  have hnw : N ≤ N*W := by simpa using mul_le_mul_of_nonneg_left hw hn.le
  rw [Real.rpow_add hl, Real.rpow_ofNat] at hd
  by_cases hab : a ≤ b
  · have hh := mul_le_mul_of_nonneg_left hab (show 0 ≤ C*L^2 by positivity)
    linarith
  have hle := mul_le_mul_of_nonneg_left hs (show 0 ≤ (a-b)*L^2 by
    exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hab)) (sq_nonneg _))
  linarith

private lemma sparse {N L b ε C f : ℝ} (hn : 0 < N) (hl : 0 < L)
    (hc : 1 ≤ C) (hf : 0 ≤ f) (ha : N ≤ 2*C*L^2*b)
    (hb : b*L^((5:ℝ)/2 - ε/2) ≤ 2*f*N) (hh : 4*C ≤ L^(ε/2)) :
    L^((1:ℝ)/2-ε) ≤ f := by
  have hc0 : 0 < C := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < N * L^(ε/2) by positivity)
  calc
    _ = N * L^((1:ℝ)/2-ε/2) := by
      rw [show (1:ℝ)/2-ε/2 = 1/2-ε+ε/2 by ring, Real.rpow_add hl]
      ring
    _ ≤ 2*C*L^2*b * L^((1:ℝ)/2-ε/2) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = 2*C*(b*L^((5:ℝ)/2-ε/2)) := by
      rw [show (5:ℝ)/2-ε/2 = 2+(1/2-ε/2) by ring, Real.rpow_add hl, Real.rpow_ofNat]
      ring
    _ ≤ 2*C*(2*f*N) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = f * N * (4*C) := by ring
    _ ≤ _ := by rw [← mul_assoc f N (L^(ε/2))]; exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem result : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ s, Stage n s →
      c*Y n ≤ ((elite n s).card:ℝ) ∧
      (∃ F, covers n s F ∧ (F.card:ℝ) ≤ (Real.log n)^((1:ℝ)/2+ε)) ∧
      (∀ F, covers n s F → (Real.log n)^((1:ℝ)/2-ε) ≤ (F.card:ℝ)) := by
  obtain ⟨C,hc,hp⟩ := plentiful
  have hc0 : 0 < C := by linarith
  refine ⟨1/(2*C), by positivity, ?_⟩
  intro ε he
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht1 := (tendsto_rpow_atTop (show 0 < (1:ℝ)/4 by norm_num)).comp ht
  have ht2 := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp ht
  filter_upwards [hp, loss, scarce _ (half_pos he), greedy ε he,
    ht1.eventually (eventually_ge_atTop (100*C)), ht2.eventually (eventually_ge_atTop (4*C)),
    ht.eventually (eventually_gt_atTop 0)] with n hp' hd hs hg h1 h2 hl
  intro s h
  have hn : 1 ≤ n := by have := h.hn; omega
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hw := adjust_ge n hn
  have hk := keep hnp hw hc hl (hp' s h) (hd s h) h1
  refine ⟨?_,hg s,fun F hf => sparse hnp hl hc (Nat.cast_nonneg _) ?_ (hs s h F hf) h2⟩
  · rw [show 1/(2*C)*Y n = (n:ℝ)*adjust n/(2*C*(Real.log n)^2) by
      unfold Y adjust; ring]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · exact (show (n:ℝ) ≤ n*adjust n by simpa using mul_le_mul_of_nonneg_left hw hnp.le).trans hk

end ExtraS
