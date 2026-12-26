import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Cross

/-!
Move from the real crossing to the requested residue class. The gap left after rounding is
bounded away from both endpoints of the unit digit interval.
-/

namespace SDR
noncomputable section
open Filter Topology Finset

open Real
lemma exp_smaller (C : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ) * a^n < b^n := by
  have hb := ha.trans hab
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity : 0 ≤ a/b)
    ((div_lt_one hb).mpr hab)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  simpa only [pow_one, ← mul_assoc, div_pow,← mul_div_assoc,div_lt_one (by positivity : 0 < b^n)] using hn

lemma upper (m : ℕ) 
    (he : log 230 * 4 * (m:ℝ) * 230^m < 240^m)
    (a H x t : ℝ) (ha : 0 < a) (ha' : a ≤ 56^m) (hH : 1 < H)
    (hs : H^3 ≤ a^4) (hx : x ≤ H * log H * 2) (ht : t ≤ x*2) : t ≤ 240^m := by
  have hH' : H ≤ 230^m := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    apply hs.trans
    apply (pow_le_pow_left₀ ha.le ha' 4).trans
    rw [← pow_mul,← pow_mul,mul_comm m,mul_comm m, pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hl := log_le_log (show 0 < H by linarith) hH'
  rw [log_pow] at hl
  apply ht.trans
  apply (mul_le_mul_of_nonneg_right hx (by norm_num : (0:ℝ)≤2)).trans
  apply le_trans _ he.le
  have h1 := mul_le_mul hH' hl (log_pos hH).le (by positivity)
  linarith

lemma selection (M : ℕ) (hM : 0 < M) (s : ℤ) (d : ℝ) {a b c : ℕ → ℝ} {m : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : ∃ C, ∀ n, |b n| ≤ C) (hc : ∃ C, ∀ n, |c n| ≤ C)
    (hm : Tendsto m atTop atTop) (ham : ∀ᶠ n in atTop, a n ≤ 56^m n) :
    ∃ (φ q : ℕ → ℕ) (t : ℕ → ℤ), Tendsto φ atTop atTop ∧ Tendsto q atTop atTop ∧
      Tendsto (fun n => (t n : ℝ)) atTop atTop ∧
      let u := fun n => amount (a (φ n)) (b (φ n)) (c (φ n)) (q n)
      Tendsto (fun n => u n / t n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (M:ℤ) ∣ t n-s ∧ (t n:ℝ) ≤ 240^m (φ n) ∧
        1/8 < (t n:ℝ) - u n * (d+log (t n)) ∧ (t n:ℝ) - u n * (d+log (t n)) < 7/8 := by
  obtain ⟨q,H,x,hq,hH,hx,hf,he⟩ := roots M hM s d ha hb hc
  choose φ hφ ht using frequently_atTop.mp hf
  have hp : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  unfold Close at ht
  choose t ht0 htl htu using ht
  let u n := amount (a (φ n)) (b (φ n)) (c (φ n)) (q (φ n))
  have htl' (n) : x (φ n) < (t n:ℝ) := by linarith [htl n]
  have hT : Tendsto (fun n => (t n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => (htl' n).le) (hx.comp hp)
  have hL := tendsto_atTop_add_const_left _ d (Real.tendsto_log_atTop.comp hx)
  have hU : ∀ᶠ n in atTop, 0 < u n ∧ u n/x (φ n) < 1/8 := by
    filter_upwards [hp.eventually he,hp.eventually (hx.eventually (eventually_gt_atTop 0)),
      hp.eventually (hL.eventually (eventually_gt_atTop 8))] with n hn h1 h2
    have hu : x (φ n) = u n * (d+log (x (φ n))) := hn.1
    change 8 < d + log (x (φ n)) at h2
    have hu' := pos_of_mul_pos_left (hu ▸ h1 : 0 < u n * (d+log (x (φ n)))) (by linarith)
    exact ⟨hu',(div_lt_iff₀ h1).mpr (by nlinarith)⟩
  refine ⟨φ,q ∘ φ,t,hp,hq.comp hp,hT,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (hL.comp hp))
    filter_upwards [hU,hT.eventually (eventually_gt_atTop 0)] with n h1 h2
    exact div_nonneg h1.1.le h2.le
    filter_upwards [hU,hp.eventually he,hT.eventually (eventually_gt_atTop 0),
      hp.eventually (hL.eventually (eventually_gt_atTop 0))] with n h1 h2 h3 h4
    apply (div_le_div_iff₀ h3 h4).mpr
    simp only [one_mul,Function.comp_apply]; rw [← h2.1]; exact (htl' n).le
  · filter_upwards [hU,hp.eventually he,hp.eventually (hx.eventually (eventually_gt_atTop 1)),
        hp.eventually (hH.eventually (eventually_gt_atTop 1)),hp.eventually ham,
        hp.eventually (ha.eventually (eventually_gt_atTop 0)),
        (hm.comp hp).eventually (exp_smaller (log 230*4) (by norm_num : (0:ℝ)<230) (by norm_num : (230:ℝ)<240))]
        with n hn he' hx' hH' ha' ha0 hsm
    have hi := htl' n
    have h1 : 0 < x (φ n) := by linarith
    have h2 := h1.trans hi
    refine ⟨ht0 n,upper (m (φ n)) hsm _ _ _ _ ha0 ha' hH' he'.2.2 he'.2.1 (by linarith [htu n]),?_⟩
    have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne'] at h3
    have h4 : log (t n) - log (x (φ n)) ≤ 1 / x (φ n) := by
      apply h3.trans
      field_simp; linarith [htu n]
    have h5 := mul_le_mul_of_nonneg_left h4 hn.1.le
    rw [← mul_div_assoc,mul_one] at h5
    have h6 := mul_le_mul_of_nonneg_left (log_le_log h1 hi.le) hn.1.le
    have h7 : x (φ n) = u n * (d+log (x (φ n))) := he'.1
    change 1/8 < (t n:ℝ)-u n*_ ∧ (t n:ℝ)-u n*_ < 7/8
    constructor <;> linarith [htl n,htu n,hn.2]

end
end SDR
