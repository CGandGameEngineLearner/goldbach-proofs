import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Inverse

/-!
Choose N with a/N⁶ tending to √2 and put H = a N². The quadratic part of the real root
disappears after three differences. Eight differences of the smooth correction have limit
−480√2.
-/

namespace SDR
noncomputable section
open Filter Topology Finset

open Real
lemma scale {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun n => a n / (N n : ℝ)^6) atTop (𝓝 (√2)) := by
  let f (n : ℕ) := (a n / √2) ^ (1/6:ℝ)
  have hf : Tendsto f atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/6:ℝ))).comp (ha.atTop_div_const (by positivity))
  refine ⟨fun n => ⌊f n⌋₊, tendsto_nat_floor_atTop.comp hf,?_⟩
  have h := tendsto_nat_floor_div_atTop.comp hf
  have ht := (tendsto_const_nhds (x:=√2)).div (h.pow 6) (by simp)
  rw [one_pow,div_one] at ht
  apply ht.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  have hh : (f n)^6 = a n / √2 := by
    unfold f
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  simp only [Pi.div_apply,Function.comp_apply,div_pow,hh,div_div_eq_mul_div]
  field_simp

lemma small_ratio {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hb : ∃ C, ∀ n, |b n| ≤ C) :
    Tendsto (fun n => b n / a n) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := -C)).div_atTop ha) ((tendsto_const_nhds (x := C)).div_atTop ha)
  · filter_upwards [ha.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (abs_le.mp (hc n)).1 hn
  · filter_upwards [ha.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (abs_le.mp (hc n)).2 hn

def pars (b c d N H : ℝ) : Pars := (b/N,c/N^2,(d+log (H*log H))/log H,1/log H)
lemma pars_lim {b c N H : ℕ → ℝ} (d : ℝ) (hb : ∃ C, ∀ n, |b n| ≤ C) (hc : ∃ C, ∀ n, |c n| ≤ C)
    (hn : Tendsto N atTop atTop) (hh : Tendsto H atTop atTop) :
    Tendsto (fun n => pars (b n) (c n) d (N n) (H n)) atTop (𝓝 base) := by
  have hl := Real.tendsto_log_atTop.comp hh
  refine (small_ratio hn hb).prodMk_nhds ((small_ratio ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn)
    hc).prodMk_nhds (Tendsto.prodMk_nhds ?_ (tendsto_const_nhds.div_atTop hl)))
  have h0 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have h1 := (((tendsto_const_nhds (x:=d)).div_atTop hl).add (h0.comp hl)).add
    (tendsto_const_nhds (x:=(1:ℝ)))
  rw [add_zero,zero_add] at h1
  apply h1.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 1)] with n h
  have h' := log_pos h
  simp only [Function.comp_apply, log_mul (show H n ≠ 0 by linarith) h'.ne']
  field_simp; ring

def rootAt (r : Root) (p : Pars) (d H h : ℝ) (j : ℕ) :=
  H * poly p (j*h) * (d+log (H*log H)) + H * fine r p (j*h)

lemma del_poly (p : Pars) (d H h : ℝ) (f : ℕ → ℝ) (j : ℕ) (k : ℕ) :
    del^[k+3] (fun i : ℕ => H * poly p (i*h) * d + H * f i) j = H * del^[k+3] f j := by
  induction k generalizing j with
  | zero =>
    norm_num [Function.iterate_succ_apply',del,poly]
    ring
  | succ k ih =>
    rw [Nat.succ_add,del_comm,del_comm _ f]
    simp only [del, ih, mul_sub]

lemma close_root (r : Root) {p : ℕ → Pars} (d : ℝ) {H h : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 base)) (hl : Tendsto h atTop (𝓝 0))
    (hh : ∀ᶠ n in atTop, 0 < h n) (hs : Tendsto (fun n => H n * (h n)^8) atTop (𝓝 (√2)))
    (M : ℕ) (hM : 0 < M) (a : ℤ) :
    ∃ j, ∃ᶠ n in atTop, Close M a (rootAt r (p n) d (H n) (h n) j) := by
  apply frequently_close M hM a _ (k:=7) (irrational_sqrt_two.mul_intCast (by decide : (-480:ℤ) ≠ 0))
  intro j
  have h1 := sample_limit (fine r) 8 j (fine_cd r) hp hl hh
  rw [fine_deriv] at h1
  norm_num only [Int.cast_neg,Int.cast_ofNat]
  apply (hs.mul h1).congr'
  filter_upwards [hh] with n hn
  unfold rootAt
  rw [del_poly _ _ _ _ (fun i : ℕ => fine r (p n) (i*h n)) j 5]
  norm_num; field_simp

end
end SDR
