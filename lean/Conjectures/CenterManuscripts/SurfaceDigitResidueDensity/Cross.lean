import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Scale

/-!
The normalized root is multiplied by H log H to solve x = u(d + log x). Its size is controlled
by H³ ≤ a⁴, which leaves room for the final counting estimate.
-/

namespace SDR
noncomputable section
open Filter Topology Finset

open Real
def amount (a b c : ℝ) (q : ℕ) := a * ((q:ℝ)^2+b*q+c)

lemma root_eq (r : Root) (a b c d H : ℝ) (N j : ℕ)
    (hN : 0 < (N:ℝ)) (hh : H = a * (N:ℝ)^2) (hh1 : 1 < H)
    (p : Pars) (hp : p = pars b c d N H) (z : ℝ) (hz : z = r.f (arg p (j*(N:ℝ)⁻¹)))
    (he : z - (arg p (j*(N:ℝ)⁻¹)).1 * log (1+z) = (arg p (j*(N:ℝ)⁻¹)).2) (hz1 : 0 < 1+z) :
    let x := rootAt r p d H (N:ℝ)⁻¹ j
    x = H * log H * (1+z) ∧ x = amount a b c (N+j) * (d+log x) := by
  have hl := Real.log_pos hh1
  have hl1 : 0 < H * log H := mul_pos (by linarith) hl
  let u := poly p (j*(N:ℝ)⁻¹)
  have ha : amount a b c (N+j) = H * u := by
    unfold amount u poly; rw [hp]; unfold pars; dsimp only
    push_cast; rw [hh];field_simp
  have hv : z - u * (1/log H) * log (1+z) = u * ((d+log (H*log H))/log H) - 1 := by
    simpa only [arg,hp,pars,u] using he
  have hh2 : rootAt r p d H (N:ℝ)⁻¹ j = H * log H * (1+z) := by
    unfold rootAt fine
    rw [← hz]
    change H*u*_+H*(u*_) = _
    field_simp at hv
    rw [mul_comm (log H) H] at hv
    linear_combination -H * hv
  refine ⟨hh2,?_⟩
  conv => rhs; rw [ha,hh2,Real.log_mul hl1.ne' hz1.ne']
  unfold rootAt fine
  rw [← hz]
  unfold u; ring

lemma roots (M : ℕ) (hM : 0 < M) (s : ℤ) (d : ℝ) {a b c : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) (hb : ∃ C, ∀ n, |b n| ≤ C) (hc : ∃ C, ∀ n, |c n| ≤ C) :
    ∃ (q : ℕ → ℕ) (H x : ℕ → ℝ), Tendsto q atTop atTop ∧ Tendsto H atTop atTop ∧
      Tendsto x atTop atTop ∧ (∃ᶠ n in atTop, Close M s (x n)) ∧
      ∀ᶠ n in atTop, x n = amount (a n) (b n) (c n) (q n) * (d+log (x n)) ∧
        x n ≤ H n * log (H n) * 2 ∧ H n ^ 3 ≤ a n ^ 4 := by
  obtain ⟨N,hN,hs⟩ := scale ha
  obtain ⟨r⟩ := root_exists
  let H (n : ℕ) := a n * (N n : ℝ)^2
  have hN' := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hN
  have hn : ∀ᶠ n in atTop, 0 < (N n:ℝ) := hN'.eventually (eventually_gt_atTop 0)
  have hh : Tendsto H atTop atTop :=
    ha.atTop_mul_atTop₀ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hN')
  let p (n : ℕ) := pars (b n) (c n) d (N n) (H n)
  have hp : Tendsto p atTop (𝓝 base) := pars_lim d hb hc hN' hh
  let h (n : ℕ) := (N n:ℝ)⁻¹
  have hl : Tendsto h atTop (𝓝 0) := hN'.inv_tendsto_atTop
  have hs' : Tendsto (fun n => H n * (h n)^8) atTop (𝓝 (√2)) := by
    apply hs.congr'
    filter_upwards [hn] with n h'
    unfold h H; field_simp
  obtain ⟨j,hj⟩ := close_root r d hp hl (hn.mono fun _ h' => inv_pos.mpr h') hs' M hM s
  let x n := rootAt r (p n) d (H n) (h n) j
  let v (n : ℕ) := arg (p n) (j * h n)
  have hv : Tendsto v atTop (𝓝 0) := by
    have ht := (show Continuous (Function.uncurry arg) by unfold Function.uncurry arg poly;fun_prop).tendsto (base,0)
    rw [Function.uncurry_apply_pair,arg_zero] at ht
    have hj' : Tendsto (fun n => j*h n) atTop (𝓝 0) := by simpa using hl.const_mul (j:ℝ)
    have h' := ht.comp (hp.prodMk_nhds hj')
    exact h'
  have hz : Tendsto (fun n => 1+r.f (v n)) atTop (𝓝 1) := by
    have ht := r.cd.continuousAt.tendsto.comp hv
    rw [r.zero] at ht
    simpa using ht.const_add 1
  have he : ∀ᶠ n in atTop, x n = H n * log (H n) * (1+r.f (v n)) ∧
      x n = amount (a n) (b n) (c n) (N n + j) * (d+log (x n)) := by
    filter_upwards [hn,hh.eventually (eventually_gt_atTop 1),hv.eventually r.eqn,
      hz.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with n h1 h2 h3 h4
    exact root_eq r (a n) (b n) (c n) d (H n) (N n) j h1 rfl h2 (p n) rfl (r.f (v n)) rfl h3 h4
  refine ⟨fun n => N n+j,H,x,tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hN,hh,
    ((hh.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hh)).atTop_mul_pos
      (by norm_num) hz).congr' (he.mono fun _ he' => he'.1.symm),hj,?_⟩
  filter_upwards [he,hz.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),hn,
      hh.eventually (eventually_gt_atTop 1),ha.eventually (eventually_gt_atTop 0),
      hs.eventually (lt_mem_nhds (by norm_num [Real.lt_sqrt] : (1:ℝ) < √2))] with n h1 h2 h3 h4 h5 h6
  refine ⟨h1.2,h1.1.le.trans (mul_le_mul_of_nonneg_left (le_of_lt h2)
    (mul_nonneg (by linarith) (log_pos h4).le)),?_⟩
  have h7 : (N n:ℝ)^6 < a n := by simpa using (lt_div_iff₀ (by positivity : 0 < (N n:ℝ)^6)).mp h6
  unfold H
  calc
    _ = a n ^ 3 * (N n:ℝ)^6 := by ring
    _ ≤ a n ^ 3 * a n := by gcongr
    _ = _ := by ring

end
end SDR
