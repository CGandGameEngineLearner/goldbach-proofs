import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part022
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.MarginExchange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginExchange

open BPSW.FreezeBound BPSW.FreezeFixed BPSW.ShiftTriangle BPSW.MarginCut
open BPSW.MassBox BPSW.MassData BPSW.SlotCut BPSW.SlotCenter BPSW.BoxDyadic

set_option maxHeartbeats 850000 in
noncomputable def kept (s p R n : ℕ) (e : ℝ) (d m : ℕ) :=
  tri (N s m) (fun i => F s m i - center s m)
    (fun u => if u ∈ lost (bits s m) (bits s m/d) then 0
      else delta (W s m) (SlotPrice.C (W s m)) u) (fun _ => beta (N s m) p R (W s m) n e)

variable {s n R : ℕ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (p n : ℕ) (e : ℝ) (hR : 0 < R) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |FreezeExchange.compare s p R n e m - kept s p R n e d m| ≤ center s m / 512 := by
  have hr := (SlotCenter.positive hs).2
  have hc : 0 ≤ budget n R e := mul_nonneg
    (zero_le_one.trans (FreezeHarmonic.C_ge_one n)) (FreezeSum.positive n R e)
  have ht := MarginPrice.small hs (12 * ratio s * budget n R e) (by positivity)
    (show (0:ℝ) < 1/512 by norm_num)
  filter_upwards [ht,eventually_ge_atTop 8] with d hd hd'
  filter_upwards [hd,MarginScales.eventual hs hd',SlotCenter.eventual hs,
    FreezeExchange.height hs n] with m he hs' hcenter hh
  obtain ⟨hN,hc',hf⟩ := hcenter
  have hz := (SlotCenter.positive hs).1.trans_le hc'
  obtain ⟨hw,ha,hk,_,_⟩ := hs'
  have hp : 0 < H (N s m) := Real.log_pos (by exact_mod_cast (show 1 < 2*N s m by omega))

  unfold FreezeExchange.compare kept
  refine (MarginRemove.estimate (by omega : 0 < N s m)
    (show 0 ≤ ratio s * center s m by positivity)
    (show 0 ≤ 6 * budget n R e / H (N s m) by positivity) hf
    (fun y hy hu => MarginBeta.initial hN hR hh hy hu p (W s m) e) _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (MarginCut.total hw ha hk) (by positivity)).trans ?_
  have hlast := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr he) hz.le
  refine le_trans (le_of_eq ?_) (hlast.trans_eq ?_) <;> ring

end BPSW.MarginExchange
end

/- Adapted from BPSW.StairExchange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairExchange

open BPSW.MassBox BPSW.MassData BPSW.SlotCut BPSW.SlotCenter BPSW.BoxDyadic
open BPSW.ShiftTriangle BPSW.StairTriangle

set_option maxHeartbeats 850000 in
def q (b : ℕ) := 2*Nat.log 2 b+2

set_option maxHeartbeats 850000 in
noncomputable def value (s p R n : ℕ) (e : ℝ) (d m : ℕ) :=
  stair (N s m) (bits s m) (bits s m/d) (2^q (bits s m))
    (term (fun i => F s m i - center s m) (delta (W s m) (SlotPrice.C (W s m)))
      (FreezeFixed.beta (N s m) p R (W s m) n e))

variable {s d R : ℕ}

set_option maxHeartbeats 850000 in
theorem grows (hs : 100 ≤ s) : Tendsto (bits s) atTop atTop := by
  have hh : 0 < s := by omega
  exact tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m
    (by positivity : 0 < 24*s*s)) tendsto_id

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (p n : ℕ) (e : ℝ) (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      |MarginExchange.kept s p R n e d m - value s p R n e d m| ≤ center s m / 512 := by
  let B := (n:ℝ) * FreezeSum.C n R e
  have hb : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (FreezeSum.positive _ _ _)
  have hr := (SlotCenter.positive hs).2
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt (512*72*ratio s*B)
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (grows hs).eventually (StairScale.eventual hd),
    (grows hs).eventually (eventually_ge_atTop b₀)] with m h hs' hsc ht
  obtain ⟨hN,hc,hf⟩ := h
  have hz := (SlotCenter.positive hs).1.trans_le hc
  obtain ⟨hw,ha,hk,h1,h2⟩ := hs'
  obtain ⟨hq,hQ,_,_⟩ := hsc h1 h2
  let D := delta (W s m) (SlotPrice.C (W s m))
  let G (i : ℕ) := F s m i - center s m
  let β := FreezeFixed.beta (N s m) p R (W s m) n e
  have hd' (y : ℕ) (hy : 2^(bits s m/d) ≤ y) : ∑ u ∈ Finset.Icc 1 y, |D u| ≤ 9 * y :=
    MarginSieve.bound hw (by rw [W,← pow_mul,mul_comm]; exact
      (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans hy)

  have he (u v : ℕ) (hu : 0 < u) (hv : v ∈ Finset.Ioc (N s m/u) (2*N s m/u)) :
      |term G D β u v| ≤ ratio s * center s m * B * |D u| := by
    obtain ⟨hl,hu'⟩ := Finset.mem_Ioc.mp hv
    have hl' : 0 < v := (Nat.zero_le _).trans_lt hl
    have hv' := Finset.mem_Icc.mpr (show 1 ≤ v ∧ v ≤ 2*N s m from
      ⟨hl',hu'.trans (Nat.div_le_self _ _)⟩)
    have hG : |G (u*v)| ≤ ratio s * center s m := by
      refine hf _ (Finset.mem_Ioc.mpr ?_)
      rw [mul_comm]
      exact ⟨(Nat.div_lt_iff_lt_mul hu).mp hl,(Nat.le_div_iff_mul_le hu).mp hu'⟩
    rw [term,abs_mul,abs_mul,mul_right_comm (ratio s * center s m)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hG (abs_nonneg _))
      (MarginBeta.bounded hN hR hv' p (W s m) n e) (abs_nonneg _) (by positivity)
  have hu : 512*72*ratio s*B ≤ (bits s m:ℝ) := hb₀.le.trans (Nat.cast_le.mpr ht)
  refine (StairTriangle.price (N := N s m) rfl hk hq (by positivity) he hd').trans ?_
  have hQ' : (bits s m:ℝ)^2 ≤ (↑(2^q (bits s m):ℕ):ℝ) := by exact_mod_cast hQ
  apply (div_le_iff₀ (by positivity)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ' (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ center s m * bits s m by positivity)]

end BPSW.StairExchange
end

/- Adapted from BPSW.TwistTarget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistTarget

open DirichletCharacter Filter BPSW.TwistPrice BPSW.BoxDyadic

set_option maxHeartbeats 850000 in
noncomputable def height (b : ℕ) : ℝ := 2*((2:ℝ)^b)^2

set_option maxHeartbeats 850000 in
def Wide : Prop := ∀ D : ℕ, 1 ≤ D → ∀ᶠ b : ℕ in atTop,
  TwistZero.All (b^64) (radius D b) ((b:ℝ)^2) (height b)

set_option maxHeartbeats 850000 in
noncomputable def Strip (D b : ℕ) := {z : ℂ | |z.re-1| ≤ 2*width D b ∧ |z.im| ≤ height b}

set_option maxHeartbeats 850000 in
def Control (D b : ℕ) : Prop := ∀ z ∈ Strip D b,
  (TwistRegular.G z ≠ 0 ∧ ‖logDeriv TwistRegular.G z‖ ≤ (b:ℝ)^3 ∧
    ‖TwistRegular.Z z‖ ≤ (b:ℝ)^3) ∧
  ∀ (q : ℕ) [NeZero q], q ≤ b^64 → ∀ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive → χ ≠ 1 → LFunction χ z ≠ 0 ∧ ‖LFunction χ z‖ ≤ (b:ℝ)^2 ∧
      ‖logDeriv (LFunction χ) z‖ ≤ 2*(b:ℝ)

set_option maxHeartbeats 850000 in
def Band : Prop := ∀ s D : ℕ, 100 ≤ s → 1 ≤ D → ∀ᶠ m : ℕ in atTop,
  PageRoot.Good s m → Control D (bits s m)

set_option maxHeartbeats 850000 in
theorem band (h : Wide) : Band := by
  intro s D hs hD
  obtain ⟨ε,hε,hr⟩ := TwistPole.radius
  obtain ⟨η,C,hη,_,hc⟩ := TwistRegular.radius
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have ht := StairExchange.grows hs
  filter_upwards [ht.eventually (TwistReady.eventual hD (lt_min hε hη)),
    ht.eventually (h D hD),ht.eventually (eventually_ge_atTop n),PageWidth.eventual hs]
    with m hp hg hC hw
  intro hgood z hz
  let b := bits s m
  obtain ⟨hb,hl,hr',he,p⟩ := hp
  have hfree := TwistReady.free hD hgood hb hl hr' hw
  obtain ⟨hε',hη'⟩ := le_min_iff.mp he
  have hh : |z.re-1| ≤ 2*(scale D b/2000) := by
    rw [TwistPrice.scale,mul_div_cancel_left₀ _ (by norm_num : (2000:ℝ) ≠ 0)]
    exact hz.1
  obtain ⟨_,_,hi,hd,_⟩ := size hD hb hl
  constructor
  · have hu : 1 ≤ b^64 := by
      have : 0 < b := by omega
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    obtain ⟨hnz,hlog,hz'⟩ := TwistBoth.zeta p hg hr hε' hfree hu hc hη' hh hz.2
    have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
    have hcr : C ≤ (b:ℝ) := hn.le.trans (Nat.cast_le.mpr hC)
    have h₀ : (b:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    have h₁ : 2*(b:ℝ)^2 ≤ (b:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hbr (sq_nonneg (b:ℝ))]
    have h₂ : 2*(b:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    exact ⟨hnz,hlog.trans (max_le (by linarith) (by linarith)),hz'.trans
      (max_le (by linarith) (by linarith))⟩
  intro q hq hq' χ hχ hn'
  obtain ⟨h₁,h₂,h₃⟩ := TwistStrip.bound p hg hr hε' hfree hq' hχ hh hz.2 (Or.inl hn')
  exact ⟨h₁,h₂,h₃.trans hd⟩

end BPSW.TwistTarget
end

/- Adapted from BPSW.PerronRect in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronRect

open Complex Set

set_option maxHeartbeats 850000 in
noncomputable def vert (F : ℂ → ℂ) (c T : ℝ) :=
  ∫ u : ℝ in (-T)..T, F (c+u*I)

set_option maxHeartbeats 850000 in
noncomputable def hor (F : ℂ → ℂ) (a b t : ℝ) :=
  ∫ σ : ℝ in a..b, F (σ+t*I)

variable {a b T : ℝ} {F : ℂ → ℂ}

set_option maxHeartbeats 850000 in
theorem boundary (hab : a ≤ b) (ht : 0 ≤ T)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ T → DifferentiableAt ℂ F z) :
    hor F a b (-T) - hor F a b T + I * vert F b T - I * vert F a T = 0 := by
  let z : ℂ := a+(-T:ℝ)*I
  let w : ℂ := b+T*I
  have hz : z.re = a := by simp [z]
  have hw : w.re = b := by simp [w]
  have hz' : z.im = -T := by simp [z]
  have hw' : w.im = T := by simp [w]
  have he := integral_boundary_rect_eq_zero_of_differentiableOn F z w
  rw [hz,hw,hz',hw',uIcc_of_le hab,uIcc_of_le (neg_le_self ht)] at he
  refine he ?_
  intro x hx
  exact (hd x hx.1.1 hx.1.2 (abs_le.mpr hx.2)).differentiableWithinAt

set_option maxHeartbeats 850000 in
theorem difference (hab : a ≤ b) (ht : 0 ≤ T)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ T → DifferentiableAt ℂ F z) :
    ‖vert F b T - vert F a T‖ ≤ ‖hor F a b T‖ + ‖hor F a b (-T)‖ := by
  have he : I*(vert F b T - vert F a T) = hor F a b T - hor F a b (-T) := by
    linear_combination boundary hab ht hd
  calc
    _ = ‖I*(vert F b T - vert F a T)‖ := by rw [norm_mul,norm_I,one_mul]
    _ ≤ _ := by rw [he]; exact norm_sub_le _ _

end BPSW.PerronRect
end

/- Adapted from BPSW.PerronKernel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronKernel

open Complex MeasureTheory BPSW.PerronRect

set_option maxHeartbeats 850000 in
noncomputable def F (x : ℝ) (z : ℂ) := Complex.exp (z*x) / z
set_option maxHeartbeats 850000 in
noncomputable def D (x : ℝ) := dslope (fun z : ℂ => Complex.exp (z*x)) 0

variable {a b c t T : ℝ}

set_option maxHeartbeats 850000 in
theorem horiz (hab : a ≤ b) (ht : 0 < T) (he : |t| = T) (x : ℝ) :
    ‖hor (F x) a b t‖ ≤ (∫ σ in a..b, Real.exp (σ*x))/T := by
  have hh (σ : ℝ) : T ≤ ‖(σ:ℂ)+t*I‖ := by
    simpa [he] using abs_im_le_norm ((σ:ℂ)+t*I)
  have hc : Continuous (fun σ : ℝ => F x (σ+t*I)) := by
    unfold F
    have hnum : Continuous (fun σ : ℝ => Complex.exp ((((σ : ℂ) + t*I) * x))) := by fun_prop
    have hden : Continuous (fun σ : ℝ => (σ : ℂ) + t*I) := by fun_prop
    exact hnum.div hden (fun σ => norm_pos_iff.mp (ht.trans_le (hh σ)))
  unfold hor
  rw [← intervalIntegral.integral_div]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab (hc.norm.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_)
  intro σ _
  unfold F
  rw [norm_div,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.add_re,ofReal_re,ofReal_im,I_re,I_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht (hh σ)

set_option maxHeartbeats 850000 in
theorem vertical (hc : 0 < c) (ht : 0 ≤ T) (x : ℝ) :
    ‖vert (F x) c T‖ ≤ (Real.exp (c*x)/c)*(2*T) := by
  have he : |T - -T| = 2*T := by rw [sub_neg_eq_add,abs_of_nonneg (by positivity),two_mul]
  rw [← he]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u _
  have hh : c ≤ ‖(c:ℂ)+u*I‖ := by simpa using re_le_norm ((c:ℂ)+u*I)
  unfold F
  rw [norm_div,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.add_re,ofReal_re,ofReal_im,I_re,I_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc hh

set_option maxHeartbeats 850000 in
theorem regular (x : ℝ) {z : ℂ} (hz : z ≠ 0) : D x z = F x z - z⁻¹ := by
  rw [D,dslope_of_ne _ hz,slope_def_field,sub_zero,zero_mul,Complex.exp_zero,sub_div,one_div]
  rfl

set_option maxHeartbeats 850000 in
theorem diff (x : ℝ) : Differentiable ℂ (D x) := by
  apply differentiableOn_univ.mp
  apply (Complex.differentiableOn_dslope (Filter.univ_mem : (Set.univ : Set ℂ) ∈ nhds (0:ℂ))).mpr
  exact Differentiable.differentiableOn (by fun_prop)

end BPSW.PerronKernel
end

/- Adapted from BPSW.PerronSwap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronSwap

open Complex MeasureTheory BPSW.PerronRect BPSW.PerronKernel

set_option maxHeartbeats 850000 in
theorem swap (w : ℕ → ℂ) (l : ℕ → ℝ) (G : ℂ → ℂ) {c T : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ T)
    (hs : Summable (fun n => ‖w n‖ * Real.exp (c*l n)))
    (he : ∀ t : ℝ, HasSum (fun n => w n * F (l n) (c+t*I)) (G (c+t*I))) :
    HasSum (fun n => w n * vert (F (l n)) c T) (vert G c T) := by
  let f (n : ℕ) (u : ℝ) := w n * F (l n) ((c:ℂ)+u*I)
  have hn (u : ℝ) : 1 ≤ ‖(c:ℂ)+u*I‖ := hc.trans (by simpa using re_le_norm ((c:ℂ)+u*I))
  have hcnt (n : ℕ) : Continuous (f n) := by
    unfold f F
    have hcnum : Continuous (fun u : ℝ => Complex.exp ((((c : ℂ) + u*I) * l n))) := by fun_prop
    have hcden : Continuous (fun u : ℝ => (c : ℂ) + u*I) := by fun_prop
    exact continuous_const.mul (hcnum.div hcden
      (fun u => norm_pos_iff.mp (zero_lt_one.trans_le (hn u))))
  have hb (n : ℕ) (u : ℝ) : ‖f n u‖ ≤ ‖w n‖*Real.exp (c*l n) := by
    unfold f F
    rw [norm_mul,norm_div,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [Complex.mul_re,Complex.add_re,ofReal_re,ofReal_im,I_re,I_im,
      mul_zero,zero_mul,sub_zero,add_zero]
    exact div_le_self (Real.exp_pos _).le (hn u)
  have hT := neg_le_self ht
  let μ := volume.restrict (Set.Ioc (-T) T)
  have hi (n : ℕ) : Integrable (f n) μ :=
    ((hcnt n).intervalIntegrable (μ := volume) (-T) T).1
  have hsum : Summable fun n => ∫ u, ‖f n u‖ ∂μ := by
    refine (hs.mul_right |T - -T|).of_norm_bounded ?_
    intro n
    unfold μ
    rw [← intervalIntegral.integral_of_le hT]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hb n u
  have hh := hasSum_integral_of_summable_integral_norm hi hsum
  have hid : (fun u => ∑' n, f n u) = (fun u : ℝ => G (c+u*I)) :=
    funext fun u => (he u).tsum_eq
  rw [hid] at hh
  unfold vert
  rw [intervalIntegral.integral_of_le hT]
  refine hh.congr_fun ?_
  intro n
  unfold μ f
  rw [← intervalIntegral.integral_of_le hT,intervalIntegral.integral_const_mul]

end BPSW.PerronSwap
end

/- Adapted from BPSW.PerronDistance in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PerronDistance

set_option maxHeartbeats 650000 in
noncomputable def point (y : ℕ) : ℝ := (y:ℝ)+1/2

set_option maxHeartbeats 650000 in
private theorem point_pos (y : ℕ) : 0 < point y := by unfold point; positivity

set_option maxHeartbeats 650000 in
private theorem point_lt {n y : ℕ} (h : y < n) : point y < (n:ℝ) := by
  have hh : (↑(y+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show y+1 ≤ n from h)
  rw [Nat.cast_add, Nat.cast_one] at hh
  unfold point
  linarith only [hh]

set_option maxHeartbeats 650000 in
theorem log_pos_iff {n y : ℕ} (hn : 0 < n) :
    0 < Real.log (point y/(n:ℝ)) ↔ n ≤ y := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.log_pos_iff (div_pos (point_pos y) hnR).le, lt_div_iff₀ hnR, one_mul]
  constructor
  · intro h
    exact le_of_not_gt (fun h' => (point_lt h').not_gt h)
  · intro h
    have hh : (n:ℝ) ≤ y := by exact_mod_cast h
    unfold point
    linarith only [hh]

set_option maxHeartbeats 650000 in
theorem log_ne_zero {n y : ℕ} (hn : 0 < n) : Real.log (point y/(n:ℝ)) ≠ 0 := by
  rcases le_or_gt n y with h | h
  · exact ((log_pos_iff hn).mpr h).ne'
  · have hnR : (0:ℝ) < n := by exact_mod_cast hn
    exact (Real.log_neg (div_pos (point_pos y) hnR) ((div_lt_one hnR).mpr (point_lt h))).ne

set_option maxHeartbeats 650000 in
private theorem log_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1-a/b ≤ Real.log (b/a) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hh
  rw [Real.log_div hb.ne' ha.ne']
  linarith only [hh]

set_option maxHeartbeats 650000 in
private theorem log_flip {y n : ℝ} (hy : 0 < y) (hn : 0 < n) :
    Real.log (n/y) = -Real.log (y/n) := by
  rw [Real.log_div hn.ne' hy.ne', Real.log_div hy.ne' hn.ne', neg_sub]

set_option maxHeartbeats 650000 in
theorem near {y n : ℝ} (hy : 0 < y) (hn : 0 < n) (hhi : n ≤ 2*y) :
    |y-n|/(2*y) ≤ |Real.log (y/n)| := by
  rcases le_total n y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ ≤ (y-n)/y := div_le_div_of_nonneg_left (sub_nonneg.mpr h) hy (by linarith only [hy])
      _ = 1-n/y := by rw [sub_div, div_self hy.ne']
      _ ≤ Real.log (y/n) := log_lower hn hy
      _ ≤ _ := le_abs_self _
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    calc
      _ ≤ (n-y)/n := div_le_div_of_nonneg_left (sub_nonneg.mpr h) hn hhi
      _ = 1-y/n := by rw [sub_div, div_self hn.ne']
      _ ≤ Real.log (n/y) := log_lower hy hn
      _ = -Real.log (y/n) := log_flip hy hn
      _ ≤ _ := neg_le_abs _

set_option maxHeartbeats 650000 in
theorem far {y n : ℝ} (hy : 0 < y) (hn : 0 < n) (hfar : n < y/2 ∨ 2*y < n) :
    1/2 ≤ |Real.log (y/n)| := by
  rcases hfar with h | h
  · have hh : n/y ≤ 1/2 := (div_le_iff₀ hy).mpr (by linarith only [h])
    calc
      _ ≤ 1-n/y := by linarith only [hh]
      _ ≤ Real.log (y/n) := log_lower hn hy
      _ ≤ _ := le_abs_self _
  · have hh : y/n ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith only [h])
    calc
      _ ≤ 1-y/n := by linarith only [hh]
      _ ≤ Real.log (n/y) := log_lower hy hn
      _ = -Real.log (y/n) := log_flip hy hn
      _ ≤ _ := neg_le_abs _

end BPSW.PerronDistance
end

/- Adapted from BPSW.PerronRight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronRight

open Complex BPSW.PerronRect BPSW.PerronKernel BPSW.PerronDistance

set_option maxHeartbeats 850000 in
noncomputable def mass (w : ℕ → ℂ) (c : ℝ) (n : ℕ) :=
  ‖w n‖ * Real.exp (-c*Real.log n)

set_option maxHeartbeats 850000 in
noncomputable def line (B : ℂ → ℂ) (y : ℕ) (z : ℂ) := B z * F (Real.log (point y)) z

set_option maxHeartbeats 850000 in
noncomputable def lag (y n : ℕ) := Real.log (point y) - Real.log n

set_option maxHeartbeats 850000 in
noncomputable def cost (c T : ℝ) (y n : ℕ) :=
  vert (F (lag y n)) c T - (if n ≤ y then (2:ℂ)*↑Real.pi else 0)

set_option maxHeartbeats 850000 in
structure Input (w : ℕ → ℂ) (B : ℂ → ℂ) (c : ℝ) : Prop where
  zero : w 0 = 0
  absolute : Summable (mass w c)
  eqn : ∀ t : ℝ, let z : ℂ := c+t*I
    HasSum (fun n => w n * Complex.exp (-z * ↑(Real.log n))) (B z)

variable {w : ℕ → ℂ} {B : ℂ → ℂ} {c T : ℝ}

set_option maxHeartbeats 850000 in
theorem series (h : Input w B c) (hc : 1 ≤ c) (ht : 0 ≤ T) (y : ℕ) :
    HasSum (fun n => w n * vert (F (lag y n)) c T) (vert (line B y) c T) := by
  refine PerronSwap.swap w (lag y) _ hc ht ?_ ?_
  · refine (h.absolute.mul_left (Real.exp (c*Real.log (point y)))).congr ?_
    intro n
    unfold mass lag
    rw [mul_sub,sub_eq_add_neg,Real.exp_add,neg_mul]
    ring
  intro t
  let z : ℂ := c+t*I
  refine ((h.eqn t).mul_right (F (Real.log (point y)) z)).congr_fun ?_
  intro n
  symm
  change w n * Complex.exp (-z * ↑(Real.log n)) * F _ z = w n * F _ z
  unfold F lag
  rw [Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,neg_mul]
  ring

set_option maxHeartbeats 850000 in
theorem error (h : Input w B c) (hc : 1 ≤ c) (ht : 0 ≤ T) (y : ℕ) :
    HasSum (fun n => w n * cost c T y n)
      (vert (line B y) c T - (∑ n ∈ Finset.Icc 1 y, w n) * ((2:ℂ)*↑Real.pi)) := by
  have he : HasSum (fun n => w n * (if n ≤ y then (2:ℂ)*↑Real.pi else 0))
      ((∑ n ∈ Finset.Icc 1 y, w n) * ((2:ℂ)*↑Real.pi)) := by
    rw [Finset.sum_mul]
    have ha := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.Icc 1 y)
      (f := fun n => w n * (if n ≤ y then (2:ℂ)*↑Real.pi else 0))
    have hh : ∀ n ∉ Finset.Icc 1 y, w n * (if n ≤ y then (2:ℂ)*↑Real.pi else 0) = 0 := by
      intro n hn
      by_cases hz : n = 0
      · simp [hz,h.zero]
      have hny : ¬n ≤ y := fun hle => hn (Finset.mem_Icc.mpr ⟨by omega,hle⟩)
      simp [hny]
    have hf := ha hh
    convert hf using 1
    exact Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_Icc.mp hn).2]
  simpa only [cost,mul_sub] using (series h hc ht y).sub he

end BPSW.PerronRight
end

/- Adapted from BPSW.PerronMove in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronMove

open Complex BPSW.PerronRight BPSW.PerronDistance BPSW.PerronRect BPSW.PerronKernel

set_option maxHeartbeats 850000 in
def Box (B : ℂ → ℂ) (a c T M : ℝ) : Prop :=
  ∀ z : ℂ, a ≤ z.re → z.re ≤ c → |z.im| ≤ T →
    DifferentiableAt ℂ B z ∧ ‖B z‖ ≤ M

set_option maxHeartbeats 850000 in
theorem bound {a c T M L R : ℝ} {B : ℂ → ℂ} {y : ℕ}
    (h : Box B a c T M) (ha : 1/2 ≤ a) (hc : a ≤ c) (hw : c-a ≤ 1) (ht : 0 < T)
    (hm : 0 ≤ M) (hy : 1 ≤ point y) (hl : Real.exp (a*Real.log (point y)) ≤ L)
    (hr : Real.exp (c*Real.log (point y)) ≤ R) :
    ‖vert (line B y) c T‖ ≤ 2*(M*R/T) + (M*L*2)*(2*T) := by
  have hd (z : ℂ) (hz : a ≤ z.re) (hz' : z.re ≤ c) (hi : |z.im| ≤ T) :
      DifferentiableAt ℂ (line B y) z := by
    have hn : z ≠ 0 := by intro he; rw [he,zero_re] at hz; linarith
    exact (h z hz hz' hi).1.mul (DifferentiableAt.div (by fun_prop) (by fun_prop) hn)
  have he (z : ℂ) (hz : a ≤ z.re) (hz' : z.re ≤ c) (hi : |z.im| ≤ T) :
      ‖line B y z‖ ≤ M*Real.exp (z.re*Real.log (point y))/‖z‖ := by
    unfold line F
    rw [norm_mul,norm_div,norm_exp,Complex.mul_re,ofReal_im,ofReal_re,mul_zero,
      sub_zero,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h z hz hz' hi).2 (Real.exp_pos _).le) (norm_nonneg _)
  have hR := (Real.exp_pos _).le.trans hr
  have hL := (Real.exp_pos _).le.trans hl
  have hh (t : ℝ) (heq : |t| = T) : ‖hor (line B y) a c t‖ ≤ M*R/T := by
    unfold hor
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M*R/T) ?_).trans ?_
    · intro σ hσ
      rw [Set.uIoc_of_le hc] at hσ
      have hh := he ((σ:ℂ)+t*I) (by simpa using hσ.1.le) (by simpa using hσ.2)
        (by simpa using heq.le)
      rw [show ((σ:ℂ)+t*I).re = σ by simp] at hh
      refine hh.trans (div_le_div₀ (by positivity) ?_ ht ?_)
      · exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hσ.2 (Real.log_nonneg hy))).trans hr) hm
      · simpa [heq] using abs_im_le_norm ((σ:ℂ)+t*I)
    · rw [abs_of_nonneg (sub_nonneg.mpr hc)]
      exact mul_le_of_le_one_right (by positivity) hw
  have hv : ‖vert (line B y) a T‖ ≤ (M*L*2)*(2*T) := by
    rw [show 2*T = |T - -T| by rw [sub_neg_eq_add,abs_of_nonneg (by positivity),two_mul]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    rw [Set.uIoc_of_le (neg_le_self ht.le)] at ht'
    have hh := he ((a:ℂ)+t*I) (by simp) (by simpa using hc)
      (by simpa using abs_le.mpr ⟨ht'.1.le,ht'.2⟩)
    rw [show ((a:ℂ)+t*I).re = a by simp] at hh
    refine hh.trans ((div_le_div₀ (by positivity : 0 ≤ M*L)
      (mul_le_mul_of_nonneg_left hl hm) (by norm_num : (0:ℝ) < 1/2) ?_).trans_eq (by ring))
    exact ha.trans (by simpa using re_le_norm ((a:ℂ)+t*I))
  have hs := difference hc ht.le hd
  have hu := norm_add_le (vert (line B y) c T - vert (line B y) a T) (vert (line B y) a T)
  rw [sub_add_cancel] at hu
  linarith only [hs,hv,hu,hh T (abs_of_pos ht),hh (-T) (by rw [abs_neg,abs_of_pos ht])]

end BPSW.PerronMove
end

/- Adapted from BPSW.BalanceStrip in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.BalanceStrip

open DirichletCharacter BPSW.TwistRegular BPSW.TwistTarget
variable {b D q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {A : ℂ → ℂ} {z : ℂ}

set_option maxHeartbeats 850000 in
noncomputable def series (χ : DirichletCharacter ℂ q) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  if χ = 1 then -logDeriv G z - A z * Z z - dslope A 1 z
  else -logDeriv (LFunction χ) z - A z * LFunction χ z

set_option maxHeartbeats 850000 in
structure Poly (D b : ℕ) (χ : DirichletCharacter ℂ q) (A : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ A
  one : χ = 1 → A 1 = 1
  norm : ∀ z : ℂ, |z.re-1| ≤ 2*TwistPrice.width D b → ‖A z‖ ≤ (b:ℝ)
  slope : ∀ z : ℂ, |z.re-1| ≤ 2*TwistPrice.width D b → ‖dslope A 1 z‖ ≤ (b:ℝ)

set_option maxHeartbeats 850000 in
theorem right (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (hz : 1 < z.re) :
    series χ A z = -logDeriv (LFunction χ) z - A z * LFunction χ z := by
  by_cases he : χ = 1
  · have hn : z ≠ 1 := fun h => by simp [h] at hz
    rw [series,if_pos he,TwistZero.principal hχ he,
      logDeriv_G hn (riemannZeta_ne_zero_of_one_lt_re hz),Z_apply hn,dslope_of_ne _ hn,
      slope_def_field,hA.one he,div_eq_mul_inv]
    ring
  rw [series,if_neg he]

set_option maxHeartbeats 850000 in
private theorem diff_log {F : ℂ → ℂ} (h : Differentiable ℂ F) (hn : F z ≠ 0) :
    DifferentiableAt ℂ (logDeriv F) z := by
  have hd := differentiableOn_univ.mp (h.differentiableOn.deriv isOpen_univ)
  exact (hd z).div (h z) hn

set_option maxHeartbeats 850000 in
theorem bound (hb : 2 ≤ b) (h : Control D b) (hq : q ≤ b^64)
    (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (hz : z ∈ Strip D b) :
    DifferentiableAt ℂ (series χ A) z ∧ ‖series χ A z‖ ≤ 3*(b:ℝ)^4 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (1:ℝ) ≤ b := by linarith
  have h₁ : (b:ℝ) ≤ (b:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb₁ (by decide : 1 ≤ 4)
  have h₃ : (b:ℝ)^3 ≤ (b:ℝ)^4 := pow_le_pow_right₀ hb₁ (by decide)
  unfold series
  by_cases he : χ = 1
  · obtain ⟨hne,hlog,hZ⟩ := (h z hz).1
    have hd : Differentiable ℂ (dslope A 1) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (Filter.univ_mem : (Set.univ : Set ℂ) ∈ nhds (1:ℂ))).mpr
        hA.diff.differentiableOn)
    simp only [if_pos he]
    refine ⟨(((diff_log (differentiable_LFunctionTrivChar₁ 1) hne).neg).sub
      ((hA.diff z).mul (differentiable_Z z))).sub (hd z),?_⟩
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (hA.slope z hz.1)).trans ?_)
    rw [norm_neg,norm_mul]
    have hmul := mul_le_mul (hA.norm z hz.1) hZ (norm_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [hlog,hmul,h₁,h₃]
  obtain ⟨hne,hL,hlog⟩ := (h z hz).2 q hq χ hχ he
  have hd := differentiable_LFunction he
  simp only [if_neg he]
  refine ⟨(diff_log hd hne).neg.sub ((hA.diff z).mul (hd z)),?_⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_mul]
  have hmul := mul_le_mul (hA.norm z hz.1) hL (norm_nonneg _) (Nat.cast_nonneg _)
  nlinarith only [hlog,hmul,h₁,h₃]

set_option maxHeartbeats 850000 in
theorem box {t : ℝ} (hb : 2 ≤ b) (h : Control D b) (hq : q ≤ b^64)
    (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (ht : (b:ℝ)^300 + |t| ≤ height b) :
    PerronMove.Box (fun z => series χ A (z-t*Complex.I)) (1-TwistPrice.width D b)
      (1+1/(b:ℝ)) ((b:ℝ)^300) (3*(b:ℝ)^4) := by
  intro z hl hu hi
  have hz : z-t*Complex.I ∈ Strip D b := by
    have hw₀ : 0 ≤ TwistPrice.width D b := (by positivity : 0 ≤ 1/(b:ℝ)).trans hw
    constructor
    · simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_zero,zero_mul,sub_zero]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_one,zero_mul,add_zero]
    exact (abs_sub _ _).trans ((add_le_add hi le_rfl).trans ht)
  obtain ⟨hd,hb'⟩ := bound hb h hq hχ hA hz
  exact ⟨hd.comp z (differentiableAt_id.sub_const _),hb'⟩

end BPSW.BalanceStrip
end

/- Adapted from BPSW.BalanceMass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.BalanceMass

open scoped ArithmeticFunction
open Filter DirichletCharacter BPSW.SieveZero BPSW.BalanceWave BPSW.BalanceStrip

variable {b D : ℕ} {g : ℕ → ℝ} {A : ℂ → ℂ}

set_option maxHeartbeats 850000 in
def Radius (b : ℕ) : Prop :=
  let z := center (1/(b:ℝ))
  ‖riemannZeta z‖ ≤ 2*(b:ℝ) ∧ -(logDeriv riemannZeta z).re ≤ 2*(b:ℝ)

set_option maxHeartbeats 850000 in
theorem eventual : ∀ᶠ b : ℕ in atTop, Radius b := by
  obtain ⟨ε,hε,h⟩ := SievePole.radius
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop N] with b hb
  have hc := hN.trans_le (Nat.cast_le.mpr hb)
  have hb' : (0:ℝ) < b := (by positivity : 0 < 1/ε).trans hc
  have ht : 1/(b:ℝ) < ε := by
    rw [div_lt_iff₀ hb',mul_comm]
    exact (div_lt_iff₀ hε).mp hc
  obtain ⟨h₁,h₂⟩ := h _ (by positivity) ht
  unfold score at h₂
  rw [one_div,inv_mul_le_iff₀ hb'] at h₁
  rw [one_div,le_inv_mul_iff₀ hb'] at h₂
  unfold Radius
  simp only [one_div]
  constructor <;> linarith

set_option maxHeartbeats 850000 in
theorem at_center (hb : 2 ≤ b) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (hA : Poly D b (1 : DirichletCharacter ℂ 1) A) :
    ‖A (center (1/(b:ℝ)))‖ ≤ 2 := by
  let z := center (1/(b:ℝ))
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hz : z-1 = (↑(1/(b:ℝ)):ℂ) := by simp [z,center]
  have ha : |z.re-1| ≤ 2*TwistPrice.width D b := by
    simp only [z,center,Complex.add_re,Complex.one_re,Complex.ofReal_re,add_sub_cancel_left,
      abs_of_pos (by positivity : 0 < 1/(b:ℝ))]
    linarith [show 0 < 1/(b:ℝ) by positivity]
  have ht := hA.slope z ha
  have hne : z ≠ 1 := fun h => by
    rw [h,sub_self] at hz
    exact (Complex.ofReal_ne_zero.mpr (by positivity : 1/(b:ℝ) ≠ 0)) hz.symm
  rw [dslope_of_ne _ hne,slope_def_field,hA.one rfl,norm_div,hz,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),
    mul_one_div_cancel hp.ne'] at ht
  have hl := norm_add_le (A z - 1) 1
  rw [sub_add_cancel,norm_one] at hl
  change ‖A z‖ ≤ 2
  linarith

set_option maxHeartbeats 850000 in
noncomputable def adm (b : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (Λ n + g n) * Real.exp (-(1+1/(b:ℝ))*Real.log n)

set_option maxHeartbeats 850000 in
def Expands {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (g : ℕ → ℝ) (A : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 1 < z.re → HasSum (fun n => (g n:ℂ)*wave χ z n) (A z * LFunction χ z)

set_option maxHeartbeats 850000 in
theorem major (hb : 2 ≤ b) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (hr : Radius b) (hA : Poly D b (1 : DirichletCharacter ℂ 1) A)
    (he : Expands (1 : DirichletCharacter ℂ 1) g A) :
    ∃ R : ℝ, HasSum (adm b g) R ∧ R ≤ 6*(b:ℝ) := by
  let z := center (1/(b:ℝ))
  have hz : 1 < z.re := by simp [z,center]; omega
  have h := (mangoldt (1 : DirichletCharacter ℂ 1) hz).add (he z hz)
  rw [LFunction_modOne_eq] at h
  refine ⟨_,(Complex.hasSum_re h).congr_fun ?_,?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [hn,adm,wave]
    have hχ : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      rw [Subsingleton.eq_one (n : ZMod 1),map_one]
    have hz' : z = (↑(1+1/(b:ℝ)):ℂ) := by simp [z,center]
    simp only [adm,wave,if_neg hn,hχ,one_mul,hz',← Complex.ofReal_neg,← Complex.ofReal_mul,
      ← Complex.ofReal_exp,← Complex.ofReal_add,Complex.ofReal_re,add_mul]
  · rw [Complex.add_re,Complex.neg_re]
    have ht := (Complex.re_le_norm (A z * riemannZeta z))
    rw [norm_mul] at ht
    have hh := ht.trans (mul_le_mul (at_center hb hw hA) hr.1 (norm_nonneg _) (by norm_num))
    exact (add_le_add hr.2 hh).trans_eq (by ring)

end BPSW.BalanceMass
end

/- Adapted from BPSW.PerronExp in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PerronExp

set_option maxHeartbeats 850000 in
private theorem integral_eq {a b x : ℝ} (hx : x ≠ 0) :
    (∫ σ in a..b, Real.exp (σ*x)) = (Real.exp (b*x) - Real.exp (a*x))/x := by
  rw [intervalIntegral.integral_comp_mul_right Real.exp hx, integral_exp, smul_eq_mul, div_eq_inv_mul]

set_option maxHeartbeats 850000 in
theorem positive {a b x : ℝ} (hx : 0 < x) :
    (∫ σ in a..b, Real.exp (σ*x)) ≤ Real.exp (b*x)/x := by
  rw [integral_eq hx.ne']
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hx.le

set_option maxHeartbeats 850000 in
theorem negative {a b x : ℝ} (hx : x < 0) :
    (∫ σ in a..b, Real.exp (σ*x)) ≤ Real.exp (a*x)/|x| := by
  rw [integral_eq hx.ne, abs_of_neg hx]
  have he : (Real.exp (b*x) - Real.exp (a*x))/x = (Real.exp (a*x) - Real.exp (b*x))/(-x) := by
    rw [div_neg, ← neg_div, neg_sub]
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (neg_nonneg.mpr hx.le)

set_option maxHeartbeats 850000 in
theorem remote {c T x : ℝ} (hc : 0 < c) (hT : 2*c ≤ T) (hx : x < 0) :
    Real.exp ((2*T)*x) ≤ Real.exp (c*x)/(T*|x|) := by
  have hT₀ : 0 < T := by linarith only [hc, hT]
  have hx₀ : 0 < |x| := abs_pos.mpr hx.ne
  have hh : T*|x| ≤ Real.exp ((c-2*T)*x) := calc
    _ ≤ (2*T-c)*|x| := mul_le_mul_of_nonneg_right (by linarith only [hc, hT]) hx₀.le
    _ = (c-2*T)*x := by rw [abs_of_neg hx]; ring
    _ ≤ _ := by linarith only [Real.add_one_le_exp ((c-2*T)*x)]
  apply (le_div_iff₀ (mul_pos hT₀ hx₀)).mpr
  calc
    _ ≤ Real.exp ((2*T)*x)*Real.exp ((c-2*T)*x) := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end BPSW.PerronExp
end

/- Adapted from BPSW.PerronMirror in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronMirror

open Complex MeasureTheory BPSW.PerronRect BPSW.PerronKernel
variable {c t x T : ℝ}

set_option maxHeartbeats 850000 in
theorem split (hc : 0 < c) (x T : ℝ) :
    vert (D x) c T = vert (F x) c T - vert (fun z => z⁻¹) c T := by
  have hn (u : ℝ) : (c:ℂ)+u*I ≠ 0 := by
    intro he
    exact hc.ne' (by simpa using congrArg Complex.re he)
  have hc' : Continuous (fun u : ℝ => F x (c+u*I)) := by
    unfold F
    have hnum : Continuous (fun u : ℝ => Complex.exp ((((c : ℂ) + u*I) * x))) := by fun_prop
    have hden : Continuous (fun u : ℝ => (c : ℂ) + u*I) := by fun_prop
    exact hnum.div hden hn
  have hi : Continuous (fun u : ℝ => ((c:ℂ)+u*I)⁻¹) := Continuous.inv₀ (by fun_prop) hn
  unfold vert
  rw [← intervalIntegral.integral_sub (hc'.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun u _ => regular x (hn u)

set_option maxHeartbeats 850000 in
theorem reflect (hc : 0 < c) (x T : ℝ) :
    vert (D x) (-c) T = -vert (D (-x)) c T := by
  have he (u : ℝ) : D x ((↑(-c):ℂ)+u*I) = -D (-x) ((c:ℂ)+ ↑(-u)*I) := by
    let z := (c:ℂ)+ ↑(-u)*I
    have hz : z ≠ 0 := by
      intro hi
      exact hc.ne' (by simpa [z] using congrArg Complex.re hi)
    have h : (↑(-c):ℂ)+u*I = -z := by unfold z; push_cast; ring
    rw [h,regular _ (neg_ne_zero.mpr hz),regular _ hz]
    unfold F
    rw [Complex.ofReal_neg,neg_mul,mul_neg,div_neg,inv_neg]
    ring
  unfold vert
  simp_rw [he]
  rw [intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_neg (fun u : ℝ => D (-x) ((c:ℂ)+u*I))
    (a := -T) (b := T)
  rw [neg_neg] at h
  exact congrArg Neg.neg h

set_option maxHeartbeats 850000 in
theorem top (hc : 0 < c) (ht : 0 < T) (he : |t| = T) (hx : 0 < x) :
    ‖hor (D x) (-c) c t‖ ≤ Real.exp (c*x)/(T*x) + 2*c/T := by
  have hn (σ : ℝ) : (σ:ℂ)+t*I ≠ 0 := by
    intro hz
    have : t = 0 := by simpa using congrArg Complex.im hz
    rw [this,abs_zero] at he
    exact ht.ne he
  have hf (w : ℝ) : Continuous (fun σ : ℝ => F w (σ+t*I)) := by
    unfold F
    have hnum : Continuous (fun σ : ℝ => Complex.exp ((((σ : ℂ) + t*I) * w))) := by fun_prop
    have hden : Continuous (fun σ : ℝ => (σ : ℂ) + t*I) := by fun_prop
    exact hnum.div hden hn
  have hid : hor (D x) (-c) c t = hor (F x) (-c) c t - hor (F 0) (-c) c t := by
    unfold hor
    rw [← intervalIntegral.integral_sub ((hf x).intervalIntegrable _ _) ((hf 0).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp [regular _ (hn σ),F]
  rw [hid]
  have hab : -c ≤ c := by linarith
  refine (norm_sub_le _ _).trans (add_le_add ((horiz hab ht he x).trans ?_)
    ((horiz hab ht he 0).trans_eq ?_))
  · exact (div_le_div_of_nonneg_right (PerronExp.positive hx) ht.le).trans_eq (by ring)
  · simp
    ring

end BPSW.PerronMirror
end

/- Adapted from BPSW.PerronOrigin in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open MeasureTheory

namespace BPSW.PerronOrigin

set_option maxHeartbeats 850000 in
private theorem arctan_le {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hden : Continuous (fun t : ℝ => 1+t^2) := continuous_const.add (continuous_id.pow 2)
  have hc : Continuous (fun t : ℝ => (1+t^2)⁻¹) :=
    hden.inv₀ (fun t => (show 0 < 1+t^2 by positivity).ne')
  have he := intervalIntegral.integral_mono_on hx (hc.intervalIntegrable (μ := volume) 0 x) intervalIntegrable_const
    (fun t _ => inv_le_one_of_one_le₀ (by linarith only [sq_nonneg t]))
  rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at he
  exact he

set_option maxHeartbeats 850000 in
theorem integral_eq {c T : ℝ} (hc : 0 < c) :
    (∫ u : ℝ in (-T)..T, ((c:ℂ)+(u:ℂ)*Complex.I)⁻¹) =
      (↑(2*Real.arctan (T/c)):ℂ) := by
  let f (u : ℝ) : ℂ := ((c:ℂ)+(u:ℂ)*Complex.I)⁻¹
  have hre (u : ℝ) : ((c:ℂ)+(u:ℂ)*Complex.I).re = c := by simp [Complex.mul_re]
  have him (u : ℝ) : ((c:ℂ)+(u:ℂ)*Complex.I).im = u := by simp [Complex.mul_im]
  have hden : Continuous (fun u : ℝ => (c:ℂ)+(u:ℂ)*Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hf : Continuous f := hden.inv₀
    (fun u hu => hc.ne' (by simpa only [hre, Complex.zero_re] using congrArg Complex.re hu))
  have hi := hf.intervalIntegrable (μ := volume) (-T) T
  have hRe (u : ℝ) : (f u).re = c / (c^2+u^2) := by
    unfold f
    rw [Complex.inv_re, Complex.normSq_apply, hre, him, pow_two, pow_two]
  let g (u : ℝ) : ℝ := -u/(c^2+u^2)
  have hIm (u : ℝ) : (f u).im = g u := by
    unfold f g
    rw [Complex.inv_im, Complex.normSq_apply, hre, him, pow_two, pow_two]
  change (∫ u : ℝ in (-T)..T, f u) = (↑(2*Real.arctan (T/c)):ℂ)
  apply Complex.ext
  · have hReInt := intervalIntegral.intervalIntegral_re hi
    change (∫ u : ℝ in (-T)..T, (f u).re) = (∫ u : ℝ in (-T)..T, f u).re at hReInt
    rw [← hReInt, Complex.ofReal_re]
    simp_rw [hRe]
    rw [integral_div_sq_add_sq, neg_div, Real.arctan_neg, sub_neg_eq_add]
    ring
  · have hImInt := intervalIntegral.intervalIntegral_im hi
    change (∫ u : ℝ in (-T)..T, (f u).im) = (∫ u : ℝ in (-T)..T, f u).im at hImInt
    rw [← hImInt, Complex.ofReal_im]
    simp_rw [hIm]
    have hOdd (u : ℝ) : g (-u) = -g u := by
      unfold g
      rw [neg_neg, neg_sq, neg_div, neg_neg]
    have hs : (∫ u : ℝ in (-T)..T, g (-u)) = ∫ u : ℝ in (-T)..T, g u := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -T) (b := T) g
    simp_rw [hOdd, intervalIntegral.integral_neg] at hs
    linarith only [hs]

set_option maxHeartbeats 850000 in
theorem bound {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖(∫ u : ℝ in (-T)..T, ((c:ℂ)+(u:ℂ)*Complex.I)⁻¹) - (Real.pi:ℂ)‖ ≤ 2*c/T := by
  rw [integral_eq hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have ht := Real.arctan_inv_of_pos (div_pos hc hT)
  rw [inv_div] at ht
  rw [ht, show 2*(Real.pi/2 - Real.arctan (c/T))-Real.pi = -(2*Real.arctan (c/T)) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (div_nonneg hc.le hT.le)))]
  exact (mul_le_mul_of_nonneg_left (arctan_le (div_nonneg hc.le hT.le)) (by norm_num)).trans_eq
    (by rw [mul_div_assoc])

end BPSW.PerronOrigin
end

/- Adapted from BPSW.PerronSharp in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronSharp

open Complex MeasureTheory BPSW.PerronRect BPSW.PerronKernel
variable {c T x : ℝ}

set_option maxHeartbeats 850000 in
theorem negative (hc : 0 < c) (hT : 2*c ≤ T) (hx : x < 0) :
    ‖vert (F x) c T‖ ≤ 3*(Real.exp (c*x)/(T*|x|)) := by
  have ht : 0 < T := by linarith
  have hab : c ≤ 2*T := by linarith
  have hd : ∀ z : ℂ, c ≤ z.re → z.re ≤ 2*T → |z.im| ≤ T → DifferentiableAt ℂ (F x) z := by
    intro z hz _ _
    have hn : z ≠ 0 := by intro h; rw [h,Complex.zero_re] at hz; linarith
    unfold F
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hn
  have hh (t : ℝ) (he : |t| = T) :
      ‖hor (F x) c (2*T) t‖ ≤ Real.exp (c*x)/(T*|x|) :=
    (horiz hab ht he x).trans ((div_le_div_of_nonneg_right
      (PerronExp.negative hx) ht.le).trans_eq (by ring))
  have hv : ‖vert (F x) (2*T) T‖ ≤ Real.exp (c*x)/(T*|x|) := by
    refine (vertical (by positivity) ht.le x).trans ?_
    rw [div_mul_cancel₀ _ (by positivity)]
    exact PerronExp.remote hc hT hx
  have hd' := difference hab ht.le hd
  have hn := norm_sub_le (vert (F x) (2*T) T) (vert (F x) (2*T) T - vert (F x) c T)
  rw [sub_sub_cancel] at hn
  linarith only [hn,hv,hd',hh T (abs_of_pos ht),hh (-T) (by rw [abs_neg,abs_of_pos ht])]

set_option maxHeartbeats 850000 in
theorem positive (hc : 0 < c) (hT : 2*c ≤ T) (hx : 0 < x) :
    ‖vert (F x) c T - 2*↑Real.pi‖ ≤ 13*(Real.exp (c*x)/(T*x)) := by
  have ht : 0 < T := by linarith
  let E := Real.exp (c*x)/(T*x)
  have he : c/T ≤ E := by
    unfold E
    rw [div_le_div_iff₀ ht (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*x)) ht.le,ht]
  have hn : ‖vert (F (-x)) c T‖ ≤ 3*E := by
    have hh := negative hc hT (neg_lt_zero.mpr hx)
    rw [abs_neg,abs_of_pos hx] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)) (by norm_num))
    nlinarith
  have hu := difference (F := D x) (neg_le_self hc.le) ht.le
    (fun z _ _ _ => diff x z)
  rw [PerronMirror.reflect hc,PerronMirror.split hc,PerronMirror.split hc] at hu
  let J := vert (fun z => z⁻¹) c T
  have h0 : ‖J-(Real.pi:ℂ)‖ ≤ 2*c/T := PerronOrigin.bound hc ht
  have hs : ‖vert (F x) c T - J - -(vert (F (-x)) c T - J)‖ ≤ 6*E := by
    refine hu.trans ?_
    have h₁ := PerronMirror.top hc ht (abs_of_pos ht) hx
    have h₂ := PerronMirror.top hc ht (show |-T| = T by rw [abs_neg,abs_of_pos ht]) hx
    rw [mul_div_assoc 2 c T] at h₁ h₂
    unfold E at *
    linarith only [h₁,h₂,he]
  have hst := norm_sub_le (vert (F x) c T - J - -(vert (F (-x)) c T - J))
    (vert (F (-x)) c T)
  have ht' := norm_add_le (vert (F x) c T - J - -(vert (F (-x)) c T - J) -
    vert (F (-x)) c T) ((J-↑Real.pi)+(J-↑Real.pi))
  rw [show (vert (F x) c T - J - -(vert (F (-x)) c T - J) - vert (F (-x)) c T)
    + ((J-↑Real.pi)+(J-↑Real.pi)) = vert (F x) c T - 2*↑Real.pi by ring] at ht'
  rw [mul_div_assoc 2 c T] at h0
  change _ ≤ 13*E
  linarith only [ht',hst,hn,hs,h0,he,norm_add_le (J-↑Real.pi) (J-↑Real.pi)]

set_option maxHeartbeats 850000 in
theorem bound (hc : 0 < c) (hT : 2*c ≤ T) (hx : x ≠ 0) :
    ‖vert (F x) c T - (if 0 < x then (2:ℂ)*↑Real.pi else 0)‖ ≤
      13*(Real.exp (c*x)/(T*|x|)) := by
  rcases hx.lt_or_gt with h | h
  · rw [if_neg h.not_gt,sub_zero]
    have ht : 0 < T := by linarith
    exact (negative hc hT h).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · rw [if_pos h,abs_of_pos h]
    exact positive hc hT h

end BPSW.PerronSharp
end

/- Adapted from BPSW.PerronCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronCost

open BPSW.PerronRight BPSW.PerronDistance BPSW.PerronRect BPSW.PerronKernel
variable {c T : ℝ} {y n : ℕ}

set_option maxHeartbeats 850000 in
theorem sharp (hc : 1 ≤ c) (ht : 2*c ≤ T) (hn : 0 < n) :
    ‖cost c T y n‖ ≤ 13*(Real.exp (c*lag y n)/(T*|lag y n|)) := by
  have he : lag y n = Real.log (point y/(n:ℝ)) := by
    rw [Real.log_div (by unfold point; positivity) (by positivity)]
    rfl
  have hi : 0 < lag y n ↔ n ≤ y := by rw [he,log_pos_iff hn]
  unfold cost
  simp only [← hi]
  exact PerronSharp.bound (by linarith) ht (he.symm ▸ log_ne_zero hn)

set_option maxHeartbeats 850000 in
theorem away (hc : 1 ≤ c) (ht : 2*c ≤ T) (hn : 0 < n)
    (hfar : (n:ℝ) < point y/2 ∨ 2*point y < n) (w : ℕ → ℂ) :
    ‖w n * cost c T y n‖ ≤ (26*Real.exp (c*Real.log (point y))/T) * mass w c n := by
  have hp : 0 < T := by linarith
  have hy : 0 < point y := by unfold point; positivity
  have hl := far hy (Nat.cast_pos.mpr hn) hfar
  rw [Real.log_div hy.ne' (by positivity)] at hl
  rw [norm_mul]
  have hw := (sharp (y := y) hc ht hn).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
      (by positivity : 0 < T*(1/2)) (mul_le_mul_of_nonneg_left hl hp.le)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq ?_
  unfold lag mass
  rw [mul_sub,sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

set_option maxHeartbeats 850000 in
theorem close (hc : 1 ≤ c) (hc' : c ≤ 2) (ht : 2*c ≤ T) (hn : 0 < n)
    (hl : point y/2 ≤ n) (hu : (n:ℝ) ≤ 2*point y) :
    ‖cost c T y n‖ ≤ (104*point y/T) * (1/|point y-n|) ∧ ‖cost c T y n‖ ≤ 12*T := by
  have hp : 0 < T := by linarith
  have hy : 0 < point y := by unfold point; positivity
  have hn' := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have he : lag y n = Real.log (point y/(n:ℝ)) := (Real.log_div hy.ne' hn'.ne').symm
  have hf : Real.exp (c*lag y n) ≤ 4 := by
    have hh := Real.log_le_log (div_pos hy hn') ((div_le_iff₀ hn').mpr
      (show point y ≤ 2*(n:ℝ) by linarith))
    rw [he]
    calc
      _ ≤ Real.exp (2*Real.log 2) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ c)).trans
          (mul_le_mul_of_nonneg_right hc' (Real.log_nonneg (by norm_num))))
      _ = 4 := by rw [two_mul,Real.exp_add,Real.exp_log (by norm_num)]; norm_num
  have hd : 0 < |point y-(n:ℝ)| := by
    apply abs_pos.mpr
    intro hz
    have h := log_ne_zero (y := y) hn
    rw [sub_eq_zero.mp hz,div_self hn'.ne',Real.log_one] at h
    contradiction
  constructor
  · have hh := near hy hn' hu
    rw [← he] at hh
    refine (sharp hc ht hn).trans ?_
    have hpos : 0 < T*(|point y-n|/(2*point y)) := by positivity
    refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hf hpos
      (mul_le_mul_of_nonneg_left hh hp.le)) (by norm_num : (0:ℝ) ≤ 13)).trans_eq ?_
    field_simp
    ring
  · refine (norm_sub_le _ _).trans ?_
    have hh := vertical (by linarith : 0 < c) hp.le (lag y n)
    have hv := (div_le_self (Real.exp_pos (c*lag y n)).le hc).trans hf
    have hi : ‖(if n ≤ y then (2:ℂ)*↑Real.pi else 0)‖ ≤ 8 := by
      split
      · rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
        linarith only [Real.pi_le_four]
      · norm_num
    linarith only [hi,hh,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 2*T),hc,ht]

end BPSW.PerronCost
end

/- Adapted from BPSW.PerronHeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PerronHeight

open PerronDistance (point)

set_option maxHeartbeats 850000 in
private theorem point_bounds {H y : ℕ} (hH : 0 < H) (hlo : H ≤ y) (hhi : y ≤ 2*H) :
    (H:ℝ) ≤ point y ∧ point y ≤ 3*(H:ℝ) := by
  have h₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hH)
  have hloR : (H:ℝ) ≤ y := by exact_mod_cast hlo
  have hhiR : (y:ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast hhi
  unfold point
  exact ⟨by linarith only [hloR], by linarith only [hhiR, h₁]⟩

set_option maxHeartbeats 850000 in
theorem bounds {b H y : ℕ} (hb : 2 ≤ b) (hH : 0 < H) (hX : 2*H ≤ 2^b)
    (hlo : H ≤ y) (hhi : y ≤ 2*H) :
    1 ≤ point y ∧ point y ≤ 3*(H:ℝ) ∧
      Real.exp ((1+1/(b:ℝ))*Real.log (point y)) ≤ 32*(H:ℝ) ∧
      4*(1+Real.log (2*(6*H)+2*y+2:ℕ)) ≤ 32*(b:ℝ) := by
  obtain ⟨hptlo, hpthi⟩ := point_bounds hH hlo hhi
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hH)
  have hpt₁ : 1 ≤ point y := hH₁.trans hptlo
  have hpt₀ := zero_lt_one.trans_le hpt₁
  have hb₂ : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith only [hb₂]
  have hX' : 2*(H:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hX
  have hptPow : point y ≤ (2:ℝ)^(b+1) := calc
    _ ≤ 3*(H:ℝ) := hpthi
    _ ≤ 2*(2*(H:ℝ)) := by linarith only [hH₁]
    _ ≤ 2*(2:ℝ)^b := mul_le_mul_of_nonneg_left hX' (by norm_num)
    _ = _ := (pow_succ' _ _).symm
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog : Real.log (point y) / (b:ℝ) ≤ 2*Real.log 2 := by
    apply (div_le_iff₀ hb₀).mpr
    calc
      _ ≤ Real.log ((2:ℝ)^(b+1)) := Real.log_le_log hpt₀ hptPow
      _ = ((b:ℝ)+1)*Real.log 2 := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ (2*(b:ℝ))*Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hb₂]) hlog2
      _ = _ := by ring
  have hex : Real.exp (2*Real.log 2) = 4 := by
    have hh := Real.exp_nat_mul (Real.log 2) 2
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at hh
    norm_num at hh
    exact hh
  refine ⟨hpt₁, hpthi, ?_, ?_⟩
  · calc
      _ = point y * Real.exp (Real.log (point y)/(b:ℝ)) := by
        rw [show (1+1/(b:ℝ))*Real.log (point y) =
          Real.log (point y)+Real.log (point y)/(b:ℝ) by ring, Real.exp_add, Real.exp_log hpt₀]
      _ ≤ (3*(H:ℝ))*4 :=
        mul_le_mul hpthi ((Real.exp_le_exp.mpr hlog).trans_eq hex) (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by linarith only [hH₁]
  · let N := 2*(6*H)+2*y+2
    have hN₀ : 0 < N := by dsimp [N]; omega
    have hN : N ≤ (2:ℕ)^(b+4) := calc
      _ ≤ 16*(2*H) := by dsimp [N]; omega
      _ ≤ 16*2^b := Nat.mul_le_mul_left 16 hX
      _ = _ := by rw [pow_add, show (2:ℕ)^4 = 16 by decide, mul_comm]
    have hlog2' := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at hlog2'
    have hlogN : Real.log N ≤ (b:ℝ)+4 := calc
      _ ≤ Real.log ((2:ℝ)^(b+4)) := Real.log_le_log (by exact_mod_cast hN₀) (by exact_mod_cast hN)
      _ = ((b:ℝ)+4)*Real.log 2 := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hlog2'
    change 4*(1+Real.log N) ≤ _
    linarith only [hlogN, hb₂]

set_option maxHeartbeats 850000 in
theorem left {b H y : ℕ} (hb : 0 < b) (hH : 0 < H) (hlo : H ≤ y) (hhi : y ≤ 2*H)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdec : 1000*Real.log b ≤ δ*Real.log H) :
    Real.exp ((1-δ)*Real.log (point y)) ≤ 3*(H:ℝ)/(b:ℝ)^1000 := by
  obtain ⟨hptlo, hpthi⟩ := point_bounds hH hlo hhi
  have hHR : (0:ℝ) < H := by exact_mod_cast hH
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hpt₀ := hHR.trans_le hptlo
  have hdec' : 1000*Real.log b ≤ δ*Real.log (point y) :=
    hdec.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hHR hptlo) hδ)
  have hex : Real.exp (-(δ*Real.log (point y))) ≤ 1/(b:ℝ)^1000 := calc
    _ ≤ Real.exp (-(1000*Real.log b)) := Real.exp_le_exp.mpr (neg_le_neg hdec')
    _ = _ := by
      rw [Real.exp_neg, show (1000:ℝ) = ↑(1000:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hbR, one_div]
  calc
    _ = point y * Real.exp (-(δ*Real.log (point y))) := by
      rw [show (1-δ)*Real.log (point y) = Real.log (point y) + -(δ*Real.log (point y)) by ring,
        Real.exp_add, Real.exp_log hpt₀]
    _ ≤ (3*(H:ℝ))*(1/(b:ℝ)^1000) :=
      mul_le_mul hpthi hex (Real.exp_pos _).le (by positivity)
    _ = _ := mul_one_div _ _

end BPSW.PerronHeight
end

/- Adapted from BPSW.PerronHalf in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.PerronHalf

set_option maxHeartbeats 850000 in
theorem bound (N y : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, 1 / |((y:ℝ)+1/2)-n|) ≤ 4*(1+Real.log (2*N+2*y+2:ℕ)) := by
  let I := Finset.Icc 1 N
  let c := 2*y+1
  let X := 2*N+2*y+2
  let S := I.image (fun n : ℕ => 2*n)
  let E := insert c S
  let w (n : ℕ) : ℝ := 1 / |(c:ℝ)-n|
  have hE : E ⊆ Finset.Icc 1 X := by
    intro n hn
    rcases Finset.mem_insert.mp hn with h | h
    · subst n
      apply Finset.mem_Icc.mpr
      dsimp [c, X]
      omega
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      have hh := Finset.mem_Icc.mp hr
      apply Finset.mem_Icc.mpr
      dsimp [X]
      omega
  have hc : c ∈ E := Finset.mem_insert_self _ _
  have hH : (∑ n ∈ E, w n) ≤ 2*(1+Real.log X) := SignalHarmonic.bound hE hc
  have hS : (∑ n ∈ S, w n) ≤ ∑ n ∈ E, w n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
      (fun _ _ _ => div_nonneg zero_le_one (abs_nonneg _))
  have hinj : Function.Injective (fun n : ℕ => 2*n) := by
    intro a b h
    change 2*a = 2*b at h
    omega
  have hw (n : ℕ) : 1 / |((y:ℝ)+1/2)-n| = 2*w (2*n) := by
    have he : ((y:ℝ)+1/2)-n = ((c:ℝ)-(↑(2*n:ℕ):ℝ))/2 := by
      dsimp [c]
      push_cast
      ring
    simp only [w, he, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num),
      div_div_eq_mul_div, one_mul, mul_one_div]
  change (∑ n ∈ I, 1 / |((y:ℝ)+1/2)-n|) ≤ 4*(1+Real.log X)
  calc
    _ = ∑ n ∈ I, 2*w (2*n) := Finset.sum_congr rfl fun n _ => hw n
    _ = 2*∑ n ∈ S, w n := by
      change _ = 2*∑ n ∈ I.image (fun n : ℕ => 2*n), w n
      rw [← Finset.mul_sum, Finset.sum_image hinj.injOn]
    _ ≤ 2*∑ n ∈ E, w n := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ ≤ 2*(2*(1+Real.log X)) := mul_le_mul_of_nonneg_left hH (by norm_num)
    _ = _ := by ring

end BPSW.PerronHalf
end

/- Adapted from BPSW.PerronEnvelope in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronEnvelope

open BPSW.PerronRight BPSW.PerronDistance BPSW.PerronRect

variable {b H y : ℕ} {w : ℕ → ℂ} {B : ℂ → ℂ} {c T : ℝ} {e : ℕ → ℝ}

set_option maxHeartbeats 850000 in
structure Data (b H : ℕ) (c : ℝ) (w : ℕ → ℂ) (B : ℂ → ℂ) (e : ℕ → ℝ) : Prop where
  input : Input w B c
  mass_le : (∑' n, mass w c n) ≤ 6*(b:ℝ)
  pos : ∀ n, 0 ≤ e n
  weight : ∀ n ∈ Finset.Icc 1 (6*H), ‖w n‖ ≤ 4*(b:ℝ) + e n
  sum : (∑ n ∈ Finset.Icc 1 (6*H), e n) ≤ 20*H/(b:ℝ)^1000

set_option maxHeartbeats 850000 in
theorem total (h : Data b H c w B e) (hc : 1 ≤ c) (hc' : c ≤ 2) (ht : 2*c ≤ T)
    (hy : point y ≤ 3*(H:ℝ)) (hex : Real.exp (c*Real.log (point y)) ≤ 32*(H:ℝ))
    (hlog : 4*(1+Real.log (2*(6*H)+2*y+2:ℕ)) ≤ 32*(b:ℝ)) :
    ‖vert (line B y) c T - (∑ n ∈ Finset.Icc 1 y, w n) * ((2:ℂ)*↑Real.pi)‖ ≤
      (26*(32*(H:ℝ))/T)*(6*b) + (4*(b:ℝ)*(104*(3*(H:ℝ))/T))*(32*b) +
      12*T*(20*H/(b:ℝ)^1000) := by
  let A := 26*(32*(H:ℝ))/T
  let J := 4*(b:ℝ)*(104*(3*(H:ℝ))/T)
  let S := Finset.Icc 1 (6*H)
  let g (n : ℕ) : ℝ := J*(1/|point y-n|) + 12*T*e n
  let f (n : ℕ) := if n ∈ S then g n else 0
  have hp : 0 < T := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hf : HasSum f (∑ n ∈ S, g n) := by
    have hh : HasSum f (∑ n ∈ S, f n) := hasSum_sum_of_ne_finset_zero fun _ hn => if_neg hn
    rwa [Finset.sum_congr rfl (fun n hn => show f n = g n from if_pos hn)] at hh
  have hs : (∑ n ∈ S, g n) ≤ J*(32*b)+12*T*(20*H/(b:ℝ)^1000) := by
    unfold g
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left ((PerronHalf.bound (6*H) y).trans hlog) hJ)
      (mul_le_mul_of_nonneg_left h.sum (by positivity))
  refine ((error h.input hc hp.le y).norm_le_of_bounded
    ((h.input.absolute.hasSum.mul_left A).add hf) ?_).trans ?_
  · intro n
    have hg : 0 ≤ f n := by
      have := h.pos n
      unfold f g
      split <;> positivity
    have hm : 0 ≤ A * mass w c n := by unfold mass; positivity
    rcases Nat.eq_zero_or_pos n with hz|hn
    · rw [hz,h.input.zero,zero_mul,norm_zero]
      exact add_nonneg (by unfold mass; positivity) (by rwa [← hz])
    by_cases hfar : (n:ℝ) < point y/2 ∨ 2*point y < n
    · refine (PerronCost.away hc ht hn hfar w).trans (le_add_of_le_of_nonneg ?_ hg)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hex (by norm_num)) hp.le) (by unfold mass; positivity)
    push Not at hfar
    have hle : n ≤ 6*H := by exact_mod_cast (show (n:ℝ) ≤ 6*H by linarith)
    have hns := Finset.mem_Icc.mpr ⟨show 1 ≤ n from hn,hle⟩
    obtain ⟨hd,hk⟩ := PerronCost.close hc hc' ht hn hfar.1 hfar.2
    refine le_add_of_nonneg_of_le hm ?_
    rw [norm_mul,show f n = g n from if_pos hns]
    refine (mul_le_mul_of_nonneg_right (h.weight _ hns) (norm_nonneg _)).trans ?_
    rw [add_mul,mul_comm (e n)]
    unfold g J
    rw [mul_assoc (4*(b:ℝ))]
    refine add_le_add (mul_le_mul_of_nonneg_left (hd.trans ?_) (by positivity))
      (mul_le_mul_of_nonneg_right hk (h.pos n))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by norm_num)) hp.le) (by positivity)
  · rw [add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h.mass_le hA) hs

end BPSW.PerronEnvelope
end

/- Adapted from BPSW.PerronPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PerronPrice

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
private theorem powers {B : ℝ} (hb : 2 ≤ B) :
    384*B^704+72*B^304+9984*B^701+79872*B^702+480*B^300 ≤ B^758 := by
  have hb₁ : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 2).trans hb
  have hB : 0 ≤ B := zero_le_one.trans hb₁
  have h₁ : B^304 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₂ : B^701 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₃ : B^702 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₄ : B^300 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have hC : (90792:ℝ) ≤ B^20 :=
    (by norm_num : (90792:ℝ) ≤ (2:ℝ)^20).trans (pow_le_pow_left₀ (by norm_num) hb _)
  calc
    _ ≤ 384*B^704+72*B^704+9984*B^704+79872*B^704+480*B^704 := add_le_add (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (mul_le_mul_of_nonneg_left h₃ (by norm_num)))
        (mul_le_mul_of_nonneg_left h₄ (by norm_num))
    _ = 90792*B^704 := by ring
    _ ≤ B^20*B^704 := mul_le_mul_of_nonneg_right hC (pow_nonneg hB _)
    _ = B^(20+704) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hb₁ (by decide)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
theorem bound {b H : ℕ} (hb : 2 ≤ b) :
    let T := (b:ℝ)^300
    2*(2*(3*(b:ℝ)^4*32*H/T) +
        (3*(b:ℝ)^4*(3*H/(b:ℝ)^1000)*2)*(2*T) +
        ((26*(32*(H:ℝ))/T)*(6*b) + (4*(b:ℝ)*(104*(3*(H:ℝ))/T))*(32*b) +
          12*T*(20*H/(b:ℝ)^1000))) ≤ (H:ℝ)/(b:ℝ)^242 := by
  let B : ℝ := b
  let T := B^300
  have hb₂ : 2 ≤ B := by dsimp [B]; exact_mod_cast hb
  have hB : 0 < B := (by norm_num : (0:ℝ) < 2).trans_le hb₂
  have hR : ((H:ℝ)/B^242)*B^1000 = (H:ℝ)*B^758 := by
    rw [show B^1000 = B^242*B^758 from pow_add B 242 758,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')]
  change
    2*(2*(3*B^4*32*H/T) + (3*B^4*(3*H/B^1000)*2)*(2*T) +
        ((26*(32*(H:ℝ))/T)*(6*B) + (4*B*(104*(3*(H:ℝ))/T))*(32*B) +
          12*T*(20*H/B^1000))) ≤ (H:ℝ)/B^242
  apply le_of_mul_le_mul_right _ (pow_pos hB 1000)
  rw [hR]
  calc
    _ = (H:ℝ)*(384*B^704+72*B^304+9984*B^701+79872*B^702+480*B^300) := by
      dsimp only [T]
      field_simp [hB.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (powers hb₂) (Nat.cast_nonneg _)

end BPSW.PerronPrice
end

/- Adapted from BPSW.PerronExtract in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronExtract

open BPSW.PerronRight BPSW.PerronDistance BPSW.PerronRect BPSW.PerronEnvelope
variable {b H A C y : ℕ} {w : ℕ → ℂ} {B : ℂ → ℂ} {δ : ℝ} {e : ℕ → ℝ}

set_option maxHeartbeats 850000 in
structure Setup (b H : ℕ) (δ : ℝ) (w : ℕ → ℂ) (B : ℂ → ℂ) (e : ℕ → ℝ) : Prop where
  data : Data b H (1+1/(b:ℝ)) w B e
  box : PerronMove.Box B (1-δ) (1+1/(b:ℝ)) ((b:ℝ)^300) (3*(b:ℝ)^4)
  size : 2 ≤ b
  range : 0 < H
  top : 2*H ≤ 2^b
  width : 1/(b:ℝ) ≤ δ
  width' : δ ≤ 1/4
  saving : 1000*Real.log b ≤ δ*Real.log H

set_option maxHeartbeats 850000 in
theorem initial (h : Setup b H δ w B e) (hlo : H ≤ y) (hhi : y ≤ 2*H) :
    2*‖∑ n ∈ Finset.Icc 1 y, w n‖ ≤ (H:ℝ)/(b:ℝ)^242 := by
  let c := 1+1/(b:ℝ)
  let T := (b:ℝ)^300
  have hb := h.size
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc' : c ≤ 2 := by unfold c; linarith only [h.width,h.width']
  have ht : 2*c ≤ T := by
    have hh : (4:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    exact (by linarith : 2*c ≤ (b:ℝ)^2).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have hd : 0 ≤ δ := (by positivity : 0 ≤ 1/(b:ℝ)).trans h.width
  obtain ⟨hl,hu,hr,hlog⟩ := PerronHeight.bounds hb h.range h.top hlo hhi
  have hs := PerronHeight.left (by omega : 0 < b) h.range hlo hhi hd h.saving
  have hm := PerronMove.bound h.box (by linarith only [h.width'])
    (by linarith only [hd,show 1 ≤ 1+1/(b:ℝ) from hc])
    (by linarith only [h.width,h.width']) (by positivity) (by positivity) hl hs hr
  have he := total h.data hc hc' ht hu hr hlog
  let v := vert (line B y) c T
  let s := ∑ n ∈ Finset.Icc 1 y, w n
  let p := (2:ℂ)*↑Real.pi
  have hi : ‖s‖ ≤ ‖v‖ + ‖v - s*p‖ := by
    have hh := norm_sub_le v (v-s*p)
    rw [sub_sub_cancel,norm_mul] at hh
    refine le_trans (le_mul_of_one_le_right (norm_nonneg _) ?_) hh
    unfold p
    rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    linarith only [Real.two_le_pi]
  refine le_trans ?_ (PerronPrice.bound (H := H) hb)
  refine mul_le_mul_of_nonneg_left (hi.trans (add_le_add (hm.trans_eq ?_) he)) (by norm_num)
  rw [← mul_assoc (3*(b:ℝ)^4) 32]

set_option maxHeartbeats 850000 in
theorem bound (h : Setup b H δ w B e) (hlo : H ≤ A) (hac : A < C) (hhi : C ≤ 2*H) :
    ‖∑ n ∈ Finset.Ioc A C, w n‖ ≤ (H:ℝ)/(b:ℝ)^242 := by
  have he : Finset.Ioc A C = Finset.Icc 1 C \ Finset.Icc 1 A := by
    ext n
    simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hu : Finset.Icc 1 A ⊆ Finset.Icc 1 C := Finset.Icc_subset_Icc le_rfl hac.le
  rw [he,Finset.sum_sdiff_eq_sub hu]
  refine (norm_sub_le _ _).trans ?_
  linarith only [initial h (hlo.trans hac.le) hhi,initial h hlo (hac.le.trans hhi)]

end BPSW.PerronExtract
end

/- Adapted from BPSW.PerronTime in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.PerronTime

set_option maxHeartbeats 850000 in
noncomputable def time (b : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (ArcTask.period b : ℝ)

set_option maxHeartbeats 850000 in
theorem eventual : ∀ᶠ b : ℕ in atTop, ∀ k ∈ ArcGrid.freq (ArcTask.degree b),
    (b : ℝ)^300 + |time b k| ≤ TwistTarget.height b := by
  filter_upwards [SieveDyadic.dominates 8 288, SieveDyadic.dominates 1 300] with b hb hT
  intro k hk
  let X : ℝ := (2 : ℝ)^b
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hP : (0 : ℝ) < ArcTask.period b := by
    unfold ArcTask.period
    positivity
  have hπ : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_le_four]
  have hkZ : |k| ≤ (ArcTask.degree b : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
  have hkR : |(k : ℝ)| ≤ (ArcTask.degree b : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hkZ
  have htime : |time b k| ≤ X^2 := calc
    _ = (2 * Real.pi) * |(k : ℝ)| / (ArcTask.period b : ℝ) := by
      rw [time, abs_div, abs_of_pos hP, abs_mul,
        abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    _ ≤ 8 * (ArcTask.degree b : ℝ) / (ArcTask.period b : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul hπ hkR (abs_nonneg _) (by norm_num)) hP.le
    _ = X * (8 * (b : ℝ)^288) := by
      apply (div_eq_iff hP.ne').2
      unfold ArcTask.degree X
      push_cast
      ring
    _ ≤ X^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hb hX₀
  have hT' : (b : ℝ)^300 ≤ X := by simpa only [one_mul] using hT
  have hTx : (b : ℝ)^300 ≤ X^2 :=
    hT'.trans (by rw [pow_two]; exact le_mul_of_one_le_right hX₀ hX)
  change (b : ℝ)^300 + |time b k| ≤ 2 * X^2
  exact (add_le_add hTx htime).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem rot {H n : ℕ} (hH : 0 < H) (hn : 0 < n) (b : ℕ) (k : ℤ) :
    SignalPhase.rot (ArcTask.period b) H k n =
      TwistSeries.spin (time b k) H * TwistSeries.spin (-(time b k)) n := by
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold SignalPhase.rot ArcNode.e TwistSeries.spin time
  rw [← Complex.exp_add, Real.log_div hnR hHR]
  congr 1
  push_cast
  ring

end BPSW.PerronTime
end

/- Adapted from BPSW.SievePowers in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.SievePowers

theorem count {a b Y k : ℕ} (hb : b ≤ Y) (hk : Y ≤ 2^k) :
    ((Finset.Ioc a b).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤ Nat.sqrt Y * k := by
  let S := (Finset.Ioc 0 (Nat.sqrt Y)) ×ˢ (Finset.Ioc 0 k)
  let power (x : ℕ × ℕ) := x.1 ^ x.2
  have hsub : ((Finset.Ioc a b).filter fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆ S.image power := by
    intro n hn
    obtain ⟨hnI, hnp, hnPrime⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, j, hp, hj, he⟩ := (isPrimePow_nat_iff n).mp hnp
    have hj2 : 2 ≤ j := by
      by_contra! h
      have hj1 : j = 1 := by omega
      apply hnPrime
      rwa [← he, hj1, pow_one]
    have hbound : p ^ j ≤ Y := he ▸ ((Finset.mem_Ioc.mp hnI).2.trans hb)
    have hbase : p ≤ Nat.sqrt Y :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.one_lt.le hj2).trans hbound)
    have hexp : j ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le j).trans (hbound.trans hk))
    exact Finset.mem_image.mpr ⟨(p,j),
      Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,hbase⟩,
        Finset.mem_Ioc.mpr ⟨hj,hexp⟩⟩, he⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [S, Finset.card_product]

end BPSW.SievePowers
end

/- Adapted from BPSW.PerronPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction

namespace BPSW.PerronPower

set_option maxHeartbeats 850000 in
private theorem root_le {b H : ℕ} (hb : 2 ≤ b) (hsize : b^1000 ≤ H) :
    Nat.sqrt (2*H) * b^244 ≤ H := by
  have hb₁ : 1 ≤ b := by omega
  have hroom : 2*b^(244*2) ≤ H := calc
    _ ≤ b * b^(244*2) := Nat.mul_le_mul_right _ hb
    _ = b^(1+244*2) := by rw [pow_add, pow_one]
    _ ≤ b^1000 := Nat.pow_le_pow_right hb₁ (by decide)
    _ ≤ H := hsize
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, ← pow_mul]
  calc
    _ ≤ (2*H) * b^(244*2) := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
    _ = H * (2*b^(244*2)) := by ring
    _ ≤ H^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hroom

set_option maxHeartbeats 850000 in
theorem bound {b H A C w : ℕ} (hb : 2 ≤ b) (hsize : b^1000 ≤ H) (hw : w < H)
    (ha : H ≤ A) (hc : C ≤ 2*H) (htop : 2*H ≤ 2^b) :
    (∑ n ∈ Finset.Ioc A C, |Λ n - MassConvolution.P w n|) ≤ (H : ℝ)/(b : ℝ)^242 := by
  let T := (Finset.Ioc A C).filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  have he : (∑ n ∈ Finset.Ioc A C, |Λ n - MassConvolution.P w n|) = ∑ n ∈ T, Λ n := by
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hwin : w < n := hw.trans (ha.trans_lt (Finset.mem_Ioc.mp hn).1)
    by_cases hprime : n.Prime
    · simp [MassConvolution.P, hprime, hwin, vonMangoldt_apply_prime hprime]
    · by_cases hpow : IsPrimePow n
      · simp [MassConvolution.P, hprime, hpow, abs_of_nonneg vonMangoldt_nonneg]
      · simp [MassConvolution.P, hprime, hpow, vonMangoldt_eq_zero_iff.mpr hpow]
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcount : (T.card : ℝ) ≤ (Nat.sqrt (2*H) : ℝ) * b := by
    exact_mod_cast (SievePowers.count (a := A) hc htop)
  have hroot : (Nat.sqrt (2*H) : ℝ) * (b : ℝ)^244 ≤ H := by
    exact_mod_cast root_le hb hsize
  rw [he]
  calc
    _ ≤ ∑ _n ∈ T, (b : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le A).trans_lt hl
      have hu' : (n : ℝ) ≤ (2 : ℝ)^b := by exact_mod_cast (hu.trans (hc.trans htop))
      exact vonMangoldt_le_log.trans (calc
        Real.log n ≤ Real.log ((2 : ℝ)^b) := Real.log_le_log hn₀ hu'
        _ = (b : ℝ) * Real.log 2 := Real.log_pow _ _
        _ ≤ b := mul_le_of_le_one_right hb₀.le SieveDyadic.log_bounds.2)
    _ = (T.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt (2*H) : ℝ) * b) * b := mul_le_mul_of_nonneg_right hcount hb₀.le
    _ ≤ (H : ℝ) / (b : ℝ)^242 := by
      apply (le_div_iff₀ (pow_pos hb₀ _)).2
      calc
        _ = (Nat.sqrt (2*H) : ℝ) * (b : ℝ)^244 := by ring
        _ ≤ H := hroot

end BPSW.PerronPower
end

/- Adapted from BPSW.PerronReplace in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PerronReplace

open scoped ArithmeticFunction
open BPSW.MassConvolution BPSW.TwistSeries BPSW.PerronTime

variable {b H A C w f : ℕ} {δ : ℝ} {B : ℂ → ℂ} {g : ℕ → ℝ}
  {χ : DirichletCharacter ℂ f} {k : ℤ}

set_option maxHeartbeats 850000 in
noncomputable def coeff (g : ℕ → ℝ) (χ : DirichletCharacter ℂ f) (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ↑(Λ n - g n) * χ n * spin (-t) n

set_option maxHeartbeats 850000 in
noncomputable def error (w : ℕ) (g : ℕ → ℝ) (n : ℕ) :=
  |g n - U w n (SlotPrice.C w)|

set_option maxHeartbeats 850000 in
theorem point {n : ℕ} (hH : 0 < H) (hn : 0 < n) :
    ‖(ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) * SignalPhase.rot (ArcTask.period b) H k n *
      χ n - spin (time b k) H * coeff g χ (time b k) n‖ ≤ |Λ n - P w n| + error w g n := by
  let r := (P w n - Λ n) + (g n - U w n (SlotPrice.C w))
  rw [PerronTime.rot hH hn,coeff,if_neg hn.ne']
  simp only [ShiftTriangle.delta,Pi.sub_apply]
  rw [show (↑(P w n - U w n (SlotPrice.C w)):ℂ) * (spin (time b k) H * spin (-time b k) n) *
        χ n - spin (time b k) H * (↑(Λ n - g n) * χ n * spin (-time b k) n) =
      (r:ℂ) * χ n * spin (time b k) H * spin (-time b k) n by unfold r; push_cast; ring]
  rw [norm_mul,norm_mul,norm_mul,norm_spin,norm_spin,mul_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans ?_
  unfold r error
  rw [abs_sub_comm (Λ n)]
  exact abs_add_le _ _

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
private theorem price (hb : 2 ≤ b) :
    H/(b:ℝ)^242 + 20*H/(b:ℝ)^1000 + H/(b:ℝ)^242 ≤ H/(b:ℝ)^240 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have h : (20:ℝ) ≤ (b:ℝ)^758 :=
    (by norm_num : (20:ℝ) ≤ 2^5).trans ((pow_le_pow_left₀ (by norm_num) hb' 5).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  have he : 20*H/(b:ℝ)^1000 ≤ H/(b:ℝ)^242 := by
    rw [show 1000 = 758+242 by decide,pow_add,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm (H:ℝ)]; exact mul_le_mul_of_nonneg_right h (by positivity))) (by positivity)
  have hc : 3*(H/(b:ℝ)^242) ≤ H/(b:ℝ)^240 := by
    rw [show 242 = 2+240 by decide,pow_add,← div_div,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm (H:ℝ)]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
      (by positivity)
  linarith only [he,hc]

set_option maxHeartbeats 850000 in
theorem bound (h : PerronExtract.Setup b H δ (coeff g χ (time b k)) B (error w g))
    (hsize : b^1000 ≤ H) (hw : w < H) (ha : H ≤ A) (hac : A < C) (hc : C ≤ 2*H) :
    ‖∑ n ∈ Finset.Ioc A C, (ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) *
        SignalPhase.rot (ArcTask.period b) H k n * χ n‖ ≤ H/(b:ℝ)^240 := by
  let S := Finset.Ioc A C
  let F (n : ℕ) := (ShiftTriangle.delta w (SlotPrice.C w) n:ℂ) *
        SignalPhase.rot (ArcTask.period b) H k n * χ n
  let G := coeff g χ (time b k)
  let u := spin (time b k) H
  have he : ∑ n ∈ S, error w g n ≤ 20*H/(b:ℝ)^1000 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => h.data.pos n)) h.data.sum
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have h₁ : ‖(∑ n ∈ S, F n) - u * ∑ n ∈ S, G n‖ ≤ H/(b:ℝ)^242 + 20*H/(b:ℝ)^1000 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n hn =>
      point (w:=w) (g:=g) (χ:=χ) (k:=k) (b:=b) h.range
        (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1))).trans ?_)
    rw [Finset.sum_add_distrib]
    exact add_le_add (PerronPower.bound h.size hsize hw ha hc h.top) he
  have h₂ : ‖u * ∑ n ∈ S, G n‖ ≤ H/(b:ℝ)^242 := by
    rw [norm_mul,norm_spin,one_mul]
    exact PerronExtract.bound h ha hac hc
  have hi := norm_add_le ((∑ n ∈ S, F n) - u * ∑ n ∈ S, G n) (u * ∑ n ∈ S, G n)
  rw [sub_add_cancel] at hi
  exact hi.trans ((add_le_add h₁ h₂).trans (price h.size))

end BPSW.PerronReplace
end

/- Adapted from BPSW.BalanceInput in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.BalanceInput

open scoped ArithmeticFunction
open BPSW.PerronReplace BPSW.PerronRight BPSW.BalanceWave BPSW.BalanceStrip BPSW.BalanceMass
open DirichletCharacter

variable {b D q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
  {t : ℝ} {g : ℕ → ℝ} {A : ℂ → ℂ}

omit [NeZero q] in
set_option maxHeartbeats 850000 in
theorem mass (hg : ∀ n, 0 ≤ g n) (n : ℕ) :
    PerronRight.mass (coeff g χ t) (1+1/(b:ℝ)) n ≤ adm b g n := by
  by_cases hn : n = 0
  · simp [hn,PerronRight.mass,coeff,adm]
  simp only [PerronRight.mass,coeff,adm,if_neg hn,norm_mul,TwistSeries.norm_spin,
    mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
    ?_) (by positivity)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg (hg n)])

set_option maxHeartbeats 850000 in
theorem identity (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (he : Expands χ g A)
    (t : ℝ) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n => coeff g χ t n * Complex.exp (-z * ↑(Real.log n)))
      (series χ A (z-t*Complex.I)) := by
  have ht : 1 < (z-t*Complex.I).re := by simpa using hz
  rw [right hχ hA ht]
  refine ((mangoldt χ ht).sub (he _ ht)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,coeff,wave]
  simp only [coeff,wave,if_neg hn,TwistSeries.spin,Complex.ofReal_neg,Complex.ofReal_sub]
  rw [show -(z-t*Complex.I) * (Real.log n:ℂ) =
    -↑(Real.log n) * (-↑t*Complex.I) + -z * (Real.log n:ℂ) by ring,Complex.exp_add]
  ring

set_option maxHeartbeats 850000 in
theorem input {P : ℂ → ℂ} (hb : 2 ≤ b) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (hr : Radius b) (hg : ∀ n, 0 ≤ g n)
    (hp : Poly D b (1 : DirichletCharacter ℂ 1) P)
    (hpe : Expands (1 : DirichletCharacter ℂ 1) g P)
    (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (he : Expands χ g A) (t : ℝ) :
    Input (coeff g χ t) (fun z => series χ A (z-t*Complex.I)) (1+1/(b:ℝ)) ∧
    (∑' n, PerronRight.mass (coeff g χ t) (1+1/(b:ℝ)) n) ≤ 6*(b:ℝ) := by
  obtain ⟨R,hR,hle⟩ := major hb hw hr hp hpe
  have hh := mass (χ:=χ) (t:=t) (b:=b) hg
  have hs := Summable.of_nonneg_of_le (fun n => by unfold PerronRight.mass; positivity) hh hR.summable
  refine ⟨⟨by simp [coeff],hs,?_⟩,(hs.tsum_le_tsum hh hR.summable).trans (hR.tsum_eq.le.trans hle)⟩
  intro u
  apply identity hχ hA he
  simp
  omega

end BPSW.BalanceInput
end

/- Adapted from BPSW.BalanceCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortCount BPSW.PrimeModel

namespace BPSW.BalanceCount

set_option maxHeartbeats 850000 in
theorem interval {w D u v : ℕ} (F : Family) (hi : inside F (PrimeMask.mask 1 w))
    (hl : level F D) (huv : u ≤ v) :
    |(∑ n ∈ Finset.Ioc u v, eval F (test Nat.primeFactors n)) -
      ((v : ℝ)-u) * eval F inv| ≤ D := by
  let a : Pack (PrimeMask.mask 1 w) D w :=
    ⟨F, ∅, hi, by simp [inside], by simp, hl, by simp [level]⟩
  have he := PrimeSift.error 0 a huv (by decide : 0 < (1 : ℕ))
  have hbase : PrimeSift.base u v 1 0 = Finset.Ioc u v := by
    ext n
    simp [PrimeSift.base, Nat.ModEq, Nat.mod_one]
  simp only [hbase, PrimeSift.scale, Nat.cast_one, div_one] at he
  have h := (ShortCount.discrepancy F (price (Finset.Ioc u v) (fun _ => 1) Nat.primeFactors)
    inv ((v : ℝ)-u)).trans he
  simpa only [ShortCount.expand, one_mul] using h

set_option maxHeartbeats 850000 in
theorem upto {w D : ℕ} (F : Family) (hi : inside F (PrimeMask.mask 1 w))
    (hl : level F D) (L : ℕ) :
    |(∑ n ∈ Finset.Icc 1 L, eval F (test Nat.primeFactors n)) - (L : ℝ) * eval F inv| ≤ D := by
  have h : Finset.Ioc 0 L = Finset.Icc 1 L := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simpa only [h, Nat.cast_zero, sub_zero] using interval F hi hl (Nat.zero_le L)

end BPSW.BalanceCount
end

/- Adapted from BPSW.BalancePack in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortCount BPSW.PrimeModel

namespace BPSW.BalancePack

variable {w M : ℕ} (a : Pack (PrimeMask.mask 1 w) M w)

set_option maxHeartbeats 850000 in
noncomputable def smooth (n : ℕ) : ℝ :=
  eval a.U (test Nat.primeFactors n) / eval a.U inv

set_option maxHeartbeats 850000 in
private theorem inv_sandwich (ha : ShortRange.Valid a) : Sandwich a inv :=
  ha inv (fun _ hi => ⟨(PrimeMask.limits hi).1, (PrimeMask.limits hi).2.1.trans (by norm_num)⟩)

set_option maxHeartbeats 850000 in
private theorem test_sandwich (ha : ShortRange.Valid a) (n : ℕ) :
    Sandwich a (test Nat.primeFactors n) :=
  ha _ (fun i _ => by unfold test; split <;> norm_num)

set_option maxHeartbeats 850000 in
private theorem mask_eq (w : ℕ) : PrimeMask.mask 1 w = MassRough.small w := by
  ext p
  rw [PrimeMask.mem, MassRough.small, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hw, _⟩
    exact ⟨⟨hp.pos, hw⟩, hp⟩
  · rintro ⟨⟨_, hw⟩, hp⟩
    exact ⟨hp, hw, fun h => hp.ne_one (Nat.eq_one_of_dvd_one h)⟩

set_option maxHeartbeats 850000 in
theorem lower (ha : ShortRange.Valid a) : MassClass.V w ≤ eval a.U inv :=
  (inv_sandwich a ha).hi

set_option maxHeartbeats 850000 in
theorem nonneg (ha : ShortRange.Valid a) (n : ℕ) : 0 ≤ smooth a n := by
  have hs := test_sandwich a ha n
  have hi := inv_sandwich a ha
  exact div_nonneg (hs.pos.trans hs.hi) (hi.pos.trans hi.hi)

set_option maxHeartbeats 850000 in
theorem bound (hw : 1 < w) (ha : ShortRange.Valid a) {e : ℝ} (he : Error a inv e)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1/2) (L : ℕ) :
    (∑ n ∈ Finset.Icc 1 L, |smooth a n - MassConvolution.U w n (SlotPrice.C w)|) ≤
      3 * e * L + 2 * ((M : ℝ)*w/MassClass.V w) := by
  let V := MassClass.V w
  let Q := eval a.U inv
  let E := (M : ℝ)*w/V
  let f (n : ℕ) := test Nat.primeFactors n
  let R (n : ℕ) := model (PrimeMask.mask 1 w) (f n)
  let eu (n : ℕ) := eval a.U (f n)
  let eb (n : ℕ) := eval a.B (f n)
  have hV : 0 < V := (SlotEuler.upper hw).1
  have hVQ : V ≤ Q := lower a ha
  have hQ : 0 < Q := hV.trans_le hVQ
  have he' : -eval a.B inv ≤ e*Q := he
  have hgap : (Q-V)/Q ≤ e :=
    (div_le_iff₀ hQ).2 ((inv_sandwich a ha).lo.trans he')
  have hQ₂ : Q ≤ 2*V := by
    have hg : Q-V ≤ e*Q := (inv_sandwich a ha).lo.trans he'
    have hm := mul_le_mul_of_nonneg_right he₁ hQ.le
    linarith only [hg, hm]
  have hR (n : ℕ) : MassConvolution.U w n (SlotPrice.C w) = R n / V := by
    unfold MassConvolution.U SlotPrice.C R f
    rw [← mask_eq, ShortCount.avoid]
    split <;> simp [V]
  have hpoint (n : ℕ) :
      |smooth a n - MassConvolution.U w n (SlotPrice.C w)| ≤ -eb n/Q + e*(eu n/V) := by
    have hs := test_sandwich a ha n
    have hu : 0 ≤ (eu n - R n)/Q := div_nonneg (sub_nonneg.mpr hs.hi) hQ.le
    have hv : 0 ≤ ((Q-V)/Q)*(R n/V) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hVQ) hQ.le) (div_nonneg hs.pos hV.le)
    rw [hR]
    change |eu n/Q - R n/V| ≤ _
    have hid : eu n/Q - R n/V = (eu n - R n)/Q - ((Q-V)/Q)*(R n/V) := by
      field_simp [hQ.ne', hV.ne']
      ring
    rw [hid]
    refine (abs_le.mpr ⟨?_, ?_⟩).trans (add_le_add
      (div_le_div_of_nonneg_right hs.lo hQ.le) (mul_le_mul hgap
        (div_le_div_of_nonneg_right hs.hi hV.le) (div_nonneg hs.pos hV.le) he₀))
    · linarith only [hu]
    · linarith only [hv]
  have hwnd : (1 : ℝ) ≤ w := by exact_mod_cast hw.le
  have hmassU : (∑ n ∈ Finset.Icc 1 L, eu n) ≤ 2*(L : ℝ)*V + (M : ℝ)*w := by
    have h := (abs_le.mp (BalanceCount.upto a.U a.iu a.lu L)).2
    change (∑ n ∈ Finset.Icc 1 L, eu n) - (L : ℝ)*Q ≤ M at h
    have hm := mul_le_mul_of_nonneg_left hQ₂ (Nat.cast_nonneg L)
    have hMw := le_mul_of_one_le_right (Nat.cast_nonneg M) hwnd
    linarith only [h, hm, hMw]
  have hmassB : -(∑ n ∈ Finset.Icc 1 L, eb n) ≤ e*Q*L + (M : ℝ)*w := by
    have h := (abs_le.mp (BalanceCount.upto a.B a.ib a.lb L)).1
    push_cast at h
    change -((M : ℝ)*w) ≤ (∑ n ∈ Finset.Icc 1 L, eb n) - (L : ℝ)*eval a.B inv at h
    have hm := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg L)
    linarith only [h, hm]
  have hsumU : (∑ n ∈ Finset.Icc 1 L, e*(eu n/V)) ≤ 2*e*L + e*E := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmassU hV.le) he₀).trans_eq ?_
    dsimp only [E]
    field_simp [hV.ne']
  have hsumB : (∑ n ∈ Finset.Icc 1 L, -eb n/Q) ≤ e*L + E := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    calc
      _ ≤ (e*Q*L + (M : ℝ)*w)/Q := div_le_div_of_nonneg_right hmassB hQ.le
      _ = e*L + (M : ℝ)*w/Q := by
        field_simp [hQ.ne']
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg w)) hV hVQ)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 L, (-eb n/Q + e*(eu n/V)) :=
      Finset.sum_le_sum fun n _ => hpoint n
    _ ≤ (e*L + E) + (2*e*L + e*E) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add hsumB hsumU
    _ ≤ 3*e*L + 2*E := by
      have hE : 0 ≤ E := div_nonneg (by positivity) hV.le
      have hm := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith only [he₁]) hE
      linarith only [hm]

end BPSW.BalancePack
end

/- Adapted from BPSW.BalanceLocal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction

namespace BPSW.BalanceLocal

set_option maxHeartbeats 850000 in
private theorem log_le {b H n : ℕ} (hb : 2 ≤ b) (ht : 2*H ≤ 2^b)
    (hn : 0 < n) (hu : n ≤ 6*H) : Real.log (n : ℝ) ≤ 3*(b : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have htop : n ≤ 3*2^b := by
    exact hu.trans ((show 6*H = 3*(2*H) by ring).trans_le (Nat.mul_le_mul_left 3 ht))
  have htopR : (n : ℝ) ≤ 3*(2 : ℝ)^b := by exact_mod_cast htop
  calc
    _ ≤ Real.log (3*(2 : ℝ)^b) := Real.log_le_log hnR htopR
    _ = Real.log 3 + (b : ℝ)*Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 3*(b : ℝ) := by
      have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      have h₂ := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b) SieveDyadic.log_bounds.2
      linarith only [hbR, h₃, h₂]

set_option maxHeartbeats 850000 in
theorem data {b H M w q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {t e : ℝ} {B : ℂ → ℂ} (a : ShortPair.Pack (PrimeMask.mask 1 w) M w)
    (hb : 2 ≤ b) (hw : 1 < w) (ha : ShortRange.Valid a)
    (he : ShortPair.Error a PrimeModel.inv e) (he₀ : 0 ≤ e)
    (he₁ : e ≤ 1/(b : ℝ)^1000) (ht : 2*H ≤ 2^b)
    (hc : 1/MassClass.V w ≤ (b : ℝ))
    (hm : (M : ℝ)*w/MassClass.V w ≤ (H : ℝ)/(b : ℝ)^1000)
    (hi : PerronRight.Input (PerronReplace.coeff (BalancePack.smooth a) χ t) B (1+1/(b : ℝ)))
    (hs : (∑' n, PerronRight.mass (PerronReplace.coeff (BalancePack.smooth a) χ t)
      (1+1/(b : ℝ)) n) ≤ 6*(b : ℝ)) :
    PerronEnvelope.Data b H (1+1/(b : ℝ)) (PerronReplace.coeff (BalancePack.smooth a) χ t) B
      (PerronReplace.error w (BalancePack.smooth a)) := by
  refine ⟨hi, hs, fun n => abs_nonneg _, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn₀, hn₁⟩ := Finset.mem_Icc.mp hn
    have hΛ₀ : 0 ≤ Λ n := vonMangoldt_nonneg
    have hΛ : Λ n ≤ 3*(b : ℝ) := vonMangoldt_le_log.trans (log_le hb ht hn₀ hn₁)
    have hU : MassConvolution.U w n (SlotPrice.C w) ≤ (b : ℝ) := by
      unfold MassConvolution.U
      split
      · exact hc
      · positivity
    have hSmooth : BalancePack.smooth a n ≤ (b : ℝ) +
        PerronReplace.error w (BalancePack.smooth a) n := by
      unfold PerronReplace.error
      linarith only [hU, le_abs_self (BalancePack.smooth a n -
        MassConvolution.U w n (SlotPrice.C w))]
    have hSmooth₀ := BalancePack.nonneg a ha n
    rw [PerronReplace.coeff, if_neg (Nat.ne_of_gt hn₀), norm_mul, TwistSeries.norm_spin,
      mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans ?_
    exact abs_le.mpr ⟨by linarith only [hΛ₀, hSmooth],
      by linarith only [hΛ, hSmooth₀, show 0 ≤ PerronReplace.error w (BalancePack.smooth a) n
        from abs_nonneg _, Nat.cast_nonneg (α := ℝ) b]⟩
  · have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hpow : (2 : ℝ) ≤ (b : ℝ)^1000 := hbR.trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by linarith only [hbR] : (1 : ℝ) ≤ b)
        (by decide : 1 ≤ 1000)))
    have he₂ : e ≤ 1/2 := he₁.trans (one_div_le_one_div_of_le (by norm_num) hpow)
    have heSum := BalancePack.bound a hw ha he he₀ he₂ (6*H)
    push_cast at heSum
    have hE := mul_le_mul_of_nonneg_right he₁ (show 0 ≤ 18*(H : ℝ) by positivity)
    change (∑ n ∈ Finset.Icc 1 (6*H), |BalancePack.smooth a n -
      MassConvolution.U w n (SlotPrice.C w)|) ≤ _
    refine heSum.trans (calc
      _ = e*(18*(H : ℝ)) + 2*((M : ℝ)*w/MassClass.V w) := by ring
      _ ≤ (1/(b : ℝ)^1000)*(18*(H : ℝ)) + 2*((H : ℝ)/(b : ℝ)^1000) := add_le_add hE (mul_le_mul_of_nonneg_left hm (by norm_num))
      _ = _ := by ring)

end BPSW.BalanceLocal
end

/- Adapted from BPSW.BalanceDepth in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.BalanceDepth

set_option maxHeartbeats 850000 in
def depth (v : ℕ) : ℕ := 216 + 2000*v

set_option maxHeartbeats 850000 in
theorem depth_even (v : ℕ) : Even (depth v) := by
  refine ⟨108 + 1000*v, ?_⟩
  unfold depth
  omega

set_option maxHeartbeats 850000 in
theorem log_cutoff (v : ℕ) : Real.log (↑(2^v : ℕ) : ℝ) ≤ v := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg v) SieveDyadic.log_bounds.2

set_option maxHeartbeats 850000 in
theorem fee {b v : ℕ} (hb : 0 < b) (hhi : b ≤ 2^(4*v)) :
    ShortTail.fee (depth v) ≤ 1/(b : ℝ)^1000 := by
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast hb
  have hhiR : (b : ℝ) ≤ (2 : ℝ)^(4*v) := by exact_mod_cast hhi
  have hpow : (b : ℝ)^1000 ≤ (4 : ℝ)^(2000*v) := calc
    _ ≤ ((2 : ℝ)^(4*v))^1000 := pow_le_pow_left₀ hb₀.le hhiR _
    _ = ((2 : ℝ)^2)^(2000*v) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    _ = _ := by norm_num
  have h216 : Real.exp 216 ≤ (4 : ℝ)^216 := calc
    _ = (Real.exp 1)^216 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le SieveDyadic.exp_bounds.2 _
  unfold ShortTail.fee
  apply (div_le_div_iff₀ (by positivity) (pow_pos hb₀ _)).2
  calc
    _ ≤ (4 : ℝ)^216 * (4 : ℝ)^(2000*v) :=
      mul_le_mul h216 hpow (pow_nonneg hb₀.le _) (by positivity)
    _ = _ := by rw [depth, pow_add, one_mul]

set_option maxHeartbeats 850000 in
theorem width {b d v : ℕ} (hv : 1 ≤ v) (hvD : 10^9*d ≤ v) (hlo : v^4 ≤ b)
    (hhi : b ≤ 2^(4*v)) :
    2 * TwistPrice.width (10000*d) b *
      Real.log (↑((2^v)^(2*depth v+4) : ℕ) : ℝ) ≤ Real.log 2 := by
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hb : 1 ≤ b := (Nat.one_le_pow _ _ hv).trans hlo
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hloR : (v : ℝ)^4 ≤ b := by exact_mod_cast hlo
  have hvDR : (720000000 : ℝ)*d ≤ v := by
    exact_mod_cast (show 720000000*d ≤ v from
      (Nat.mul_le_mul_right d (by decide : 720000000 ≤ 10^9)).trans hvD)
  have hhiR : (b : ℝ) ≤ (2 : ℝ)^(4*v) := by exact_mod_cast hhi
  have hlogB₀ : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  have hlogB : Real.log b ≤ 4*(v : ℝ) := calc
    _ ≤ Real.log ((2 : ℝ)^(4*v)) := Real.log_le_log hb₀ hhiR
    _ = (4*(v : ℝ))*Real.log 2 := by rw [Real.log_pow]; push_cast; norm_num
    _ ≤ _ := mul_le_of_le_one_right (by positivity) SieveDyadic.log_bounds.2
  let J := Real.log (↑((2^v)^(2*depth v+4) : ℕ) : ℝ)
  have hJ₀ : 0 ≤ J := by
    unfold J
    push_cast
    apply Real.log_nonneg
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hr : (↑(2*depth v+4 : ℕ) : ℝ) ≤ 4500*(v : ℝ) := by
    exact_mod_cast (show 2*depth v+4 ≤ 4500*v by unfold depth; omega)
  have hJ : J ≤ 4500*(v : ℝ)^2 := calc
    _ = (↑(2*depth v+4 : ℕ) : ℝ) * Real.log (↑(2^v : ℕ) : ℝ) := by
      unfold J
      rw [Nat.cast_pow, Real.log_pow]
    _ ≤ (4500*(v : ℝ)) * v :=
      mul_le_mul hr (log_cutoff v) (Real.log_nonneg (by
        exact_mod_cast (Nat.one_le_pow v 2 (by decide)))) (by positivity)
    _ = _ := by ring
  have hm : 2*(10000*(d : ℝ))*(4*(v : ℝ))*(4500*(v : ℝ)^2) ≤ (b : ℝ)/2 := calc
    _ = ((720000000*(d : ℝ))*(v : ℝ)^3)/2 := by ring
    _ ≤ ((v : ℝ)^4)/2 := by
      rw [show (v : ℝ)^4 = v*(v : ℝ)^3 by rw [pow_succ']]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvDR (by positivity)) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right hloR (by norm_num)
  change 2 * TwistPrice.width (10000*d) b * J ≤ Real.log 2
  unfold TwistPrice.width
  push_cast
  calc
    _ = (2 * (10000*(d : ℝ)) * Real.log b * J) / b := by ring
    _ ≤ (2 * (10000*(d : ℝ)) * (4*(v : ℝ)) * (4500*(v : ℝ)^2)) / b := by
      apply div_le_div_of_nonneg_right _ hb₀.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlogB (by positivity)) hJ hJ₀ (by positivity)
    _ ≤ 1/2 := (div_le_iff₀ hb₀).2 (by linarith only [hm])
    _ ≤ _ := SieveDyadic.log_bounds.1

set_option maxHeartbeats 850000 in
theorem size {b d v : ℕ} (hd : 0 < d) (hv : 1 ≤ v) (hvD : 10^9*d ≤ v)
    (hlo : v^4 ≤ b) (hhi : b ≤ 2^(4*v)) :
    2^v < 2^(b/d) ∧ (2^v)^(2*depth v+5)*(196*v)*b^1000 ≤ 2^(b/d) := by
  have hroom : 8633*v^2 ≤ b/d := (Nat.le_div_iff_mul_le hd).2 (calc
    _ = (8633*d)*v^2 := by ring
    _ ≤ v*v^2 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d (by decide : 8633 ≤ 10^9)).trans hvD)
    _ = v^3 := by ring
    _ ≤ v^4 := Nat.pow_le_pow_right hv (by decide)
    _ ≤ _ := hlo)
  have hsmall : v < 8633*v^2 := by
    have hv₂ : v ≤ v^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact hv₂.trans_lt (by nlinarith only [show 1 ≤ v^2 by exact Nat.one_le_pow _ _ hv])
  refine ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (hsmall.trans_le hroom), ?_⟩
  have hb' : b^1000 ≤ 2^(4000*v) := calc
    _ ≤ (2^(4*v))^1000 := Nat.pow_le_pow_left hhi _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  calc
    _ ≤ (2^v)^(2*depth v+5) * 2^(196*v) * 2^(4000*v) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hb'
    _ = 2^(v*(2*depth v+5)+196*v+4000*v) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2^(8633*v^2) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold depth
      have hv₂ : v ≤ v^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      nlinarith only [hv₂]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hroom

end BPSW.BalanceDepth
end

/- Adapted from BPSW.BalanceScale in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.BalanceScale

set_option maxHeartbeats 850000 in
theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := BoxDyadic.bits s m
      let v := SlotCut.index s m
      let w := SlotCut.W s m
      ∃ r : ℕ, Even r ∧ 1 < w ∧ 10^6 ≤ v ∧
        ShortTail.fee r ≤ 1/(b : ℝ)^1000 ∧
        2 * TwistPrice.width (10000*d) b * Real.log (↑(w^(2*r+4) : ℕ) : ℝ) ≤ Real.log 2 ∧
        ∀ H : ℕ, 2^(b/d) ≤ H →
          w < H ∧ (↑(w^(2*r+4) : ℕ) : ℝ)*w/MassClass.V w ≤ (H : ℝ)/(b : ℝ)^1000 := by
  let T := max (10^6 : ℕ) (10^9*d)
  filter_upwards [eventually_ge_atTop (T^4)] with m hm
  let b := BoxDyadic.bits s m
  let v := SlotCut.index s m
  let w := SlotCut.W s m
  let r := BalanceDepth.depth v
  have hs₀ : 0 < s := by omega
  have hmb : m ≤ b := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hT : T ≤ v := (SlotCut.root s m T).mpr (hm.trans hmb)
  have hvM : 10^6 ≤ v := (le_max_left _ _).trans hT
  have hvD : 10^9*d ≤ v := (le_max_right _ _).trans hT
  have hv : 1 ≤ v := by omega
  have hlo : v^4 ≤ b := (SlotCut.root s m v).mp le_rfl
  have hhi' : b < (v+1)^4 := by
    apply lt_of_not_ge
    intro hh
    have hv' : v+1 ≤ v := (SlotCut.root s m (v+1)).mpr hh
    omega
  have hhi : b ≤ 2^(4*v) := hhi'.le.trans (by
    rw [mul_comm 4 v, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)
  have hb : 0 < b := (Nat.pow_pos (by omega : 0 < v)).trans_le hlo
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hw : 1 < w := by
    change 1 < 2^v
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (by omega : 0 < v)
  refine ⟨r, BalanceDepth.depth_even v, hw, hvM, BalanceDepth.fee hb hhi,
    BalanceDepth.width hv hvD hlo hhi, ?_⟩
  intro H hH
  obtain ⟨hwH, hsize⟩ := BalanceDepth.size (by omega : 0 < d) hv hvD hlo hhi
  refine ⟨hwH.trans_le hH, ?_⟩
  have hnum : w^(2*r+4)*w*(196*v)*b^1000 ≤ H := by
    rw [← pow_succ]
    exact hsize.trans hH
  have hnumR : (↑(w^(2*r+4) : ℕ) : ℝ)*w*(196*(v : ℝ))*(b : ℝ)^1000 ≤ H := by
    exact_mod_cast hnum
  have hVinv : 1/MassClass.V w ≤ 196*(v : ℝ) := by
    have h := (SlotEuler.upper hw).2
    have hlog : Real.log (w : ℝ) ≤ v := BalanceDepth.log_cutoff v
    have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
    linarith only [h, hlog, hvR]
  calc
    _ = ((↑(w^(2*r+4) : ℕ) : ℝ)*w)*(1/MassClass.V w) := by ring
    _ ≤ ((↑(w^(2*r+4) : ℕ) : ℝ)*w)*(196*(v : ℝ)) :=
      mul_le_mul_of_nonneg_left hVinv (by positivity)
    _ ≤ _ := (le_div_iff₀ (pow_pos hbR _)).2 hnumR

end BPSW.BalanceScale
end

/- Adapted from BPSW.BalanceTerms in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.BalanceTerms

open BPSW.BalanceWave BPSW.ShortJoin BPSW.MasterCrt

variable {q M : ℕ} {χ : DirichletCharacter ℂ q} {A : Family} {δ : ℝ} {z : ℂ}

set_option maxHeartbeats 850000 in
private theorem wave_diff {n : ℕ} (hn : 0 < n) :
    HasDerivAt (fun y => wave χ y n) (wave χ z n * -↑(Real.log n)) z := by
  simp only [wave,if_neg hn.ne']
  have h := ((((hasDerivAt_id' z).neg).mul_const (↑(Real.log n):ℂ)).cexp).const_mul
    (χ (n : ZMod q))
  simpa only [Pi.neg_apply,neg_one_mul,mul_assoc] using! h

set_option maxHeartbeats 850000 in
theorem diff (hp : ∀ F ∈ A, Primes F) :
    HasDerivAt (poly A χ)
      (∑ F ∈ A, (-1:ℂ)^F.card * (wave χ z (modulus F) * -↑(Real.log (modulus F)))) z := by
  exact HasDerivAt.fun_sum (A := fun F y => (-1:ℂ)^F.card * wave χ y (modulus F))
    (fun F hF => (wave_diff (Finset.prod_pos fun i hi => (hp F hF i hi).pos)).const_mul _)

set_option maxHeartbeats 850000 in
private theorem atom {n : ℕ} (hn : 0 < n) (hu : n ≤ M) (hd : 0 ≤ δ)
    (hm : 2*δ*Real.log M ≤ Real.log 2) (hz : |z.re-1| ≤ 2*δ) :
    ‖wave χ z n‖ ≤ 2*(1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have he : (1-z.re)*Real.log n ≤ Real.log 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hl) (le_trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hn' (Nat.cast_le.mpr hu))
        (by positivity : 0 ≤ 2*δ)) hm)
    linarith only [(abs_le.mp hz).1]
  rw [wave,if_neg hn.ne',norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.neg_re,mul_one_div,le_div_iff₀ hn']
  calc
    _ = Real.exp ((1-z.re)*Real.log n) := by
      rw [show (1-z.re)*Real.log n = -z.re*Real.log n + Real.log n by ring,
        Real.exp_add,Real.exp_log hn']
    _ ≤ _ := (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (by norm_num))

set_option maxHeartbeats 850000 in
theorem bound (hp : ∀ F ∈ A, Primes F) (hu : level A M) (hd : 0 ≤ δ)
    (hm : 2*δ*Real.log M ≤ Real.log 2) (hz : |z.re-1| ≤ 2*δ) :
    ‖poly A χ z‖ ≤ 2*∑ F ∈ A, 1/(modulus F:ℝ) ∧
    ‖deriv (poly A χ) z‖ ≤ 2*∑ F ∈ A, ShortLogMoment.value F := by
  have ha (F) (hF : F ∈ A) := atom (χ:=χ) (n:=modulus F)
    (Finset.prod_pos fun i hi => (hp F hF i hi).pos) (hu F hF) hd hm hz
  constructor
  · rw [poly,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F hF => ?_)
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact ha F hF
  rw [(diff hp).deriv,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F hF => ?_)
  have hf : 0 < modulus F := Finset.prod_pos fun i hi => (hp F hF i hi).pos
  have hl := Real.log_nonneg (show (1:ℝ) ≤ modulus F by exact_mod_cast hf)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_of_nonneg hl,ShortLogMoment.value]
  exact (mul_le_mul_of_nonneg_right (ha F hF) hl).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem slope {g : ℂ → ℂ} {B : ℝ} (hg : Differentiable ℂ g)
    (hu : ∀ x : ℂ, |x.re-1| ≤ 2*δ → ‖deriv g x‖ ≤ B) (hz : |z.re-1| ≤ 2*δ) :
    ‖dslope g 1 z‖ ≤ B := by
  by_cases hn : z = 1
  · subst z
    rw [dslope_same]
    exact hu _ hz
  let S := {x : ℂ | |x.re-1| ≤ 2*δ}
  have hs : Convex ℝ S := by
    intro x hx y hy a b ha hb he
    change |x.re-1| ≤ 2*δ at hx
    change |y.re-1| ≤ 2*δ at hy
    change |(a • x + b • y).re - 1| ≤ 2*δ
    rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,
      show a*x.re+b*y.re-1 = a*(x.re-1)+b*(y.re-1) by linarith]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,he,one_mul])
  have ho : (1:ℂ) ∈ S := by
    simpa [S] using (abs_nonneg _).trans hz
  rw [dslope_of_ne _ hn,slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  exact hs.norm_image_sub_le_of_norm_deriv_le (fun x _ => hg x) hu ho hz

end BPSW.BalanceTerms
end

/- Adapted from BPSW.BalanceMoments in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.BalanceMoments

variable {b v w M : ℕ} (a : ShortPair.Pack (PrimeMask.mask 1 w) M w)

set_option maxHeartbeats 850000 in
theorem raw (hv : 1 ≤ v) (hw : w = 2^v) :
    1/MassClass.V w ≤ 196*(v : ℝ) ∧
    (∑ F ∈ a.U, 1/(modulus F : ℝ)) ≤ 98*(v : ℝ) ∧
    (∑ F ∈ a.U, ShortLogMoment.value F) ≤ 2352*(v : ℝ)^2 := by
  let S := PrimeMask.mask 1 w
  have hw₁ : 1 < w := by
    rw [hw]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (show 0 < v from hv)
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv₀ : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hlog : Real.log w ≤ v := by
    rw [hw, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right hv₀ SieveDyadic.log_bounds.2
  have hp : Primes S := PrimeMask.prime 1 w
  have hle (p : ℕ) (h : p ∈ S) : p ≤ w := (PrimeMask.mem.mp h).2.1
  have hsubset : a.U ⊆ S.powerset := fun _ h => Finset.mem_powerset.mpr (a.iu _ h)
  have hV : 1/MassClass.V w ≤ 196*(v : ℝ) := by
    linarith only [(SlotEuler.upper hw₁).2, hlog, hvR]
  have hmass : ShortLogMoment.mass S ≤ 98*(v : ℝ) := by
    linarith only [ShortTruncate.mertens hw₁ hp hle, hlog, hvR]
  have hcost : ShortLogMoment.cost S ≤ 24*(v : ℝ) :=
    (ShortLogSum.bound w hw₁.le S hp hle).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  refine ⟨hV, ?_, ?_⟩
  · rw [ShortLogMoment.total] at hmass
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)).trans hmass
  · calc
      _ ≤ ∑ F ∈ S.powerset, ShortLogMoment.value F := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset fun F hF _ => ?_
        have hprod : 1 ≤ modulus F :=
          Finset.prod_pos fun p hp' => (hp p (Finset.mem_powerset.mp hF hp')).pos
        unfold ShortLogMoment.value
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hprod)) (by positivity)
      _ ≤ ShortLogMoment.cost S * ShortLogMoment.mass S := ShortLogMoment.moment hp
      _ ≤ (24*(v : ℝ)) * (98*(v : ℝ)) :=
        mul_le_mul hcost hmass (ShortLogMoment.pos _) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem bounds (hv : 10^6 ≤ v) (hb : v^4 ≤ b) (hw : w = 2^v) :
    1/MassClass.V w ≤ (b : ℝ) ∧
    (2 * (∑ F ∈ a.U, 1/(modulus F : ℝ))) / MassClass.V w ≤ (b : ℝ) ∧
    (2 * (∑ F ∈ a.U, ShortLogMoment.value F)) / MassClass.V w ≤ (b : ℝ) := by
  have hv₁ : 1 ≤ v := by omega
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv₁
  have hvL : (921984 : ℝ) ≤ v := by exact_mod_cast (show 921984 ≤ v by omega)
  have hv₀ : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hbR : (v : ℝ)^4 ≤ b := by exact_mod_cast hb
  obtain ⟨hV, hmass, hlog⟩ := raw a hv₁ hw
  have hw₁ : 1 < w := by
    rw [hw]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (show 0 < v from hv₁)
  have hV₀ : 0 ≤ 1/MassClass.V w := div_nonneg zero_le_one (SlotEuler.upper hw₁).1.le
  have hbig : 921984*(v : ℝ)^3 ≤ b := by
    exact (mul_le_mul_of_nonneg_right hvL (by positivity)).trans
      (by rw [← pow_succ']; exact hbR)
  have hsmall : (v : ℝ) ≤ (v : ℝ)^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hvR (by decide : 1 ≤ 3))
  have hmiddle : (v : ℝ)^2 ≤ (v : ℝ)^3 := pow_le_pow_right₀ hvR (by decide : 2 ≤ 3)
  refine ⟨hV.trans ((mul_le_mul (by norm_num) hsmall hv₀ (by norm_num)).trans hbig), ?_, ?_⟩
  · calc
      _ = (2 * (∑ F ∈ a.U, 1/(modulus F : ℝ))) * (1/MassClass.V w) := by ring
      _ ≤ (2*(98*(v : ℝ)))*(196*(v : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num)) hV hV₀ (by positivity)
      _ = 38416*(v : ℝ)^2 := by ring
      _ ≤ 921984*(v : ℝ)^3 := mul_le_mul (by norm_num) hmiddle (by positivity) (by norm_num)
      _ ≤ _ := hbig
  · calc
      _ = (2 * (∑ F ∈ a.U, ShortLogMoment.value F)) * (1/MassClass.V w) := by ring
      _ ≤ (2*(2352*(v : ℝ)^2))*(196*(v : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) hV hV₀ (by positivity)
      _ = 921984*(v : ℝ)^3 := by ring
      _ ≤ _ := hbig

end BPSW.BalanceMoments
end

/- Adapted from BPSW.BalancePoly in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.BalancePoly

open BPSW.BalanceWave BPSW.ShortJoin BPSW.MasterCrt BPSW.ShortPair BPSW.BalancePack
open BPSW.PrimeModel BPSW.BalanceStrip BPSW.BalanceMass DirichletCharacter

variable {b D q v w M : ℕ} [NeZero q] (a : Pack (PrimeMask.mask 1 w) M w)
  {χ : DirichletCharacter ℂ q}

set_option maxHeartbeats 850000 in
noncomputable def A (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  BalanceWave.poly a.U χ z / (eval a.U inv:ℂ)

set_option maxHeartbeats 850000 in
private theorem primes (F) (hF : F ∈ a.U) : Primes F :=
  fun i hi => PrimeMask.prime 1 w i (a.iu F hF hi)

set_option maxHeartbeats 850000 in
theorem eval_one (hχ : χ.IsPrimitive) (he : χ = 1) :
    BalanceWave.poly a.U χ 1 = (eval a.U inv:ℂ) := by
  have hq : q = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp he)
  subst q
  rw [BalanceWave.poly,eval,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hd : 0 < modulus F := Finset.prod_pos fun i hi => (primes a F hF i hi).pos
  have ht : (∏ i ∈ F, inv i) = 1/(modulus F:ℝ) := by
    change (∏ i ∈ F, 1/(i:ℝ)) = _
    rw [Finset.prod_div_distrib,Finset.prod_const_one,modulus,Nat.cast_prod]
  rw [Finset.prod_neg,ht,wave,if_neg hd.ne',Subsingleton.eq_one (modulus F:ZMod 1),
    map_one,one_mul,neg_one_mul,Complex.exp_neg,← Complex.ofReal_exp,
    Real.exp_log (by positivity)]
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem expands (χ : DirichletCharacter ℂ q) :
    Expands χ (smooth a) (A a χ) := by
  intro z hz
  have h := (BalanceWave.finite χ (primes a) hz).mul_right (eval a.U inv:ℂ)⁻¹
  rw [show A a χ z * LFunction χ z =
    BalanceWave.poly a.U χ z * LFunction χ z * (eval a.U inv:ℂ)⁻¹ by unfold A; ring]
  refine h.congr_fun ?_
  intro n
  unfold smooth
  rw [Complex.ofReal_div]
  ring

set_option maxHeartbeats 850000 in
theorem poly (hχ : χ.IsPrimitive) (ha : ShortRange.Valid a) (hw : 1 < w)
    (hv : 10^6 ≤ v) (hb : v^4 ≤ b) (hw' : w = 2^v)
    (hd : 0 ≤ TwistPrice.width D b)
    (hm : 2*TwistPrice.width D b*Real.log M ≤ Real.log 2) :
    Poly D b χ (A a χ) := by
  have hV := (SlotEuler.upper hw).1
  have hl := lower a ha
  have hQ := hV.trans_le hl
  have hQ' : (eval a.U inv:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  obtain ⟨_,h₁,h₂⟩ := BalanceMoments.bounds a hv hb hw'
  have hu {x Y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ Y) (hy : Y/MassClass.V w ≤ (b:ℝ)) :
      x / ‖(eval a.U inv:ℂ)‖ ≤ (b:ℝ) := by
    rw [Complex.norm_real,Real.norm_of_nonneg hQ.le]
    exact (div_le_div_of_nonneg_left hx hV hl).trans
      ((div_le_div_of_nonneg_right hxy hV.le).trans hy)
  have he (z : ℂ) := (BalanceTerms.diff (χ:=χ) (z:=z) (primes a)).div_const (eval a.U inv:ℂ)
  have hf : Differentiable ℂ (A a χ) := fun z => (he z).differentiableAt
  refine ⟨hf,fun h => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · rw [A,eval_one a hχ h,div_self hQ']
  · rw [A,norm_div]
    exact hu (norm_nonneg _) (BalanceTerms.bound (primes a) a.lu hd hm hz).1 h₁
  refine BalanceTerms.slope hf (fun z hz => ?_) hz
  change ‖deriv (fun y => BalanceWave.poly a.U χ y / (eval a.U inv:ℂ)) z‖ ≤ _
  rw [(he z).deriv,← (BalanceTerms.diff (χ:=χ) (z:=z) (primes a)).deriv,norm_div]
  exact hu (norm_nonneg _) (BalanceTerms.bound (primes a) a.lu hd hm hz).2 h₂

end BPSW.BalancePoly
end

/- Adapted from BPSW.PerronScale in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.PerronScale

set_option maxHeartbeats 850000 in
private theorem log_height {b d H : ℕ} (hd : 0 < d) (hb : 2*d ≤ b)
    (hH : 2^(b/d) ≤ H) : (b:ℝ)/(4*(d:ℝ)) ≤ Real.log H := by
  let k := b/d
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hrem : b < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  have hbk : b ≤ 2*d*k := calc
    _ ≤ (k+1)*d := hrem.le
    _ ≤ (2*k)*d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hbkR : (b:ℝ) ≤ 2*(d:ℝ)*(k:ℝ) := by exact_mod_cast hbk
  calc
    _ ≤ (k:ℝ)/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hbkR]
    _ = (k:ℝ)*(1/2) := by ring
    _ ≤ (k:ℝ)*Real.log 2 := mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1 (Nat.cast_nonneg _)
    _ = Real.log (↑((2:ℕ)^k):ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast hH)

set_option maxHeartbeats 850000 in
theorem eventual {d : ℕ} (hd : 8 ≤ d) :
    ∀ᶠ b : ℕ in atTop,
      let δ := TwistPrice.width (10000*d) b
      2 ≤ b ∧ 1/(b:ℝ) ≤ δ ∧ δ ≤ 1/4 ∧
        ∀ H : ℕ, 2^(b/d) ≤ H → 1000*Real.log b ≤ δ*Real.log H ∧ b^1000 ≤ H := by
  let D := 10000*d
  have hd₀ : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd₀
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  filter_upwards [TwistBudget.eventual D hD, eventually_ge_atTop (2*d)] with b hbudget hbD
  have hb : 2 ≤ b := by omega
  have hbR : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  change 2 ≤ Real.log b ∧ (TwistPrice.radius D b)^2*(b:ℝ) ≤ 1 at hbudget
  obtain ⟨hl, hRcap⟩ := hbudget
  let δ := TwistPrice.width D b
  let R := TwistPrice.radius D b
  change 2 ≤ b ∧ 1/(b:ℝ) ≤ δ ∧ δ ≤ 1/4 ∧
    ∀ H : ℕ, 2^(b/d) ≤ H → 1000*Real.log b ≤ δ*Real.log H ∧ b^1000 ≤ H
  obtain ⟨hδ₀, hRlo, _, _, _⟩ := TwistPrice.size hD hb hl
  change 0 < δ at hδ₀
  change 101*(2000*δ) < R at hRlo
  have h4 : 4*δ ≤ R := by linarith only [hRlo, hδ₀]
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num) hδ₀.le).trans h4
  have hRsq : R^2 ≤ 1 := (le_mul_of_one_le_right (sq_nonneg R) hb₁).trans hRcap
  have hR₁ : R ≤ 1 := (sq_le_sq₀ hR₀ (show (0:ℝ) ≤ 1 by norm_num)).mp (by simpa only [one_pow] using hRsq)
  have hδ₁ : δ ≤ 1/4 := by linarith only [h4, hR₁]
  have hl₀ : 0 ≤ Real.log b := (by norm_num : (0:ℝ) ≤ 2).trans hl
  have hδlo : 1/(b:ℝ) ≤ δ := by
    apply (div_le_iff₀ hbR).mpr
    calc
      _ ≤ Real.log b := by linarith only [hl]
      _ ≤ (D:ℝ)*Real.log b := le_mul_of_one_le_left hl₀ hDR
      _ = δ*(b:ℝ) := (div_mul_cancel₀ _ hbR.ne').symm
  refine ⟨hb, hδlo, hδ₁, ?_⟩
  intro H hH
  have hlog := log_height hd₀ hbD hH
  have hscale : δ*((b:ℝ)/(4*(d:ℝ))) = 2500*Real.log b := calc
    _ = ((D:ℝ)*Real.log b)/(4*(d:ℝ)) := by
      unfold δ TwistPrice.width
      rw [← mul_div_assoc, div_mul_cancel₀ _ hbR.ne']
    _ = _ := by
      apply (div_eq_iff (by positivity : 4*(d:ℝ) ≠ 0)).mpr
      dsimp [D]
      push_cast
      ring
  have hdec : 1000*Real.log b ≤ δ*Real.log H := calc
    _ ≤ 2500*Real.log b := mul_le_mul_of_nonneg_right (by norm_num) hl₀
    _ = δ*((b:ℝ)/(4*(d:ℝ))) := hscale.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hδ₀.le
  refine ⟨hdec, ?_⟩
  have hlog₀ : 0 ≤ Real.log H := (div_nonneg hbR.le (by positivity)).trans hlog
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H from (Nat.pow_pos (by decide : 0 < 2)).trans_le hH)
  have he := Real.exp_le_exp.mpr (hdec.trans
    (mul_le_of_le_one_left hlog₀ (hδ₁.trans (by norm_num : (1:ℝ)/4 ≤ 1))))
  rw [show (1000:ℝ) = ↑(1000:ℕ) by norm_num, Real.exp_nat_mul,
    Real.exp_log hbR, Real.exp_log hH₀] at he
  exact_mod_cast he

end BPSW.PerronScale
end

/- Adapted from BPSW.SignedClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignedClass

open DirichletCharacter

set_option maxHeartbeats 850000 in
theorem bound {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ) (x : ZMod q)
    (hu : ∀ n ∈ S, w n ≠ 0 → n.Coprime q) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ f : ℕ, ∀ [NeZero f], f ∣ q → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ‖∑ n ∈ S, w n * χ n‖ ≤ R) :
    ‖∑ n ∈ S with (↑(n:ℕ):ZMod q) = x, w n‖ ≤ R := by
  by_cases hx : IsUnit x
  · have hb (χ : DirichletCharacter ℂ q) : ‖∑ n ∈ S, w n * χ n‖ ≤ R := by
      have hd := χ.conductor_dvd_level
      haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
      refine le_trans (le_of_eq ?_) (h χ.conductor hd _ χ.primitiveCharacter_isPrimitive)
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hw : w n = 0
      · simp [hw]
      have he := χ.primitiveCharacter_apply_of_isCoprime
        (Nat.isCoprime_iff_coprime.mpr (hu n hn hw))
      simp only [Int.cast_natCast] at he
      rw [he]
    have he : (q.totient:ℂ) * (∑ n ∈ S with (↑(n:ℕ):ZMod q) = x, w n) =
        ∑ χ : DirichletCharacter ℂ q, χ x⁻¹ * ∑ n ∈ S, w n * χ n := by
      simp only [Finset.sum_filter,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      have he' := sum_char_inv_mul_char_eq ℂ hx (↑(n:ℕ):ZMod q)
      calc
        _ = w n * (∑ χ : DirichletCharacter ℂ q, χ x⁻¹ * χ n) := by
          simp only [he',show (x = (n:ZMod q)) ↔ (↑n = x) from eq_comm]
          split <;> ring
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun χ _ => by ring
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)) :
      (0:ℝ) < q.totient)
    rw [← Complex.norm_natCast (q.totient),← norm_mul,he]
    refine (norm_sum_le _ _).trans ?_
    have ht (χ : DirichletCharacter ℂ q) :
        ‖χ x⁻¹ * ∑ n ∈ S, w n * χ n‖ ≤ R := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hb χ)
    refine (Finset.sum_le_sum fun χ _ => ht χ).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card,
      card_eq_totient_of_hasEnoughRootsOfUnity,Complex.norm_natCast]
  · have hz (n : ℕ) (hn : n ∈ S.filter (fun n => (↑(n:ℕ):ZMod q) = x)) : w n = 0 := by
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hn
      by_contra ht
      exact hx (he ▸ (ZMod.isUnit_iff_coprime n q).mpr (hu n hs ht))
    rw [Finset.sum_eq_zero hz,norm_zero]
    exact hR

end BPSW.SignedClass
end

