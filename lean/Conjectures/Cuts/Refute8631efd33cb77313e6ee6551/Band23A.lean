import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band22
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
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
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


/- Upstream section MarginExchange. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginExchange

open FiveCycle.FreezeBound FiveCycle.FreezeFixed FiveCycle.ShiftTriangle FiveCycle.MarginCut
open FiveCycle.MassBox FiveCycle.MassData FiveCycle.SlotCut FiveCycle.SlotCenter FiveCycle.BoxDyadic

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

end FiveCycle.MarginExchange
end

/- Upstream section StairExchange. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.StairExchange

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.SlotCut FiveCycle.SlotCenter FiveCycle.BoxDyadic
open FiveCycle.ShiftTriangle FiveCycle.StairTriangle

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

end FiveCycle.StairExchange
end

/- Upstream section TwistTarget. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistTarget

open DirichletCharacter Filter FiveCycle.TwistPrice FiveCycle.BoxDyadic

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

end FiveCycle.TwistTarget
end

/- Upstream section PerronRect. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronRect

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

end FiveCycle.PerronRect
end

/- Upstream section PerronKernel. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronKernel

open Complex MeasureTheory FiveCycle.PerronRect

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

end FiveCycle.PerronKernel
end

/- Upstream section PerronSwap. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronSwap

open Complex MeasureTheory FiveCycle.PerronRect FiveCycle.PerronKernel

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

end FiveCycle.PerronSwap
end

/- Upstream section PerronDistance. -/
section
namespace FiveCycle.PerronDistance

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

end FiveCycle.PerronDistance
end

/- Upstream section PerronRight. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronRight

open Complex FiveCycle.PerronRect FiveCycle.PerronKernel FiveCycle.PerronDistance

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

end FiveCycle.PerronRight
end

/- Upstream section PerronMove. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronMove

open Complex FiveCycle.PerronRight FiveCycle.PerronDistance FiveCycle.PerronRect FiveCycle.PerronKernel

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

end FiveCycle.PerronMove
end

/- Upstream section BalanceStrip. -/
section
open scoped BigOperators Classical

namespace FiveCycle.BalanceStrip

open DirichletCharacter FiveCycle.TwistRegular FiveCycle.TwistTarget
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

end FiveCycle.BalanceStrip
end

/- Upstream section BalanceMass. -/
section
open scoped BigOperators Classical

namespace FiveCycle.BalanceMass

open scoped ArithmeticFunction
open Filter DirichletCharacter FiveCycle.SieveZero FiveCycle.BalanceWave FiveCycle.BalanceStrip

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

end FiveCycle.BalanceMass
end

/- Upstream section PerronExp. -/
section
namespace FiveCycle.PerronExp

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

end FiveCycle.PerronExp
end

/- Upstream section PerronMirror. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronMirror

open Complex MeasureTheory FiveCycle.PerronRect FiveCycle.PerronKernel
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

end FiveCycle.PerronMirror
end

/- Upstream section PerronOrigin. -/
section
open MeasureTheory

namespace FiveCycle.PerronOrigin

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

end FiveCycle.PerronOrigin
end

/- Upstream section PerronSharp. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronSharp

open Complex MeasureTheory FiveCycle.PerronRect FiveCycle.PerronKernel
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

end FiveCycle.PerronSharp
end

/- Upstream section PerronCost. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronCost

open FiveCycle.PerronRight FiveCycle.PerronDistance FiveCycle.PerronRect FiveCycle.PerronKernel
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

end FiveCycle.PerronCost
end

/- Upstream section PerronHeight. -/
section
namespace FiveCycle.PerronHeight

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

end FiveCycle.PerronHeight
end

/- Upstream section PerronHalf. -/
section
open scoped BigOperators

namespace FiveCycle.PerronHalf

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

end FiveCycle.PerronHalf
end

/- Upstream section PerronEnvelope. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PerronEnvelope

open FiveCycle.PerronRight FiveCycle.PerronDistance FiveCycle.PerronRect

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

end FiveCycle.PerronEnvelope
end
