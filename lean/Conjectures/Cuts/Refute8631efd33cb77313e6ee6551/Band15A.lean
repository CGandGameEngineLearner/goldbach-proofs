import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band14
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Permutation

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


/- Upstream section SieveDerivative. -/
section
open scoped BigOperators Classical  ArithmeticFunction
open LSeries DirichletCharacter FiveCycle.SievePeak FiveCycle.SieveZero

namespace FiveCycle.SieveDerivative

variable {q : ℕ} [NeZero q] {d : ℝ}

set_option maxHeartbeats 600000 in
noncomputable def atom (χ : DirichletCharacter ℂ q) (g : ℕ → ℝ) (n : ℕ) :=
  (g n : ℂ) * (↑((n:ℝ)⁻¹) * (Λ n : ℂ) * χ (n : ZMod q))

set_option maxHeartbeats 600000 in
theorem summable (χ : DirichletCharacter ℂ q) (hd : 0 < d) (m : ℕ) :
    ∃ z : ℂ, HasSum (atom χ (kernel d m)) z ∧
      ‖z‖ = ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ := by
  let f := (fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))
  have hs : 1 < (center d).re := by simp [center,hd]
  have ha : abscissaOfAbsConv f ≤ ((1:ℝ) : EReal) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      LSeriesSummable_twist_vonMangoldt χ (by simpa using hy)
  have he := ha.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  have h : (fun s => -logDeriv (LFunction χ) s) =ᶠ[nhds (center d)] LSeries f := by
    have hu : {s : ℂ | 1 < s.re} ∈ nhds (center d) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hu] with s h'
    unfold f
    rw [LSeries_twist_vonMangoldt_eq χ h',logDeriv_apply,
      deriv_LFunction_eq_deriv_LSeries χ h',LFunction_eq_LSeries χ h',neg_div]
  refine ⟨LSeries (logMul^[m] f) (center d),?_,?_⟩
  · have hh : LSeriesSummable (logMul^[m] f) (center d) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [absicssaOfAbsConv_logPowMul])
    refine hh.hasSum.congr_fun ?_
    intro n
    by_cases hn : n = 0
    · simp [hn,atom]
    have ht := SieveTaylor.log_term f (1+d) m (Nat.pos_of_ne_zero hn)
    rw [Complex.ofReal_add, Complex.ofReal_one] at ht
    unfold center atom
    rw [ht]
    unfold f kernel
    rw [add_mul, one_mul,Real.exp_add,Real.exp_log (by positivity)]
    simp only [Pi.mul_apply,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_inv]
    ring
  · have hh := congrArg (fun z : ℂ => ‖z‖) (h.iteratedDeriv_eq m)
    rw [iteratedDeriv_fun_neg,LSeries_iteratedDeriv m he] at hh
    simpa using hh.symm

set_option maxHeartbeats 600000 in
theorem scaled (χ : DirichletCharacter ℂ q) (hd : 0 < d) (m : ℕ)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ z : ℂ, HasSum (atom χ (fun n => A * kernel d m n)) z ∧
      ‖z‖ = A * ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ := by
  obtain ⟨z,hz,he⟩ := summable χ hd m
  refine ⟨(A:ℂ)*z,(hz.mul_left (A:ℂ)).congr_fun ?_,?_⟩
  · intro n
    simp only [atom,Complex.ofReal_mul,mul_assoc]
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hA,he]

end FiveCycle.SieveDerivative
end

/- Upstream section SievePhi. -/
section
namespace FiveCycle.SievePhi

set_option maxHeartbeats 600000 in
noncomputable def phi (v : ℝ) := v * Real.exp (1-v)

set_option maxHeartbeats 600000 in
theorem bound {v : ℝ} (hv : 0 ≤ v) : 0 ≤ phi v ∧ phi v ≤ 1 := by
  refine ⟨mul_nonneg hv (Real.exp_pos _).le, ?_⟩
  have he : v ≤ Real.exp (v-1) := by linarith [Real.add_one_le_exp (v-1)]
  calc
    phi v ≤ Real.exp (v-1) * Real.exp (1-v) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show v-1+(1-v)=0 by ring, Real.exp_zero]

set_option maxHeartbeats 600000 in
private theorem log_bound {v : ℝ} (hv : 0 < v) :
    Real.log v ≤ v-1-((v-1)/(v+1))^2 := by
  let a := (v+1)/2
  let z := 4*v/(v+1)^2
  have hDen : 0 < v+1 := by linarith
  have ha : 0 < a := div_pos hDen (by norm_num)
  have hz : 0 < z := div_pos (mul_pos (by norm_num) hv) (pow_pos hDen _)
  have hProd : a^2*z = v := by
    dsimp only [a,z]
    field_simp
    ring
  have hLog : Real.log v = 2 * Real.log a + Real.log z := by
    rw [← hProd, Real.log_mul (pow_ne_zero _ ha.ne') hz.ne', Real.log_pow]
    norm_num
  have hZ : z-1 = -((v-1)/(v+1))^2 := by
    dsimp only [z]
    field_simp
    ring
  have hA : 2*a = v+1 := by dsimp only [a]; ring
  linarith only [hLog, hZ, hA, Real.log_le_sub_one_of_pos ha, Real.log_le_sub_one_of_pos hz]

set_option maxHeartbeats 600000 in
private theorem tail_ratio {u H x : ℝ} (hu : 0 < u) (hH : 0 < H) (hx : 0 ≤ x)
    (hout : x ≤ u-H ∨ u+H ≤ x) :
    (H/(2*u+H))^2 ≤ ((x/u-1)/(x/u+1))^2 := by
  have hDen : 0 < 2*u+H := by linarith
  have hxDen : 0 < x+u := by linarith
  have hFrac : (x/u-1)/(x/u+1) = (x-u)/(x+u) := by
    have hvDen : 0 < x/u+1 := by positivity
    field_simp
  rw [hFrac]
  have hNonneg := (div_pos hH hDen).le
  rcases hout with hl | hr
  · have hleft : H/(2*u+H) ≤ (u-x)/(x+u) := by
      calc
        _ ≤ H/(x+u) := div_le_div_of_nonneg_left hH.le hxDen (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hxDen.le
    have hNeg : (u-x)/(x+u) = -((x-u)/(x+u)) := by
      rw [← neg_div]
      congr 1
      ring
    simpa only [hNeg, neg_sq] using pow_le_pow_left₀ hNonneg hleft 2
  · apply pow_le_pow_left₀ hNonneg
    apply (div_le_div_iff₀ hDen hxDen).2
    have hProd : 0 ≤ (2*u)*(x-(u+H)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hr)
    nlinarith only [hProd]

set_option maxHeartbeats 600000 in
theorem tail {u H x : ℝ} (hu : 0 < u) (hH : 0 < H) (hx : 0 ≤ x)
    (hout : x ≤ u-H ∨ u+H ≤ x) (m : ℕ) :
    phi (x/u) ^ (m+1) ≤ phi (x/u) * Real.exp (-(m:ℝ) * (H/(2*u+H))^2) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [phi, pow_succ]
  let v := x/u
  let c := H/(2*u+H)
  have hv : 0 < v := div_pos hx' hu
  have hs : c^2 ≤ ((v-1)/(v+1))^2 := tail_ratio hu hH hx'.le hout
  have hphi : phi v ≤ Real.exp (-(c^2)) := by
    calc
      phi v = Real.exp (Real.log v + (1-v)) := by rw [phi, Real.exp_add, Real.exp_log hv]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [log_bound hv, hs])
  have h0 := (bound hv.le).1
  change phi v ^ (m+1) ≤ phi v * Real.exp (-(m:ℝ) * c^2)
  calc
    _ = phi v * phi v ^ m := pow_succ' _ _
    _ ≤ phi v * (Real.exp (-(c^2)))^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hphi _) h0
    _ = _ := by rw [← Real.exp_nat_mul, show (m:ℝ) * -(c^2) = -(m:ℝ) * c^2 by ring]

end FiveCycle.SievePhi
end

/- Upstream section SieveProfile. -/
section
open scoped BigOperators Classical ArithmeticFunction
open FiveCycle.SievePhi FiveCycle.SievePeak FiveCycle.SieveDerivative FiveCycle.SieveZero

namespace FiveCycle.SieveProfile

variable {q : ℕ} [NeZero q] {u H : ℝ} {m : ℕ}

set_option maxHeartbeats 600000 in
noncomputable def shape (u : ℝ) (m n : ℕ) := phi (Real.log n / u)^m

set_option maxHeartbeats 600000 in
noncomputable def scale (u : ℝ) (m : ℕ) := (Real.exp 1 / u)^m

set_option maxHeartbeats 600000 in
theorem form (u : ℝ) (m n : ℕ) :
    shape u m n = scale u m * kernel (m / u) m n := by
  unfold shape scale phi kernel
  rw [Real.exp_sub,mul_pow,div_pow,div_pow,div_pow,← Real.exp_nat_mul (Real.log n / u),
    show (m:ℝ) * (Real.log n / u) = (m / u) * Real.log n by ring]
  ring

set_option maxHeartbeats 600000 in
theorem good (hu : 0 < u) (m n : ℕ) : 0 ≤ shape u m n ∧ shape u m n ≤ 1 := by
  have hn : 0 ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  obtain ⟨hl,hh⟩ := SievePhi.bound (div_nonneg hn hu.le)
  exact ⟨pow_nonneg hl _,pow_le_one₀ hl hh⟩

set_option maxHeartbeats 600000 in
theorem peak (hu : 0 < u) (hm : 0 < m) (a b : ℕ) :
    SieveInterval.Peak a b (shape u m) := by
  intro i j k hi hij hjk hk
  simp only [form]
  have hs : 0 ≤ scale u m := by unfold scale; positivity
  rw [← mul_min_of_nonneg _ _ hs]
  exact mul_le_mul_of_nonneg_left (SievePeak.peak (by positivity : 0 < (m:ℝ)/u)
    m a b i j k hi hij hjk hk) hs

set_option maxHeartbeats 600000 in
theorem full (χ : DirichletCharacter ℂ q) (hu : 0 < u) (hm : 0 < m) :
    ∃ z : ℂ, HasSum (atom χ (shape u m)) z ∧
      ‖z‖ = scale u m * ‖iteratedDeriv m (logDeriv (DirichletCharacter.LFunction χ))
        (center (m/u))‖ := by
  rw [show shape u m = fun n => scale u m * kernel (m / u) m n from funext (form u m)]
  exact scaled χ (by positivity) _ _ (by unfold scale; positivity)

set_option maxHeartbeats 600000 in
noncomputable def decay (u H : ℝ) (m : ℕ) := Real.exp (-(m:ℝ) * (H/(2*u+H))^2)

set_option maxHeartbeats 600000 in
theorem tail (hu : 0 < u) (hH : 0 < H) (m : ℕ) {n : ℕ} (hn : 0 < n)
    (hout : Real.log n ≤ u-H ∨ u+H ≤ Real.log n) :
    shape u (m+1) n ≤ ((Real.exp 1 / u) * kernel (1/u) 1 n) * decay u H m := by
  refine (SievePhi.tail hu hH (Real.log_nonneg (by exact_mod_cast hn :
    (1:ℝ) ≤ n)) hout m).trans_eq ?_
  have h := form u 1 n
  simp only [shape,scale,pow_one,Nat.cast_one] at h
  rw [h]
  rfl

end FiveCycle.SieveProfile
end

/- Upstream section SieveTail. -/
section
open scoped BigOperators Classical ArithmeticFunction
open FiveCycle.SieveDerivative FiveCycle.SievePeak FiveCycle.SieveProfile
open FiveCycle.SieveTwist FiveCycle.SieveZero

namespace FiveCycle.SieveTail

variable {q : ℕ} {u H : ℝ} {n : ℕ}

set_option maxHeartbeats 600000 in
noncomputable def fee (u H : ℝ) (m : ℕ) :=
  4 * Real.exp 1 * u * decay u H m

set_option maxHeartbeats 600000 in
private theorem compare (hu : 0 < u) (hn : 0 < n) :
    (Real.exp 1 / u * kernel (1/u) 1 n) * ((n:ℝ)⁻¹ * Λ n) ≤
      (4 * Real.exp 1 * u) * mass (1/(2*u)) n := by
  let d := 1/(2*u)
  have hd : 0 < d := by unfold d; positivity
  have he : kernel (1/u) 1 n * (n:ℝ)⁻¹ =
      kernel d 1 n * kernel (1+d) 0 n := by
    unfold kernel
    rw [add_mul,one_mul,Real.exp_add,Real.exp_log (by positivity),
      show 1/u = d+d by unfold d; ring,add_mul,Real.exp_add,pow_zero]
    ring
  have hh : kernel d 1 n ≤ 2*u := by
    simpa [d] using (SievePeak.bound hd 1 hn).2
  calc
    _ = Real.exp 1 / u * (kernel d 1 n * (kernel (1+d) 0 n * Λ n)) := by
      rw [← mul_assoc (kernel d 1 n),← he]
      ring
    _ ≤ Real.exp 1 / u * (2*u * (kernel (1+d) 0 n * Λ n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
        (by unfold kernel; positivity)) (by positivity)
    _ = _ := by unfold mass d; field_simp; ring

set_option maxHeartbeats 600000 in
theorem point (χ : DirichletCharacter ℂ q) (hu : 0 < u) (hH : 0 < H) (m : ℕ)
    (hout : Real.log n ≤ u-H ∨ u+H ≤ Real.log n) :
    ‖atom χ (shape u (m+1)) n‖ ≤ fee u H m * mass (1/(2*u)) n := by
  rcases Nat.eq_zero_or_pos n with h|hn
  · simp [h,atom,mass]
  unfold atom
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (good hu _ _).1,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine (mul_le_mul (SieveProfile.tail hu hH m hn hout)
    (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _))
    (by positivity) ((good hu _ _).1.trans (SieveProfile.tail hu hH m hn hout))).trans ?_
  have hd : 0 ≤ decay u H m := (Real.exp_pos _).le
  unfold fee
  rw [mul_right_comm _ (decay u H m),mul_right_comm _ (decay u H m) (mass _ _)]
  exact mul_le_mul_of_nonneg_right (compare hu hn) hd

set_option maxHeartbeats 600000 in
theorem truncate (χ : DirichletCharacter ℂ q) (hu : 0 < u) (hH : 0 < H) (m : ℕ)
    (hs : SievePage.Small (1/(2*u))) (S : Finset ℕ)
    (hout : ∀ n : ℕ, n ∉ S → Real.log n ≤ u-H ∨ u+H ≤ Real.log n)
    {z : ℂ} (hz : HasSum (atom χ (shape u (m+1))) z) :
    ‖z - ∑ n ∈ S, atom χ (shape u (m+1)) n‖ ≤ fee u H m * (11/10) := by
  let f := atom χ (shape u (m+1))
  let g (n : ℕ) := if n ∈ S then f n else 0
  have he : HasSum g (∑ n ∈ S, f n) := by
    have hh : HasSum g (∑ n ∈ S, g n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => if_neg hn
    rwa [Finset.sum_congr rfl (fun n hn => show g n = f n from if_pos hn)] at hh
  have hp : 0 ≤ fee u H m := by unfold fee decay; positivity
  refine ((hz.sub he).norm_le_of_bounded ((principal hs.pos).mul_left (fee u H m)) ?_).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hs.score_le]) hp)
  intro n
  by_cases hn : n ∈ S
  · have hh := mul_nonneg hp (nonneg hs.pos n)
    simpa [g,f,hn] using hh
  · simp only [g,hn,if_false,sub_zero]
    exact point χ hu hH m (hout n hn)

end FiveCycle.SieveTail
end

/- Upstream section SieveLandau. -/
section
open FiveCycle.SievePage

namespace FiveCycle.SieveLandau

set_option maxHeartbeats 600000 in
noncomputable def scale (R : ℕ) := 1 / (20000 * Real.log R)

set_option maxHeartbeats 600000 in
theorem shrink (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ R : ℕ, B ≤ R → 0 < scale R ∧ scale R < ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (1/ε))
  refine ⟨B,fun R hR => ?_⟩
  have he := hB.trans_le (Nat.cast_le.mpr hR)
  have hy : 0 < (R:ℝ) := (Real.exp_pos _).trans he
  have hl := (Real.lt_log_iff_exp_lt hy).mpr he
  have hlog : 0 < Real.log R := (by positivity : 0 < 1/ε).trans hl
  unfold scale
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have hh := (div_lt_iff₀ hε).mp hl
  linarith

set_option maxHeartbeats 600000 in
private theorem numeric {R : ℕ} (hR : 1000 ≤ R) :
    16*(R:ℝ)^2 ≤ scale R * Real.exp (5 * Real.log R) := by
  have h : (1000:ℝ) ≤ R := by exact_mod_cast hR
  have hp : 0 < (R:ℝ) := by linarith
  have hl := Real.log_pos (show (1:ℝ) < R by linarith)
  have he : Real.exp (5 * Real.log R) = (R:ℝ)^5 := by
    rw [show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
  rw [he,scale,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 16*(R:ℝ)^2 * (20000*R) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.log_le_self hp.le) (by norm_num)) (by positivity)
    _ = 320000*(R:ℝ)^3 := by ring
    _ ≤ (R:ℝ)^2 * (R:ℝ)^3 := by
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem page : ∃ B : ℕ, ∀ R : ℕ, B ≤ R → Small (scale R) ∧ Single R (scale R) := by
  obtain ⟨ε,hε,hs⟩ := small
  obtain ⟨B,hB⟩ := shrink ε hε
  refine ⟨max B 1000,fun R hR => ?_⟩
  obtain ⟨hb,hr⟩ := max_le_iff.mp hR
  obtain ⟨h0,h1⟩ := hB R hb
  have ha := hs (scale R) h0 h1
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast (show 1 < R by omega))
  refine ⟨ha,single ha (by positivity) ?_ (numeric hr)⟩
  unfold scale
  field_simp
  norm_num

end FiveCycle.SieveLandau
end

/- Upstream section SieveEscape. -/
section
open scoped Classical
open Metric DirichletCharacter FiveCycle.SievePage FiveCycle.SieveLandau

namespace FiveCycle.SieveEscape

set_option maxHeartbeats 600000 in
private theorem fixed (i : Family) :
    ∃ B : ℕ, ∀ R : ℕ, B ≤ R → ¬Exceptional R (scale R) i := by
  by_cases h : ∃ T : ℕ, Exceptional T (scale T) i
  · obtain ⟨_,hq,_,hp,hn,_⟩ := h
    have hne : i.2 ≠ 1 :=
      fun he => hq.ne' (hp.symm.trans (eq_one_iff_conductor_eq_one.mp he))
    have hc := (differentiable_LFunction hne).continuous.continuousAt (x := 1)
    have hu := hc.eventually_ne (LFunction_apply_one_ne_zero hne)
    obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff_ball.mp hu
    obtain ⟨B,hB⟩ := shrink ε hε
    refine ⟨B,fun R hr => ?_⟩
    rintro ⟨_,_,_,_,ρ,hρ,hzero⟩
    have hs := (hB R hr).2
    exact hb ρ (mem_ball.mpr (by linarith only [hs,hε, mem_closedBall.mp hρ])) hzero
  · exact ⟨0,fun R _ hi => h ⟨R,hi⟩⟩

set_option maxHeartbeats 600000 in
theorem escape (D : ℕ) : ∃ B : ℕ, ∀ R : ℕ, B ≤ R →
    ∀ i, Exceptional R (scale R) i → D < i.1 := by
  choose b hb using fixed
  let S := (Finset.Ioc 1 D).sigma fun n => (Finset.univ : Finset (DirichletCharacter ℂ n))
  refine ⟨S.sup b,?_⟩
  intro R hr i hi
  by_contra! hle
  have hm : i ∈ S := Finset.mem_sigma.mpr
    ⟨Finset.mem_Ioc.mpr ⟨hi.1,hle⟩,Finset.mem_univ _⟩
  exact hb i R ((Finset.le_sup (f := b) hm).trans hr) hi

end FiveCycle.SieveEscape
end

/- Upstream section SieveExponents. -/
section
namespace FiveCycle.SieveExponents

set_option maxHeartbeats 600000 in
private theorem kernel_square {n d r : ℕ} [NeZero n] (hd : d ∣ n)
    (hr : n ∣ r^2) (hlin : (2 : ZMod n) * (r : ZMod n) = d)
    (u : (ZMod n)ˣ) (hu : ZMod.unitsMap hd u = 1) :
    ∃ x : ZMod n, x^2 = (u : ZMod n) := by
  have hCast := congrArg (fun z : (ZMod d)ˣ => (z : ZMod d)) hu
  rw [ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (u : ZMod n), ZMod.cast_natCast hd,
    Units.val_one] at hCast
  have hdvd : (d : ℤ) ∣ ((u : ZMod n).val : ℤ) - 1 := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub 1 ((u : ZMod n).val : ℤ) d).mp ?_
    simpa only [Int.cast_natCast, Int.cast_one] using hCast.symm
  obtain ⟨k, hk⟩ := hdvd
  have he : ((u : ZMod n).val : ℤ) = 1 + (d : ℤ) * k := by
    linear_combination hk
  have hval : (u : ZMod n) = 1 + (d : ZMod n) * (k : ZMod n) := by
    have hh := congrArg (fun t : ℤ => (t : ZMod n)) he
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_one,
      ZMod.natCast_zmod_val] using hh
  have hs : (r : ZMod n)^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hr
  refine ⟨1 + (r : ZMod n) * (k : ZMod n), ?_⟩
  calc
    _ = 1 + (2 * (r : ZMod n)) * (k : ZMod n) + (r : ZMod n)^2 * (k : ZMod n)^2 := by ring
    _ = _ := by rw [hlin, hs, zero_mul, add_zero, ← hval]

set_option maxHeartbeats 600000 in
private theorem no_square_kernel {n p r : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) (h2 : χ^2 = 1) (hp : p.Prime) (hd : p ∣ n)
    (hr : n ∣ r^2) (hlin : (2 : ZMod n) * (r : ZMod n) = (n / p : ℕ)) : False := by
  obtain ⟨u,hu,hne⟩ := (PrimitiveSupport.isPrimitive_iff_prime_kernel_witnesses χ).mp hχ p hp hd
  obtain ⟨x,hx⟩ := kernel_square (Nat.div_dvd_of_dvd hd) hr hlin u hu
  have hxUnit : IsUnit x := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hx.symm ▸ u.isUnit)
  have he : (χ ^ 2) x = 1 := by rw [h2, MulChar.one_apply hxUnit]
  rw [MulChar.pow_apply' _ (by decide), ← map_pow, hx] at he
  exact hne he

set_option maxHeartbeats 600000 in
theorem odd {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) (h2 : χ^2 = 1) {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    ¬p^2 ∣ n := by
  intro hpp
  have hd : p ∣ n := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hpp
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hne
  obtain ⟨v, hv⟩ := hpp
  have hQuot : n / p = p * v := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    exact (Nat.div_mul_cancel hd).trans (hv.trans (by ring))
  let r := (t+1) * (n/p)
  have hSq : n ∣ (n/p)^2 := ⟨v, by rw [hQuot, hv]; ring⟩
  have hr : n ∣ r^2 := by
    change n ∣ ((t+1) * (n/p))^2
    rw [mul_pow]
    exact hSq.trans (dvd_mul_left _ _)
  have hlin : 2*r = n/p + n := by
    calc
      _ = n/p + p * (n/p) := by dsimp only [r]; rw [ht]; ring
      _ = _ := by rw [Nat.mul_div_cancel' hd]
  apply no_square_kernel hχ h2 hp hd hr
  simpa using congrArg (fun a : ℕ => (a : ZMod n)) hlin

set_option maxHeartbeats 600000 in
theorem two {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) (h2 : χ^2 = 1) : ¬16 ∣ n := by
  intro h16
  have h4 : 4 ∣ n := (by decide : 4 ∣ 16).trans h16
  have hd : 2 ∣ n := (by decide : 2 ∣ 16).trans h16
  obtain ⟨v,hv⟩ := h16
  let r := n / 4
  have hQuot : r = 4 * v := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4)
    exact (Nat.div_mul_cancel h4).trans (hv.trans (by ring))
  have hr : n ∣ r^2 := ⟨v, by rw [hQuot, hv]; ring⟩
  have hlin : 2*r = n/2 := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    calc
      _ = 4*r := by ring
      _ = n := Nat.mul_div_cancel' h4
      _ = _ := (Nat.div_mul_cancel hd).symm
  apply no_square_kernel hχ h2 Nat.prime_two hd hr
  simpa using congrArg (fun a : ℕ => (a : ZMod n)) hlin

end FiveCycle.SieveExponents
end

/- Upstream section SieveLargePrime. -/
section
open scoped Classical
open DirichletCharacter FiveCycle.SievePage FiveCycle.SieveLandau

namespace FiveCycle.SieveLargePrime

set_option maxHeartbeats 600000 in
private theorem large {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hi : χ.IsPrimitive) (h2 : χ^2 = 1) {D : ℕ} (h : D.factorial^3 < n) :
    ∃ p : ℕ, p.Prime ∧ D < p ∧ p ∣ n := by
  by_contra! hsmall
  have hd : n ∣ D.factorial^3 := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p k hp hk
    by_cases h0 : k = 0
    · simp [h0]
    have hpd : p ∣ n := (dvd_pow_self p h0).trans hk
    have hu : p ≤ D := le_of_not_gt fun h' => hsmall p hp h' hpd
    have hk3 : k ≤ 3 := by
      by_contra! hl
      have hh := (pow_dvd_pow p (show 4 ≤ k by omega)).trans hk
      by_cases he : p = 2
      · subst p
        exact SieveExponents.two hi h2 hh
      · exact SieveExponents.odd hi h2 hp he ((pow_dvd_pow p (by decide : 2 ≤ 4)).trans hh)
    exact (pow_dvd_pow p hk3).trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hu) _)
  exact h.not_ge (Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) hd)

set_option maxHeartbeats 600000 in
def Splits (D : ℕ) (i : Family) : Prop :=
  ∃ p q : ℕ, ∃ χ : DirichletCharacter ℂ (p*q), p.Prime ∧ D < p ∧ 0 < q ∧
    p.Coprime q ∧ χ.IsPrimitive ∧ χ^2 = 1 ∧ i = ⟨p*q,χ⟩

set_option maxHeartbeats 600000 in
theorem eventual (D : ℕ) : ∃ B : ℕ, ∀ R : ℕ, B ≤ R →
    Small (scale R) ∧ Single R (scale R) ∧
      ∀ i, Exceptional R (scale R) i → Splits D i := by
  obtain ⟨B,hB⟩ := page
  obtain ⟨C,hC⟩ := SieveEscape.escape ((max 2 D).factorial^3)
  refine ⟨max B C,?_⟩
  intro R hr
  obtain ⟨hb,hc⟩ := max_le_iff.mp hr
  obtain ⟨ha,hs⟩ := hB R hb
  refine ⟨ha,hs,?_⟩
  rintro ⟨n,χ⟩ hi
  have hh := hC R hc _ hi
  have h2 := hs.quadratic _ hi
  obtain ⟨hn,_,hp,hnz,_⟩ := hi
  change NeZero n at hnz
  change 1 < n at hn
  obtain ⟨p,hpr,hD,q,he⟩ := large hp h2 hh
  change n = p*q at he
  subst n
  have hq : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (show p*q ≠ 0 by omega))
  refine ⟨p,q,χ,hpr,(le_max_right _ _).trans_lt hD,hq,?_,hp,h2,rfl⟩
  apply hpr.coprime_iff_not_dvd.mpr
  intro hd
  apply SieveExponents.odd hp h2 hpr (by omega)
  rw [pow_two]
  exact Nat.mul_dvd_mul_left _ hd

end FiveCycle.SieveLargePrime
end

/- Upstream section SieveChoice. -/
section
open scoped Classical
open DirichletCharacter FiveCycle.SievePage FiveCycle.SieveLandau FiveCycle.SieveLargePrime

namespace FiveCycle.SieveChoice

set_option maxHeartbeats 600000 in
def Mode (D W R P T : ℕ) (except : Family → Prop) : Prop :=
  (T = W ∧ P = 1 ∧ except = fun _ => False) ∨
    (T = R ∧ P.Prime ∧ D < P ∧ P ≤ W ∧ ∃ q : ℕ, ∃ χ : DirichletCharacter ℂ (P*q),
      0 < q ∧ P.Coprime q ∧ χ.IsPrimitive ∧ χ^2 = 1 ∧
        except = fun i => i = ⟨P*q,χ⟩)

set_option maxHeartbeats 600000 in
structure Plan (D W R P T : ℕ) (except : Family → Prop) : Prop where
  mode : Mode D W R P T except
  small : Small (scale R)
  upper : T ≤ R
  good : ∀ i : Family, i.1 ≤ T → ¬except i → ¬Exceptional R (scale R) i

set_option maxHeartbeats 600000 in
theorem choose (D : ℕ) : ∃ B : ℕ, ∀ R : ℕ, B ≤ R → ∀ W : ℕ, W ≤ R →
    ∃ P T : ℕ, ∃ except : Family → Prop, Plan D W R P T except := by
  obtain ⟨B,hB⟩ := eventual D
  refine ⟨B,fun R hr W hw => ?_⟩
  obtain ⟨hs,h1,hp⟩ := hB R hr
  by_cases hh : ∃ i : Family, i.1 ≤ W ∧ Exceptional R (scale R) i
  · obtain ⟨i,hi,he⟩ := hh
    obtain ⟨p,q,χ,hpr,hD,hq,hc,hχ,h2,rfl⟩ := hp i he
    have hu : p ≤ W := (Nat.le_mul_of_pos_right p hq).trans hi
    refine ⟨p,R,(fun j => j = ⟨p*q,χ⟩),.inr ⟨rfl,hpr,hD,hu,q,χ,hq,hc,hχ,h2,rfl⟩,
      hs,le_rfl,?_⟩
    exact fun j _ hn hj => hn (h1.unique _ _ hj he)
  · refine ⟨1,W,(fun _ => False),.inl ⟨rfl,rfl,rfl⟩,hs,hw,?_⟩
    exact fun j hj _ he => hh ⟨j,hj,he⟩

end FiveCycle.SieveChoice
end

/- Upstream section SieveLow. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveDerivative FiveCycle.SieveProfile FiveCycle.SieveZero FiveCycle.SieveChoice
open FiveCycle.SievePage FiveCycle.SieveTail

namespace FiveCycle.SieveLow

variable {u H K : ℝ} {D W R P T m Y₀ Y : ℕ} {except : Family → Prop}

set_option maxHeartbeats 600000 in
noncomputable def shift (u : ℝ) (m : ℕ) := ((m+1 : ℕ):ℝ) / u

set_option maxHeartbeats 600000 in
noncomputable def cost (u H K : ℝ) (m R : ℕ) :=
  scale u (m+1) * (((m+1+1).factorial : ℝ) * (2*K) / (SieveLandau.scale R/400)^(m+1+1)) +
    fee u H m * (11/10)

set_option maxHeartbeats 600000 in
structure Input (u H K : ℝ) (m R Y₀ Y : ℕ) : Prop where
  pos : 0 < u
  width : 0 < H
  top : 0 < K
  small : SievePage.Small (shift u m)
  left : SievePage.Small (1/(2*u))
  gap : shift u m ≤ SieveLandau.scale R / 200
  growth : 16*(R:ℝ) ≤ shift u m * Real.exp K
  outer : ∀ n : ℕ, n ∉ Finset.Ioc Y₀ Y → Real.log n ≤ u-H ∨ u+H ≤ Real.log n

set_option maxHeartbeats 600000 in
theorem nonneg (h : Input u H K m R Y₀ Y) (ha : SievePage.Small (SieveLandau.scale R)) :
    0 ≤ cost u H K m R := by
  have hp := h.pos
  have ht := h.top
  have hh := ha.pos
  unfold cost scale fee decay
  positivity

set_option maxHeartbeats 600000 in
theorem bound (h : Input u H K m R Y₀ Y) (s : Plan D W R P T except)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : 1 < q) (ht : q ≤ T) (hi : χ.IsPrimitive)
    (he : ¬except ⟨q,χ⟩) :
    ‖∑ n ∈ Finset.Ioc Y₀ Y, atom χ (shape u (m+1)) n‖ ≤ cost u H K m R := by
  letI : NeZero q := ⟨by omega⟩
  have hh := SievePage.moment s.small h.small h.gap h.top h.growth hq
    (ht.trans s.upper) hi (s.good ⟨q,χ⟩ ht he) (m+1)
  obtain ⟨z,hz,hval⟩ := full χ h.pos (Nat.succ_pos m)
  have he' := truncate χ h.pos h.width m h.left _ h.outer hz
  have hu := h.pos
  refine (norm_le_norm_add_norm_sub z _).trans (add_le_add ?_ he')
  rw [hval]
  exact mul_le_mul_of_nonneg_left hh (by unfold scale; positivity)

end FiveCycle.SieveLow
end

/- Upstream section SieveDyadic. -/
section
open Filter FiveCycle.SieveLow

namespace FiveCycle.SieveDyadic

set_option maxHeartbeats 600000 in
def bits (v : ℕ) := v^8 + 2*v^7
set_option maxHeartbeats 600000 in
def lo (v : ℕ) := 2^(v^8)
set_option maxHeartbeats 600000 in
def mid (v : ℕ) := 2^(v^8+v^7)
set_option maxHeartbeats 600000 in
def hi (v : ℕ) := 2^(bits v)
set_option maxHeartbeats 600000 in
def deg (v : ℕ) := 400*v^3
set_option maxHeartbeats 600000 in
def cut (v : ℕ) := 2^v
set_option maxHeartbeats 600000 in
def top (v : ℕ) := (cut v)^4

set_option maxHeartbeats 600000 in
noncomputable def axis (v : ℕ) := ((v:ℝ)^8 + (v:ℝ)^7) * Real.log 2
set_option maxHeartbeats 600000 in
noncomputable def width (v : ℕ) := (v:ℝ)^7 * Real.log 2
set_option maxHeartbeats 600000 in
noncomputable def level (v : ℕ) := 16 * (v:ℝ)

set_option maxHeartbeats 600000 in
theorem dominates (c : ℝ) (k : ℕ) : ∀ᶠ v : ℕ in atTop, c * (v:ℝ)^k ≤ (2:ℝ)^v := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with v hv
  change c * ((v:ℝ)^k / 2^v) < 1 at hv
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hv
  exact hv.le

set_option maxHeartbeats 600000 in
theorem exp_bounds : (2:ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 4 := by
  constructor
  · linarith [Real.add_one_le_exp 1]
  have h := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg] at h
  have hh : 1/2 ≤ (Real.exp (1/2))⁻¹ := by linarith
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hh
  norm_num at hh
  rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,Real.exp_add]
  exact (mul_le_mul hh hh (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

set_option maxHeartbeats 600000 in
theorem log_bounds : (1:ℝ)/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  exact ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩

variable {v n : ℕ}

set_option maxHeartbeats 600000 in
theorem centre (v : ℕ) : Real.exp (axis v) = mid v := by
  have h := Real.exp_nat_mul (Real.log 2) (v^8+v^7)
  rw [Real.exp_log (by norm_num)] at h
  unfold axis mid
  push_cast at h ⊢
  exact h

set_option maxHeartbeats 600000 in
theorem outer (v n : ℕ) (h : n ∉ Finset.Ioc (lo v) (hi v)) :
    Real.log n ≤ axis v - width v ∨ axis v + width v ≤ Real.log n := by
  rw [Finset.mem_Ioc,not_and_or,not_lt,not_le] at h
  have hl : Real.log (lo v) = axis v - width v := by
    unfold lo axis width
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hh : Real.log (hi v) = axis v + width v := by
    unfold hi bits axis width
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [← hl,← hh]
  rcases h with h|h
  · left
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp only [Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ lo v by change 0 < lo v; unfold lo; positivity))
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)
  · exact .inr (Real.log_le_log (by unfold hi; positivity) (Nat.cast_le.mpr h.le))

set_option maxHeartbeats 600000 in
theorem axis_bounds (hv : 1 ≤ v) :
    (v:ℝ)^8/2 ≤ axis v ∧ axis v ≤ 2*(v:ℝ)^8 := by
  have h := pow_le_pow_right₀ (by exact_mod_cast hv : (1:ℝ) ≤ v) (by decide : 7 ≤ 8)
  unfold axis
  obtain ⟨hl,hh⟩ := log_bounds
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (v:ℝ)^8 + (v:ℝ)^7),pow_nonneg (Nat.cast_nonneg (α := ℝ) v) 7],
    by nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (v:ℝ)^8 + (v:ℝ)^7)]⟩

set_option maxHeartbeats 600000 in
theorem scale_eq (v : ℕ) :
    SieveLandau.scale (top v) = 1 / (80000*(v:ℝ)*Real.log 2) := by
  unfold SieveLandau.scale top cut
  push_cast
  rw [Real.log_pow,Real.log_pow]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem decay (hv : 1 ≤ v) :
    16*(v:ℝ) ≤ (deg v:ℝ) * (width v/(2*axis v+width v))^2 := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hi : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0:ℝ) < v := by linarith
  have hh : 0 < width v := by unfold width; positivity
  have he : 2*axis v+width v = (2*(v:ℝ)+3)*width v := by unfold axis width; ring
  rw [he,mul_comm (2*(v:ℝ)+3),← div_div,div_self hh.ne']
  unfold deg
  push_cast
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by positivity : (0:ℝ) ≤ 21*(v:ℝ)+9)]

end FiveCycle.SieveDyadic
end

/- Upstream section BoxDecay. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxRange FiveCycle.BoxEstimate FiveCycle.BoxPrice

namespace FiveCycle.BoxDecay

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)

set_option maxHeartbeats 850000 in
noncomputable def fst := 2*C*98^8
set_option maxHeartbeats 850000 in
noncomputable def snd := 6*C*98^4

set_option maxHeartbeats 850000 in
theorem limit {l : ℕ} (hz : 1 ≤ z) (hu : z ≤ 2^l) :
    0 ≤ top z ∧ top z ≤ 98*((l:ℝ)+1) := by
  have hh := Real.log_nonneg (by exact_mod_cast hz : 1 ≤ (z:ℝ))
  have hl := Real.log_le_log (by linarith [show (1:ℝ) ≤ z by exact_mod_cast hz] : (0:ℝ) < z)
    (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  have ht := mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.2 (Nat.cast_nonneg (α := ℝ) l)
  unfold top
  constructor
  · positivity
  linarith

set_option maxHeartbeats 850000 in
theorem estimate {l : ℕ} (hx : x ≤ 2^l) (D : ℕ) :
    loss b D ((l+1)^9) l * ((l:ℝ)+1) ≤
      fst * ((l:ℝ)+1)^54 * D * BoxWeight.mass b.A b.k +
      snd * ((b.C:ℝ)^b.k)^2 * x / ((l:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := limit (by have := b.ht; have := b.hy; have := b.hz; have := b.hs; omega :
    1 ≤ z) (b.small.trans ((Nat.div_le_self x 2).trans hx))
  have hm : 0 ≤ BoxWeight.mass b.A b.k := by unfold BoxWeight.mass; positivity
  have hc : 0 < C := by unfold C; positivity
  unfold loss low high
  push_cast
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl hu 8) (by positivity)) (by positivity)).trans_eq ?_
    unfold fst
    generalize (l:ℝ)+1 = w
    ring
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl hu 4) (by positivity)) (by positivity)).trans_eq ?_
  unfold snd
  have hw : 0 < (l:ℝ)+1 := by positivity
  generalize (l:ℝ)+1 = w at hw ⊢
  field_simp

set_option maxHeartbeats 850000 in
theorem eventual (t : ℕ) {μ ε J : ℝ} (ht : 0 < t) (hμ : 0 < μ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      fst * ((↑(t*n:ℕ):ℝ)+1)^54 ≤ ε*(2:ℝ)^n ∧
      snd * J^2 ≤ ε*μ*((↑(t*n:ℕ):ℝ)+1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (snd * J^2 / (ε*μ))
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N,
    SieveDyadic.dominates (fst*((t:ℝ)+1)^54/ε) 54] with n hn hn' hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < fst := by unfold fst C; positivity
  constructor
  · have hh : (↑(t*n:ℕ):ℝ)+1 ≤ ((t:ℝ)+1)*n := by
      rw [Nat.cast_mul,add_mul,one_mul]; exact add_le_add le_rfl hn1
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 54) hm.le).trans ?_
    rw [mul_pow,← mul_assoc]
    rw [div_mul_eq_mul_div,div_le_iff₀ hε,mul_comm _ ε] at hd
    exact hd
  rw [div_lt_iff₀ (by positivity)] at hN
  have hn2 : (N:ℝ) ≤ (↑(t*n:ℕ):ℝ) :=
    Nat.cast_le.mpr (hn'.trans (Nat.le_mul_of_pos_left _ ht))
  rw [mul_comm (ε*μ)]
  exact hN.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

set_option maxHeartbeats 850000 in
theorem negligible {n D l : ℕ} {μ ε : ℝ}
    (hx : x ≤ 2^l) (hd : D*2^n ≤ x) (hμ : 0 < μ) (he : 0 < ε)
    (hm : μ ≤ BoxWeight.mass b.A b.k)
    (h1 : fst * ((l:ℝ)+1)^54 ≤ ε*(2:ℝ)^n)
    (h2 : snd * ((b.C:ℝ)^b.k)^2 ≤ ε*μ*((l:ℝ)+1)) :
    loss b D ((l+1)^9) l * ((l:ℝ)+1) ≤ 2*ε*x*BoxWeight.mass b.A b.k := by
  refine (estimate b hx D).trans ?_
  have hd' : (D:ℝ)*2^n ≤ x := by exact_mod_cast hd
  have hw := hμ.le.trans hm
  have hh : fst * ((l:ℝ)+1)^54 * D ≤ ε*x := by
    refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg D)).trans ?_
    rw [mul_assoc,mul_comm _ (D:ℝ)]
    exact mul_le_mul_of_nonneg_left hd' he.le
  have hu : snd * ((b.C:ℝ)^b.k)^2 * x / ((l:ℝ)+1) ≤ ε*x*BoxWeight.mass b.A b.k := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg x)).trans ?_
    have h := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ ε*x*((l:ℝ)+1))
    linarith only [h]
  exact (add_le_add (mul_le_mul_of_nonneg_right hh hw) hu).trans_eq (by ring)

end FiveCycle.BoxDecay
end

/- Upstream section BoxDensity. -/
section
open scoped BigOperators Classical
open FiveCycle.BoxRange FiveCycle.BoxEstimate FiveCycle.BoxDecay

namespace FiveCycle.BoxDensity

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)
variable {l D Q j n : ℕ} {μ c ε : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def slack (c : ℝ) (K : ℕ) := c / (8*(2^K+1))
set_option maxHeartbeats 850000 in
noncomputable def density (c μ : ℝ) (C k : ℕ) := c * μ / (2*(C:ℝ)^k)

set_option maxHeartbeats 850000 in
theorem error_cost (hc : 0 < c) (hQ : 1 ≤ Q) (hB : Q ≤ B)
    (h : loss b D ((l+1)^9) l * ((l:ℝ)+1) ≤
      2 * slack c K * x * BoxWeight.mass b.A b.k) :
    (2^K + Real.log Q / Real.log B) * loss b D ((l+1)^9) l * l ≤
      c/4 * x * BoxWeight.mass b.A b.k := by
  have hh := Real.log_pos (by exact_mod_cast b.hb : (1:ℝ) < B)
  have hy : 0 ≤ Real.log Q / Real.log B :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hQ)) hh.le
  have hu : Real.log Q / Real.log B ≤ 1 := (div_le_one hh).mpr
    (Real.log_le_log (by exact_mod_cast (show 0 < Q from hQ)) (Nat.cast_le.mpr hB))
  have hm : 0 ≤ BoxWeight.mass b.A b.k := by unfold BoxWeight.mass; positivity
  have hw : 0 ≤ slack c K := by unfold slack; positivity
  by_cases he : 0 ≤ loss b D ((l+1)^9) l
  · rw [mul_assoc]
    refine (mul_le_mul (add_le_add le_rfl hu)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he).trans h)
      (by positivity) (by positivity)).trans_eq ?_
    unfold slack
    field_simp
    ring
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge he))
    (Nat.cast_nonneg _)) (by positivity)

set_option maxHeartbeats 850000 in
theorem supply (h : Scale b D ((l+1)^9) l Q) (hl : 0 < l) (hj : Z ≤ 2^j)
    (hB : Q ≤ B) (hd : D*2^n ≤ x)
    (hc : 0 < c) (hμ : 0 < μ) (hm : μ ≤ BoxWeight.mass b.A b.k)
    (h1 : BoxDecay.fst * ((l:ℝ)+1)^54 ≤ slack c K * (2:ℝ)^n)
    (h2 : BoxDecay.snd * ((b.C:ℝ)^b.k)^2 ≤ slack c K * μ * ((l:ℝ)+1))
    (hr : 2 * Real.exp 7 * (l * ScoreBand.fee T Y z B K j) ≤ c/4)
    (hp : c*x*BoxWeight.mass b.A b.k ≤ BoxCount.lower b * l) :
    ∃ r : CleanSupply.Raw (x+1) T Z B H,
      density c μ b.C b.k * x/l ≤ (r.I.card:ℝ) := by
  refine BoxEstimate.supply b h hj ?_
  have he := negligible b h.power hd hμ (by unfold slack; positivity) hm h1 h2
  have herr := error_cost b hc (level_pos b h) hB he
  have ha := mul_le_mul_of_nonneg_right hr
    (mul_nonneg (Nat.cast_nonneg x) (hμ.le.trans hm))
  have hs : density c μ b.C b.k * x/l * (b.C:ℝ)^b.k * l ≤
      c/2 * x * BoxWeight.mass b.A b.k := by
    refine le_trans (b := c/2 * x * μ) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hm (by positivity))
    have hb := b.hc
    unfold density
    field_simp
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hl : (0:ℝ) < l)
  unfold BoxCount.bulk
  linarith only [herr,ha,hs,hp]

end FiveCycle.BoxDensity
end

/- Upstream section BoxRate. -/
section
namespace FiveCycle.BoxRate

set_option maxHeartbeats 650000 in
noncomputable def cost (s d K : ℕ) : ℝ :=
  80000 * ScoreInverse.top 3 * ((2 : ℝ)^K * Real.sqrt (784*(d : ℝ)/s) + 3840/(d : ℝ))

set_option maxHeartbeats 650000 in
private theorem top_three_pos : 0 < ScoreInverse.top 3 := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  unfold ScoreInverse.top
  norm_num
  linarith

set_option maxHeartbeats 650000 in
private theorem log_pow_le (r : ℕ) : Real.log (((2 : ℕ)^r : ℕ) : ℝ) ≤ r := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.2 (Nat.cast_nonneg (α := ℝ) r)

set_option maxHeartbeats 650000 in
private theorem half_le_log_pow (r : ℕ) : (r : ℝ) / 2 ≤ Real.log (((2 : ℕ)^r : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1 (Nat.cast_nonneg (α := ℝ) r)

set_option maxHeartbeats 650000 in
private theorem half_le_log_succ (r : ℕ) :
    (r : ℝ) / 2 ≤ Real.log ((((2 : ℕ)^r : ℕ) : ℝ) + 1) :=
  (half_le_log_pow r).trans (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one))

set_option maxHeartbeats 650000 in
theorem bound {s d K l t y z b j : ℕ} (hs : 0 < s) (hd : 0 < d) (hl : 0 < l)
    (hsl : s ≤ l) (ht : t*s = l) (hy : y*(2*d) = l) (hz : z*40000 = l)
    (hb : b*20 = l) (hj : j*d = l) :
    (l : ℝ) * ScoreBand.fee (2^t) (2^y) (2^z) (2^b) K j ≤ cost s d K := by
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hl₀ : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have htEq : (t : ℝ) = (l : ℝ)/s := (eq_div_iff hs₀.ne').mpr (by exact_mod_cast ht)
  have hyEq : (y : ℝ) * (2*(d : ℝ)) = l := by exact_mod_cast hy
  have hzEq : (z : ℝ) * 40000 = l := by exact_mod_cast hz
  have hbEq : (b : ℝ) * 20 = l := by exact_mod_cast hb
  have hjEq : (j : ℝ) * d = l := by exact_mod_cast hj
  have hlogY : (l : ℝ)/(4*d) ≤ Real.log ((((2 : ℕ)^y : ℕ) : ℝ) + 1) := by
    refine le_trans ?_ (half_le_log_succ y)
    rw [← hyEq]
    field_simp [hd₀.ne']
    linarith
  have hlogZ : (l : ℝ)/80000 ≤ Real.log ((((2 : ℕ)^z : ℕ) : ℝ) + 1) := by
    refine le_trans ?_ (half_le_log_succ z)
    rw [← hzEq]
    linarith
  have hlogB : (l : ℝ)/40 ≤ Real.log (((2 : ℕ)^b : ℕ) : ℝ) := by
    refine le_trans ?_ (half_le_log_pow b)
    rw [← hbEq]
    linarith
  have htop : ScoreInverse.top (2^t) ≤ 196*((l : ℝ)/s) := by
    have h₁ : 1 ≤ (l : ℝ)/s := (le_div_iff₀ hs₀).mpr (by simpa using (Nat.cast_le.mpr hsl : (s : ℝ) ≤ l))
    have htLog := log_pow_le t
    rw [htEq] at htLog
    unfold ScoreInverse.top
    linarith
  have hArg :
      ScoreInverse.top (2^t) / Real.log ((((2 : ℕ)^y : ℕ) : ℝ) + 1) ≤ 784*(d : ℝ)/s := by
    have hden : 0 < (l : ℝ)/(4*d) := by positivity
    calc
      _ ≤ (196*((l : ℝ)/s)) / Real.log ((((2 : ℕ)^y : ℕ) : ℝ) + 1) :=
        div_le_div_of_nonneg_right htop (hden.trans_le hlogY).le
      _ ≤ (196*((l : ℝ)/s)) / ((l : ℝ)/(4*d)) :=
        div_le_div_of_nonneg_left (by positivity) hden hlogY
      _ = _ := by
        field_simp [hs₀.ne', hd₀.ne', hl₀.ne']
        ring
  have hToll : 96*(j : ℝ)/Real.log (((2 : ℕ)^b : ℕ) : ℝ) ≤ 3840/(d : ℝ) := by
    calc
      _ ≤ 96*(j : ℝ)/((l : ℝ)/40) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlogB
      _ = _ := by
        field_simp [hd₀.ne', hl₀.ne']
        linarith [hjEq]
  have hFront :
      (l : ℝ) * (ScoreInverse.top 3 / Real.log ((((2 : ℕ)^z : ℕ) : ℝ) + 1)) ≤
        80000 * ScoreInverse.top 3 := by
    have hp : (0 : ℝ) < (l : ℝ)/80000 := by positivity
    have h := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left top_three_pos.le hp hlogZ) hl₀.le
    refine h.trans_eq ?_
    field_simp [hl₀.ne']
  have hFrontNonneg : 0 ≤ 80000 * ScoreInverse.top 3 := mul_nonneg (by norm_num) top_three_pos.le
  rw [ScoreBand.fee, ← mul_assoc, cost]
  apply mul_le_mul hFront _ _ hFrontNonneg
  · exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hArg) (by positivity)) hToll
  · exact add_nonneg
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (div_nonneg (by positivity) ((show (0 : ℝ) < (l : ℝ)/40 by positivity).trans_le hlogB).le)

set_option maxHeartbeats 650000 in
theorem small (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ K : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀,
      2 * Real.exp 7 * cost s d K ≤ c/4 := by
  let A : ℝ := 2 * Real.exp 7 * (80000 * ScoreInverse.top 3)
  have hA : 0 < A := by dsimp [A]; exact mul_pos (by positivity) (mul_pos (by norm_num) top_three_pos)
  let ε := c/(8*A)
  have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (3840 / ε)
  refine ⟨d₀, fun d hd K => ?_⟩
  have hD : 3840 / ε < (d : ℝ) := hd₀.trans_le (Nat.cast_le.mpr hd)
  have hD₀ : (0 : ℝ) < d := (div_nonneg (by norm_num) hε.le).trans_lt hD
  have hD' : 3840 / (d : ℝ) ≤ ε := (div_le_iff₀ hD₀).mpr
    (by simpa [mul_comm] using ((div_le_iff₀ hε).mp hD.le))
  let r := ε / (2 : ℝ)^K
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (784*(d : ℝ)/r^2)
  refine ⟨s₀, fun s hs => ?_⟩
  have hS : 784*(d : ℝ)/r^2 < (s : ℝ) := hs₀.trans_le (Nat.cast_le.mpr hs)
  have hS₀ : (0 : ℝ) < s := (div_nonneg (by positivity) (sq_nonneg _)).trans_lt hS
  have hrad : 784*(d : ℝ)/(s : ℝ) ≤ r^2 := (div_le_iff₀ hS₀).mpr
    (by simpa [mul_comm] using ((div_le_iff₀ (pow_pos hr 2)).mp hS.le))
  have hsqrt : Real.sqrt (784*(d : ℝ)/s) ≤ r :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq hr.le)
  have hrw : (2 : ℝ)^K * r = ε := by
    dsimp [r]
    rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  have hmark := (mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ (2 : ℝ)^K by positivity)).trans_eq hrw
  calc
    _ = A * ((2 : ℝ)^K * Real.sqrt (784*(d : ℝ)/s) + 3840/(d : ℝ)) := by
      unfold cost
      dsimp [A]
      ring
    _ ≤ A * (ε+ε) := mul_le_mul_of_nonneg_left (add_le_add hmark hD') hA.le
    _ = c/4 := by
      dsimp [ε]
      field_simp [hA.ne']
      ring

end FiveCycle.BoxRate
end

/- Upstream section BoxPrime. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxRange FiveCycle.BoxEstimate FiveCycle.BoxDyadic FiveCycle.BoxPlace FiveCycle.BoxDensity

namespace FiveCycle.BoxPrime

set_option maxHeartbeats 850000 in
noncomputable def mass (s m : ℕ) := BoxWeight.mass (choices s m) (2*s)
set_option maxHeartbeats 850000 in
noncomputable def sum (s m : ℕ) :=
  ∑ p ∈ primes (X s m), BoxWeight.weight (choices s m) (2*s) (p-1)

set_option maxHeartbeats 850000 in
def Lower (c : ℝ) (s m : ℕ) :=
  c * X s m * mass s m ≤ sum s m * bits s m

set_option maxHeartbeats 850000 in
noncomputable def mu (s : ℕ) := BoxMass.lower (2*s) (12*s-3)
set_option maxHeartbeats 850000 in
noncomputable def eta (c : ℝ) (s : ℕ) := density c (mu s) (4*s) (2*s)

variable {s d K m : ℕ} {c : ℝ}

set_option maxHeartbeats 850000 in
theorem mu_pos (hs : 100 ≤ s) : 0 < mu s :=
  BoxMass.positive (by omega : 0 < 12*s-3)

set_option maxHeartbeats 850000 in
theorem eta_pos (hs : 100 ≤ s) (hc : 0 < c) : 0 < eta c s := by
  have hh := mu_pos hs
  have ht : 0 < s := by omega
  unfold eta density
  positivity

set_option maxHeartbeats 850000 in
theorem eventual (p : Parameters s d) (hc : 0 < c)
    (hr : 2 * Real.exp 7 * BoxRate.cost s d K ≤ c/4) :
    ∀ᶠ m : ℕ in atTop, Lower c s m → ∀ H : ℕ, X s m+1 ≤ H * T s m^K →
      ∃ r : CleanSupply.Raw (X s m+1) (T s m) (Z s d m) (B s m) H,
        eta c s * X s m/bits s m ≤ (r.I.card:ℝ) := by
  have hs : 100 ≤ s := by have := p.big; have := p.wide; omega
  have ht : 0 < s := by omega
  have hd : 0 < d := by have := p.big; omega
  obtain ⟨T₀,hT⟩ := BoxMass.mass_lower
  have hε : 0 < slack c K := by unfold slack; positivity
  have hw := BoxDecay.eventual (J := (↑(4*s:ℕ):ℝ)^(2*s)) (24*s*s) (by positivity)
    (mu_pos hs) hε
  filter_upwards [hw,eventually_ge_atTop T₀,eventually_ge_atTop (6*(2*s)),
    eventually_ge_atTop 1] with m he ht' hm' hm
  intro hlow H hk
  obtain ⟨_,_,hb,_,_,_,hx,hu,_,hl⟩ := widths p hm
  have hpos : 0 < bits s m := by omega
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := lengths p m
  have h5 := (scale p hm).2.2.2.2.2
  have hj : D s m * 2^m ≤ X s m := by
    rw [D,← pow_add]; exact Nat.pow_le_pow_right (by decide) hx
  have hn := (Nat.lt_two_pow_self (n := m)).le
  have ht0 : T₀ ≤ 2^left s m := (ht'.trans hn).trans (Nat.pow_le_pow_right (by decide) hl)
  have he' : 8^m * 2^left s m ≤ 2^right s m := by
    rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hu
  have hh : mu s ≤ mass s m :=
    hT _ m (12*s-3) (2*s) ht0 hm (by omega) he'
  have hu' := BoxRate.bound (K := K) ht hd hpos hb h0 h1 h3 h4 h2
  exact BoxDensity.supply (data p hm hk) (ready p hm hk (hm'.trans hn)) hpos
    (le_refl (2^(bits s m/d))) (Nat.pow_le_pow_right (by decide) h5)
    hj hc (mu_pos hs) hh he.1 he.2
    ((mul_le_mul_of_nonneg_left hu' (by positivity)).trans hr) hlow

end FiveCycle.BoxPrime
end

/- Upstream section MassBox. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic

namespace FiveCycle.MassBox

open FiveCycle.NeighbourFullNeighbours

variable {s m n : ℕ}

set_option maxHeartbeats 850000 in
theorem selector (n : ℕ) : Residues n ↔ n % 240240 = 116117 := by
  change Residues n ↔ Nat.ModEq (16*(3*(5*(7*(11*13))))) n 116117
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 (3*(5*(7*(11*13))))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 (5*(7*(11*13)))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 (7*(11*13))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 (11*13)),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 11 13)]
  rfl

set_option maxHeartbeats 850000 in
theorem phi : Nat.totient 240240 = 46080 := by
  rw [show (240240:ℕ) = 16*(3*(5*(7*(11*13)))) by decide,
    Nat.totient_mul (by decide : Nat.Coprime 16 (3*(5*(7*(11*13))))),
    Nat.totient_mul (by decide : Nat.Coprime 3 (5*(7*(11*13)))),
    Nat.totient_mul (by decide : Nat.Coprime 5 (7*(11*13))),
    Nat.totient_mul (by decide : Nat.Coprime 7 (11*13)),
    Nat.totient_mul (by decide : Nat.Coprime 11 13),
    show (16:ℕ) = 2^4 by decide,Nat.totient_prime_pow Nat.prime_two (by decide),
    Nat.totient_prime (by decide : Nat.Prime 3),Nat.totient_prime (by decide : Nat.Prime 5),
    Nat.totient_prime (by decide : Nat.Prime 7),Nat.totient_prime (by decide : Nat.Prime 11),
    Nat.totient_prime (by decide : Nat.Prime 13)]
  decide

set_option maxHeartbeats 850000 in
noncomputable def F (s m n : ℕ) : ℝ :=
  if n % 240240 = 116117 then BoxWeight.weight (choices s m) (2*s) (n-1) else 0

set_option maxHeartbeats 850000 in
noncomputable def center (s m : ℕ) := BoxPrime.mass s m / 46080
set_option maxHeartbeats 850000 in
noncomputable def scale (n : ℕ) := Real.log (↑(2*n:ℕ):ℝ)/(n:ℝ)
set_option maxHeartbeats 850000 in
def primes (n : ℕ) := (Finset.Ioc n (2*n)).filter Nat.Prime

set_option maxHeartbeats 850000 in
theorem prime_sum (h : X s m = 2*n) :
    ∑ p ∈ primes n, F s m p = BoxPrime.sum s m := by
  rw [BoxPrime.sum,BoxRange.primes,h,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    primes,← Finset.filter_filter]
  conv_rhs => rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by simp only [selector,F]

set_option maxHeartbeats 850000 in
theorem lower (hn : 0 < n) (h : X s m = 2*n)
    (hp : center s m/8 ≤ scale n*∑ p ∈ primes n, F s m p) :
    BoxPrime.Lower (1/737280) s m := by
  rw [center,scale,prime_sum h,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hp
  have hh : Real.log (↑(2*n:ℕ):ℝ) ≤ bits s m := by
    rw [← h,X,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2
  have he : 0 ≤ BoxPrime.sum s m := by
    unfold BoxPrime.sum BoxWeight.weight
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [BoxPrime.Lower,h,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hp,mul_le_mul_of_nonneg_right hh he]

end FiveCycle.MassBox
end

/- Upstream section MassSqueeze. -/
section
open scoped BigOperators Classical
open Filter

namespace FiveCycle.MassSqueeze

open FiveCycle.MassBox

variable {n : ℕ} {S T : Finset ℕ} {c : ℝ} {w G : ℕ → ℝ}

set_option maxHeartbeats 850000 in
noncomputable def excess (P : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :=
  ∑ p ∈ P, (f p-c)

set_option maxHeartbeats 850000 in
theorem difference (hS : primes n ⊆ S) (hT : primes n ⊆ T)
    (w : ℕ → ℝ) (c : ℝ) :
    (∑ p ∈ S, w p) - c*T.card =
      excess (primes n) w c + ((∑ p ∈ S \ primes n, w p) - c*(T \ primes n).card) := by
  have he := Finset.sum_sdiff hS (f := w)
  have ht := Finset.card_sdiff_add_card_eq_card hT
  rw [excess,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← ht,Nat.cast_add]
  linarith only [he]

set_option maxHeartbeats 850000 in
theorem bound {D : ℝ} (hS : primes n ⊆ S) (hT : primes n ⊆ T)
    (hc : 0 ≤ c) (hP : 1/4 ≤ scale n*(primes n).card)
    (hR : -(c/64) ≤ scale n*((∑ p ∈ S, w p) - c*T.card))
    (hF : scale n*(∑ p ∈ S \ primes n, w p) ≤
      scale n*(∑ p ∈ T \ primes n, G p*w p) + c/64)
    (hG : ∀ p ∈ T \ primes n, G p ≤ 1)
    (hD : scale n*(∑ p ∈ T \ primes n, G p*(w p-c)) ≤ D)
    (he : D ≤ c/16) :
    c/8 ≤ scale n*∑ p ∈ primes n, w p := by
  have hs : 0 ≤ scale n := by
    rcases Nat.eq_zero_or_pos n with hz|hz
    · simp [scale,hz]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega)))
      (Nat.cast_nonneg _)
  have hu : ∑ p ∈ T \ primes n, G p*c ≤ c*(T \ primes n).card := by
    calc
      _ ≤ ∑ _p ∈ T \ primes n, c := Finset.sum_le_sum fun p hp =>
        mul_le_of_le_one_left hc (hG p hp)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [difference hS hT,excess,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hR
  simp only [mul_sub,Finset.sum_sub_distrib] at hD
  linarith only [hR,hF,hD,he,mul_le_mul_of_nonneg_left hu hs,mul_le_mul_of_nonneg_left hP hc,hc]

end FiveCycle.MassSqueeze
end

/- Upstream section MassRough. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic

namespace FiveCycle.MassRough

open FiveCycle.MassBox

set_option maxHeartbeats 850000 in
def small (z : ℕ) := (Finset.Icc 1 z).filter Nat.Prime
set_option maxHeartbeats 850000 in
def rough (n z : ℕ) :=
  (Finset.Ioc n (2*n)).filter fun i => Disjoint (small z) i.primeFactors
set_option maxHeartbeats 850000 in
noncomputable def bad (n z : ℕ) := (rough n z).filter fun i => ¬ Squarefree i

variable {n z t i : ℕ}

set_option maxHeartbeats 850000 in
theorem prime_subset (hz : z ≤ n) : primes n ⊆ rough n z := by
  intro p hp
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
  rw [rough,Finset.mem_filter,hp.primeFactors]
  refine ⟨hi,Finset.disjoint_left.mpr ?_⟩
  intro q hq h
  obtain rfl := Finset.mem_singleton.mp h
  exact (not_le.mpr (Finset.mem_Ioc.mp hi).1)
    ((Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2.trans hz)

set_option maxHeartbeats 850000 in
theorem subset (ht : t ≤ z) : rough n z ⊆ rough n t := by
  intro i hi
  obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,hd.mono_left ?_⟩
  intro p hp
  obtain ⟨he,hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans ht⟩,hp⟩

set_option maxHeartbeats 850000 in
theorem square (n : ℕ) (hz : 2 ≤ z) :
    ((bad n z).card:ℝ) ≤ 2*((↑(2*n+1:ℕ):ℝ)+1)/z := by
  let T := Finset.Ioc 1 (2*n+1)
  have ht := SieveSquares.bound T z (2*n+1) hz (fun _ hi => Finset.mem_Ioc.mp hi)
  apply le_trans _ ht
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    obtain ⟨hu,hh⟩ := Finset.mem_filter.mp hi
    obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hu
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hu
    rw [Nat.squarefree_iff_prime_squarefree] at hh
    push Not at hh
    obtain ⟨p,hp,h⟩ := hh
    have hu : z < p := by
      by_contra! hle
      exact Finset.disjoint_left.mp hd
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hle⟩,hp⟩)
        (Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right _ _).trans h,by omega⟩)
    change i+1 ∈ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,p,hp,hu,?_⟩
    rw [sq,show (i+1)^2-1 = i*(i+2) by
      rw [show (i+1)^2 = i*(i+2)+1 by ring,Nat.add_sub_cancel]]
    exact dvd_mul_of_dvd_left h _
  · intro a _ b _ he
    exact Nat.add_right_cancel he

set_option maxHeartbeats 850000 in
theorem bound {G w : ℕ → ℝ} {M : ℝ} (hz : 2 ≤ z) (ht : t ≤ z)
    (hw : ∀ i ∈ rough n t, 0 ≤ w i) (hM : 0 ≤ M) (hu : ∀ i ∈ rough n z, w i ≤ M)
    (hg : ∀ i ∈ rough n t \ primes n, 0 ≤ G i)
    (h1 : ∀ i ∈ rough n z \ primes n, Squarefree i → G i = 1) :
    (∑ i ∈ rough n z \ primes n, w i) ≤
      (∑ i ∈ rough n t \ primes n, G i*w i) + (2*((↑(2*n+1:ℕ):ℝ)+1)/z)*M := by
  have hs : rough n z \ primes n ⊆ rough n t \ primes n :=
    Finset.sdiff_subset_sdiff (subset ht) Finset.Subset.rfl
  calc
    _ ≤ ∑ i ∈ rough n z \ primes n, (G i*w i + if ¬Squarefree i then M else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h : Squarefree i
      · simp [h,h1 i hi h]
      rw [if_pos h]
      exact (hu i (Finset.mem_sdiff.mp hi).1).trans
        (le_add_of_nonneg_left (mul_nonneg (hg i (hs hi)) (hw i (Finset.mem_sdiff.mp (hs hi)).1)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i hi _ =>
        mul_nonneg (hg i hi) (hw i (Finset.mem_sdiff.mp hi).1)))
        (mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
          (square n hz)) hM)
      intro i hi
      obtain ⟨hs,ho⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1,ho⟩

end FiveCycle.MassRough
end

/- Upstream section MarkAvoid. -/
section
namespace FiveCycle.MarkAvoid

def miss (P : Finset ℕ) (u v : ℕ) : Prop :=
  ∀ p ∈ P, ¬ u * v ≡ 1 [MOD p]

private theorem bad_eq {P : Finset ℕ} {u v : ℕ} (hm : miss P u v) :
    MarkSplit.bad P v u = u.primeFactors := by
  have hh : MarkSplit.hits P v u = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    exact hm p hp he
  rw [MarkSplit.bad, hh, Finset.union_empty]

theorem rough {P : Finset ℕ} {u v z : ℕ} (hm : miss P u v)
    (hu : Disjoint (MassRough.small z) u.primeFactors) :
    Disjoint (PrimeMask.mask 1 z) (MarkSplit.bad P v u) := by
  rw [bad_eq hm]
  apply hu.mono_left
  intro p hp
  obtain ⟨hp, hz, _⟩ := PrimeMask.mem.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hz⟩, hp⟩

theorem prime {P : Finset ℕ} {u v z : ℕ} (hm : miss P u v) (hu : u.Prime) (hz : z < u) :
    Disjoint (PrimeMask.mask 1 z) (MarkSplit.bad P v u) := by
  apply rough hm
  rw [hu.primeFactors]
  apply Finset.disjoint_left.mpr
  intro p hp he
  obtain rfl := Finset.mem_singleton.mp he
  exact (not_le_of_gt hz) (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2

end FiveCycle.MarkAvoid
end
