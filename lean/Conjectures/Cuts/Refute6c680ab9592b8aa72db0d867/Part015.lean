import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part014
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

/- Adapted from BPSW.SieveDerivative in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical  ArithmeticFunction
open LSeries DirichletCharacter BPSW.SievePeak BPSW.SieveZero

namespace BPSW.SieveDerivative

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

end BPSW.SieveDerivative
end

/- Adapted from BPSW.SievePhi in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.SievePhi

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

end BPSW.SievePhi
end

/- Adapted from BPSW.SieveProfile in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SievePhi BPSW.SievePeak BPSW.SieveDerivative BPSW.SieveZero

namespace BPSW.SieveProfile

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

end BPSW.SieveProfile
end

/- Adapted from BPSW.SieveTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ArithmeticFunction
open BPSW.SieveDerivative BPSW.SievePeak BPSW.SieveProfile
open BPSW.SieveTwist BPSW.SieveZero

namespace BPSW.SieveTail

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

end BPSW.SieveTail
end

/- Adapted from BPSW.SieveLandau in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.SievePage

namespace BPSW.SieveLandau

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

end BPSW.SieveLandau
end

/- Adapted from BPSW.SieveEscape in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical
open Metric DirichletCharacter BPSW.SievePage BPSW.SieveLandau

namespace BPSW.SieveEscape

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

end BPSW.SieveEscape
end

/- Adapted from BPSW.SieveExponents in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.SieveExponents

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

end BPSW.SieveExponents
end

/- Adapted from BPSW.SieveLargePrime in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical
open DirichletCharacter BPSW.SievePage BPSW.SieveLandau

namespace BPSW.SieveLargePrime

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

end BPSW.SieveLargePrime
end

/- Adapted from BPSW.SieveChoice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical
open DirichletCharacter BPSW.SievePage BPSW.SieveLandau BPSW.SieveLargePrime

namespace BPSW.SieveChoice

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

end BPSW.SieveChoice
end

/- Adapted from BPSW.SieveLow in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveDerivative BPSW.SieveProfile BPSW.SieveZero BPSW.SieveChoice
open BPSW.SievePage BPSW.SieveTail

namespace BPSW.SieveLow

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

end BPSW.SieveLow
end

/- Adapted from BPSW.SieveDyadic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.SieveLow

namespace BPSW.SieveDyadic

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

end BPSW.SieveDyadic
end

/- Adapted from BPSW.BoxDecay in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxRange BPSW.BoxEstimate BPSW.BoxPrice

namespace BPSW.BoxDecay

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

end BPSW.BoxDecay
end

/- Adapted from BPSW.BoxDensity in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BoxRange BPSW.BoxEstimate BPSW.BoxDecay

namespace BPSW.BoxDensity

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

end BPSW.BoxDensity
end

/- Adapted from BPSW.BoxRate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.BoxRate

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

end BPSW.BoxRate
end

/- Adapted from BPSW.BoxPrime in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxRange BPSW.BoxEstimate BPSW.BoxDyadic BPSW.BoxPlace BPSW.BoxDensity

namespace BPSW.BoxPrime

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

end BPSW.BoxPrime
end

/- Adapted from BPSW.MassBox in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic

namespace BPSW.MassBox

open BPSW.NegFifteenFullNeighbours

variable {s m n : ℕ}

set_option maxHeartbeats 850000 in
theorem selector (n : ℕ) : Residues n ↔ n % 120120 = 12013 := by
  change Residues n ↔ Nat.ModEq (8*(3*(5*(7*(11*13))))) n 12013
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 (3*(5*(7*(11*13))))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 (5*(7*(11*13)))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 (7*(11*13))),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 (11*13)),
    ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 11 13)]
  rfl

set_option maxHeartbeats 850000 in
theorem phi : Nat.totient 120120 = 23040 := by
  rw [show (120120:ℕ) = 8*(3*(5*(7*(11*13)))) by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 (3*(5*(7*(11*13))))),
    Nat.totient_mul (by decide : Nat.Coprime 3 (5*(7*(11*13)))),
    Nat.totient_mul (by decide : Nat.Coprime 5 (7*(11*13))),
    Nat.totient_mul (by decide : Nat.Coprime 7 (11*13)),
    Nat.totient_mul (by decide : Nat.Coprime 11 13),
    show (8:ℕ) = 2^3 by decide,Nat.totient_prime_pow Nat.prime_two (by decide),
    Nat.totient_prime (by decide : Nat.Prime 3),Nat.totient_prime (by decide : Nat.Prime 5),
    Nat.totient_prime (by decide : Nat.Prime 7),Nat.totient_prime (by decide : Nat.Prime 11),
    Nat.totient_prime (by decide : Nat.Prime 13)]
  decide

set_option maxHeartbeats 850000 in
noncomputable def F (s m n : ℕ) : ℝ :=
  if n % 120120 = 12013 then BoxWeight.weight (choices s m) (2*s) (n-1) else 0

set_option maxHeartbeats 850000 in
noncomputable def center (s m : ℕ) := BoxPrime.mass s m / 23040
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
    BoxPrime.Lower (1/368640) s m := by
  rw [center,scale,prime_sum h,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hp
  have hh : Real.log (↑(2*n:ℕ):ℝ) ≤ bits s m := by
    rw [← h,X,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2
  have he : 0 ≤ BoxPrime.sum s m := by
    unfold BoxPrime.sum BoxWeight.weight
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [BoxPrime.Lower,h,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hp,mul_le_mul_of_nonneg_right hh he]

end BPSW.MassBox
end

/- Adapted from BPSW.MassSqueeze in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter

namespace BPSW.MassSqueeze

open BPSW.MassBox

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

end BPSW.MassSqueeze
end

/- Adapted from BPSW.MassRough in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic

namespace BPSW.MassRough

open BPSW.MassBox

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

end BPSW.MassRough
end

/- Adapted from BPSW.MarkAvoid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MarkAvoid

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

end BPSW.MarkAvoid
end

/- Adapted from BPSW.MarkFiber in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkFiber

open BPSW.MarkSplit BPSW.PrimeModel

variable {V T : Finset ℕ} {u v A B : ℕ}

set_option maxHeartbeats 850000 in
theorem bound (hab : A ≤ B) (hp : Primes V) (ht : T ⊆ V)
    (hv : ∀ p ∈ T, ¬p ∣ v) :
    |cost (Finset.Ioc A B) v V T - ((B:ℝ)-A) * ∏ p ∈ V, inv p| ≤ 1 := by
  have hpt : Primes T := fun p h => hp p (ht h)
  have hd : 0 < modulus T := Finset.prod_pos fun p h => (hpt p h).pos
  obtain ⟨r,hr⟩ := MarkResidue.inverse_class hd (MarkResidue.coprime_product hpt hv)
  have he : cost (Finset.Ioc A B) v V T =
      price ((Finset.Ioc A B).filter (fun n => n ≡ r [MOD modulus T]))
        (fun _ => 1) Nat.primeFactors (V \ T) := by
    rw [price,Finset.sum_filter,cost]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hf : Fiber v u V T ↔ (u ≡ r [MOD modulus T] ∧ V \ T ⊆ u.primeFactors) :=
      and_congr_left' ((MarkResidue.product_iff hpt u v).trans (hr u))
    simp only [hf,ite_and]
  have hi : ∏ p ∈ T, inv p = 1/(modulus T:ℝ) := by
    simp only [inv,Finset.prod_div_distrib,Finset.prod_const_one,modulus,Nat.cast_prod]
  have hx : ((B:ℝ)-A) * ∏ p ∈ V, inv p =
      (((B:ℝ)-A)/modulus T) * ∏ p ∈ V \ T, inv p := by
    rw [← Finset.prod_sdiff ht,hi]
    ring
  rw [he,hx]
  refine PrimeClassPrice.bound r hab hd (fun p h => hp p (Finset.mem_sdiff.mp h).1) ?_
  intro p h hdv
  obtain ⟨hl,hu⟩ := Finset.mem_sdiff.mp h
  have hh : p ∈ (modulus T).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp p hl,hdv,hd.ne'⟩
  rw [modulus,Nat.primeFactors_prod hpt] at hh
  exact hu hh

end BPSW.MarkFiber
end

/- Adapted from BPSW.MassClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortSieve BPSW.ShortCount
open BPSW.PrimeModel BPSW.PrimeMask BPSW.PrimeSift BPSW.MassRough BPSW.ShortTail

namespace BPSW.MassClass

variable {m z r n a : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def V (z : ℕ) := model (mask 1 z) inv

set_option maxHeartbeats 850000 in
def slice (n z m a : ℕ) := (rough n z).filter fun i => Nat.ModEq m i a

set_option maxHeartbeats 850000 in
private theorem eq_count (ha : Nat.Coprime a m) :
    count (base n (2*n) m a) (fun _ => 1) Nat.primeFactors (mask m z) =
    ((slice n z m a).card:ℝ) := by
  rw [count,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext i
  simp only [base,slice,rough,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hi,hc⟩,hd⟩
    refine ⟨⟨hi,Finset.disjoint_left.mpr ?_⟩,hc⟩
    intro p hp h
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hp
    refine Finset.disjoint_left.mp hd (mem.mpr ⟨hp,(Finset.mem_Icc.mp hl).2,?_⟩) h
    intro hm
    have hu := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
    have hh := Nat.modEq_zero_iff_dvd.mp ((hc.of_dvd hm).symm.trans hu)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes ha hh hm)
  · rintro ⟨⟨hi,hd⟩,hc⟩
    refine ⟨⟨hi,hc⟩,hd.mono_left ?_⟩
    intro p hp
    obtain ⟨hp,hl,_⟩ := mem.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hl⟩,hp⟩

set_option maxHeartbeats 850000 in
theorem bounds (hz : 1 ≤ z) (hm : 0 < m) (ha : Nat.Coprime a m)
    (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n/(m:ℝ) * ((1-fee r) * model (mask m z) inv) - (z:ℝ)^(2*r+5) ≤
      ((slice n z m a).card:ℝ) ∧
    ((slice n z m a).card:ℝ) ≤
      n/(m:ℝ) * (model (mask m z) inv / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  obtain ⟨s,h,herr⟩ := uniform z hz (mask m z) (prime m z) (fun _ hi => (mem.mp hi).2.1)
    r hr inv (fun _ hi => limits hi)
  have hg (p) (hp : p ∈ mask m z) : 0 ≤ inv p ∧ inv p ≤ 1 :=
    ⟨(limits hp).1,(limits hp).2.1.trans (by norm_num)⟩
  have hh : n ≤ 2*n := by omega
  have hs : scale n (2*n) m = n/(m:ℝ) := by
    unfold scale
    push_cast
    ring
  have hn : 0 ≤ scale n (2*n) m := by rw [hs]; positivity
  obtain ⟨hl,hu⟩ := estimate s h herr he hg hn (base n (2*n) m a)
    (fun _ => 1) (fun _ _ => zero_le_one) Nat.primeFactors
  let t : Pack (mask m z) (z^(2*r+4)*z) z :=
    ⟨lower s,∅,fun U hU => (Finset.mem_union.mp hU).elim (s.iu U) (s.ib U),
      by simp [inside],by simp,lower_level s hz,by simp [level]⟩
  have ht := PrimeSift.error a t hh hm
  have hb := PrimeSift.error a s hh hm
  rw [← eq_count ha,← hs]
  refine ⟨le_trans (sub_le_sub_left ?_ _) hl,hu.trans (add_le_add le_rfl ?_)⟩
  · simpa only [t,Nat.cast_mul,Nat.cast_pow,show 2*r+5 = 2*r+4+1 by omega,
      pow_succ (z:ℝ) (2*r+4)] using ht
  · rw [Nat.cast_pow] at hb
    exact hb.trans (pow_le_pow_right₀ (by exact_mod_cast hz) (by omega))

set_option maxHeartbeats 850000 in
theorem plain (hz : 1 ≤ z) (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n * ((1-fee r) * V z) - (z:ℝ)^(2*r+5) ≤ ((rough n z).card:ℝ) ∧
    ((rough n z).card:ℝ) ≤ n * (V z / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  have hh : slice n z 1 1 = rough n z := by
    ext i
    simp [slice,Nat.ModEq,Nat.mod_one]
  simpa only [hh,Nat.cast_one,div_one,V] using
    bounds hz (by decide : 0 < 1) (by decide : Nat.Coprime 1 1) hr he n

end BPSW.MassClass
end

/- Adapted from BPSW.MarkModel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeMask BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkModel

set_option maxHeartbeats 650000 in
noncomputable def g (P : Finset ℕ) (p : ℕ) : ℝ :=
  (if p ∈ P then 2 else 1) * inv p

set_option maxHeartbeats 650000 in
noncomputable def E (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1/((p:ℝ)-1))

set_option maxHeartbeats 650000 in
private theorem factor (p : ℕ) (hp : 5 ≤ p) :
    1 - 2*inv p = (1 - inv p)*(1 - 1/((p:ℝ)-1)) := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (p:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (p:ℝ)-1 ≠ 0 := ne_of_gt (by linarith)
  unfold inv
  field_simp [h0, h1]
  ring

set_option maxHeartbeats 650000 in
theorem model_eq {P : Finset ℕ} {z : ℕ} (hsub : P ⊆ mask 1 z)
    (hP : ∀ p ∈ P, 5 ≤ p) :
    model (mask 1 z) (g P) = MassClass.V z * E P := by
  let S := mask 1 z
  let f (p : ℕ) := if p ∈ P then 1 - 1/((p:ℝ)-1) else 1
  have hfilter : S.filter (fun p => p ∈ P) = P := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hp => ⟨hsub hp, hp⟩⟩
  have he : E P = ∏ p ∈ S, f p := by
    unfold f
    rw [← Finset.prod_filter, hfilter, E]
  change model S (g P) = model S inv * E P
  rw [he, model, model, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ P
  · simpa only [g, f, if_pos hp] using factor p (hP p hp)
  · simp only [g, f, if_neg hp, one_mul, mul_one]

set_option maxHeartbeats 650000 in
theorem limits {P : Finset ℕ} {z p : ℕ} (hP : ∀ q ∈ P, 5 ≤ q) (hp : p ∈ mask 1 z) :
    0 ≤ g P p ∧ g P p ≤ 1/2 ∧ g P p ≤ 3/(p:ℝ) := by
  by_cases h : p ∈ P
  · have hp5 : (5:ℝ) ≤ p := by exact_mod_cast (hP p h)
    have hp0 : (0:ℝ) < p := by linarith
    rw [g, if_pos h, inv, ← mul_div_assoc, mul_one]
    exact ⟨div_nonneg (by norm_num) hp0.le,
      (div_le_iff₀ hp0).mpr (by linarith),
      div_le_div_of_nonneg_right (by norm_num) hp0.le⟩
  · simpa only [g, if_neg h, one_mul] using PrimeMask.limits hp

set_option maxHeartbeats 650000 in
theorem E_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, 5 ≤ p) : 0 ≤ E P := by
  unfold E
  refine Finset.prod_nonneg fun p hp => ?_
  have h : (5:ℝ) ≤ p := by exact_mod_cast (hP p hp)
  exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))

end BPSW.MarkModel
end

/- Adapted from BPSW.MarkCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkCost

open BPSW.MarkSplit BPSW.PrimeModel BPSW.MarkModel

variable {V P : Finset ℕ} {v A B : ℕ}

set_option maxHeartbeats 850000 in
theorem identity (V P : Finset ℕ) (d : ℝ) :
    d * (∏ p ∈ V, g P p) =
      ∑ _T ∈ (V ∩ P).powerset, d * ∏ p ∈ V, inv p := by
  have he : V.filter (fun p => p ∈ P) = V ∩ P := by ext; simp
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  unfold g
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,he,Finset.prod_const]
  ring

set_option maxHeartbeats 850000 in
theorem bound (hab : A ≤ B) (hp : Primes V) (hv : ∀ p ∈ P, ¬p ∣ v) :
    |price (Finset.Ioc A B) (fun _ => 1) (bad P v) V -
      ((B:ℝ)-A) * ∏ p ∈ V, g P p| ≤ (modulus V:ℝ) := by
  rw [MarkSplit.split,identity,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (T : Finset ℕ) (ht : T ∈ (V ∩ P).powerset) :
      |cost (Finset.Ioc A B) v V T - ((B:ℝ)-A) * ∏ p ∈ V, inv p| ≤ 1 := by
    have hh := Finset.mem_powerset.mp ht
    exact MarkFiber.bound hab hp (fun _ h => (Finset.mem_inter.mp (hh h)).1)
      (fun p h => hv p (Finset.mem_inter.mp (hh h)).2)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powerset,Nat.cast_le]
  have hl : (V ∩ P).card ≤ V.card := Finset.card_le_card Finset.inter_subset_left
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p h => (hp p h).two_le

end BPSW.MarkCost
end

/- Adapted from BPSW.MarkSieve in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkSieve

open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortSieve BPSW.PrimeMask BPSW.MarkSplit BPSW.MarkModel

variable {P : Finset ℕ} {v A B z M : ℕ}

set_option maxHeartbeats 850000 in
theorem error (s : Pack (mask 1 z) M z) (hab : A ≤ B) (hv : ∀ p ∈ P, ¬p ∣ v) :
    err s.U (price (Finset.Ioc A B) (fun _ => 1) (bad P v))
      (g P) ((B:ℝ)-A) ≤ (M:ℝ)^2 := by
  calc
    _ ≤ ∑ _V ∈ s.U, (M:ℝ) := by
      refine Finset.sum_le_sum fun V hV => ?_
      have hp : Primes V := fun p h => (prime 1 z) p (s.iu _ hV h)
      exact (MarkCost.bound hab hp hv).trans (Nat.cast_le.mpr (s.lu _ hV))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (PrimeSift.length s (prime 1 z))) (Nat.cast_nonneg _)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem bound (hab : A ≤ B) (hz : 1 ≤ z) (hsub : P ⊆ mask 1 z)
    (hP : ∀ p ∈ P, 5 ≤ p) (hv : ∀ p ∈ P, ¬p ∣ v) :
    count (Finset.Ioc A B) (fun _ => 1) (bad P v) (mask 1 z) ≤
      2 * ((B:ℝ)-A) * MassClass.V z * E P + (z:ℝ)^880 := by
  obtain ⟨s,h,herr⟩ := uniform z hz (mask 1 z) (prime 1 z) (fun _ hr => (mem.mp hr).2.1)
    218 ⟨109,rfl⟩ (g P) (fun _ hr => MarkModel.limits hP hr)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hn := sub_nonneg.mpr (Nat.cast_le.mpr hab : (A:ℝ) ≤ B)
  have hg (r) (hr : r ∈ mask 1 z) : 0 ≤ g P r ∧ g P r ≤ 1 :=
    ⟨(MarkModel.limits hP hr).1,(MarkModel.limits hP hr).2.1.trans (by norm_num)⟩

  have hh := (estimate s h herr (by linarith only [he]) hg hn
    (Finset.Ioc A B) (fun _ => 1) (fun _ _ => zero_le_one) (bad P v)).2
  have hp : 0 ≤ model (mask 1 z) (g P) :=
    Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hg r hr).2
  have hdiv : model (mask 1 z) (g P) / (1 - ShortTail.fee 218) ≤ 2 * model (mask 1 z) (g P) := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he hp]
  refine hh.trans (add_le_add ((mul_le_mul_of_nonneg_left hdiv hn).trans_eq ?_)
    ((error s hab hv).trans_eq ?_))
  · rw [MarkModel.model_eq hsub hP]
    ring
  · rw [Nat.cast_pow,← pow_mul]

end BPSW.MarkSieve
end

/- Adapted from BPSW.MassGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.BoxDyadic

namespace BPSW.MassGrid

set_option maxHeartbeats 650000 in
theorem widths {s m u p L : ℕ} (hs : 100 ≤ s) (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hu : 1 ≤ u) (hm : 4*p*L*u ≤ m) :
    m ≤ left s m ∧ 3*m + left s m ≤ right s m ∧
      bits s m < left s m * (4*s+1) ∧
      right s m * (2*s) + m + u + 1 ≤ bits s m ∧
      (p*u+u)*L ≤ m ∧ m + 1 ≤ bits s m := by
  have hw : (p*u+u)*L ≤ m := calc
    _ = (p+1)*u*L := by ring
    _ ≤ (4*p)*u*L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right u (show p+1 ≤ 4*p by omega))
    _ = 4*p*L*u := by ring
    _ ≤ m := hm
  have hum : u ≤ m := calc
    _ ≤ p*u+u := Nat.le_add_left _ _
    _ ≤ (p*u+u)*L := Nat.le_mul_of_pos_right _ hL
    _ ≤ m := hw
  have hmpos : 0 < m := hu.trans hum
  have hsm : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have hssm : 100 * (s*m) ≤ s*s*m := by
    rw [mul_assoc s]
    exact Nat.mul_le_mul_right _ hs
  have hleft : left s m + 9*m = 12*s*m := by
    unfold left
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hright : right s m + 3*m = 12*s*m := by
    unfold right
    rw [mul_comm m, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hslack : right s m * (2*s) + 6*(s*m) = bits s m := by
    unfold bits
    nlinarith only [congrArg (fun x => x*s) hright]
  refine ⟨?_, ?_, ?_, ?_, hw, ?_⟩
  · linarith only [hsm, hleft]
  · linarith only [hleft, hright]
  · unfold bits
    nlinarith only [hleft, congrArg (fun x => x*s) hleft, hssm, hsm, hmpos]
  · omega
  · calc
      m + 1 ≤ 24 * (s*s*m) := by omega
      _ = bits s m := by unfold bits; ring

set_option maxHeartbeats 650000 in
theorem ramp {K w p u m : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w) (hu : 4*p+3 ≤ u)
    (hl : w*u ≤ m) (hh : m < w*(u+1)) :
    4*K*w*(p*u) ≤ (4*p+1)*(K*m-1) ∧
      (4*p+3)*(K*m) ≤ 4*K*w*(p*u+u) := by
  have hfloor := Nat.mul_le_mul_left K hl
  have huK : u ≤ K*(w*u) :=
    (Nat.le_mul_of_pos_left u hw).trans (Nat.le_mul_of_pos_left _ hK)
  have hKm : 1 ≤ K*m := by omega
  have hpay : 4*K*w*(p*u) + (4*p+1) ≤ (4*p+1)*(K*m) := calc
    _ ≤ 4*K*w*(p*u) + K*(w*u) := Nat.add_le_add_left (by omega) _
    _ = (4*p+1)*(K*(w*u)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hfloor
  have hsub : (4*p+1)*(K*m-1) + (4*p+1) = (4*p+1)*(K*m) := by
    simpa only [mul_add, mul_one] using congrArg (fun x => (4*p+1)*x) (Nat.sub_add_cancel hKm)
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ (4*p+3)*(K*(w*(u+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh.le)
    _ = K*w*((4*p+3)*u + (4*p+3)) := by ring
    _ ≤ K*w*((4*p+3)*u + u) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)
    _ = _ := by ring

end BPSW.MassGrid
end

/- Adapted from BPSW.MassProgression in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortPair BPSW.PrimeModel BPSW.PrimeMask BPSW.MassClass
open BPSW.MassRough BPSW.ShortTail

namespace BPSW.MassProgression

variable {q d z r a : ℕ}

set_option maxHeartbeats 850000 in
theorem convert (hq : 0 < q) (hz : q ≤ z)
    (hd : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d) :
    model (mask (q*d) z) inv * q.totient = q * V z := by
  have he : mask 1 z = mask (q*d) z ∪ q.primeFactors := by
    ext p
    rw [Finset.mem_union,mem,mem,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp,hl,_⟩
      by_cases h : p ∣ q
      · exact Or.inr ⟨hp,h,hq.ne'⟩
      exact Or.inl ⟨hp,hl,fun hm => (hp.dvd_mul.mp hm).elim h (hd p hp hl)⟩
    · rintro (⟨hp,hl,_⟩|⟨hp,hu,_⟩)
      · exact ⟨hp,hl,hp.not_dvd_one⟩
      exact ⟨hp,(Nat.le_of_dvd hq hu).trans hz,hp.not_dvd_one⟩
  have hs : Disjoint (mask (q*d) z) q.primeFactors := Finset.disjoint_left.mpr
    fun _ h hh => (mem.mp h).2.2 (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hh) _)
  rw [totient,V,he,model,model,model,Finset.prod_union hs]
  ring

set_option maxHeartbeats 850000 in
noncomputable def hits (n z q a d : ℕ) :=
  ∑ i ∈ rough n z, if Nat.ModEq q i a ∧ d ∣ i-1 then (1:ℝ) else 0

set_option maxHeartbeats 850000 in
theorem bounds (hq : 0 < q) (hz : q ≤ z) (ha : Nat.Coprime a q)
    (hd : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d) (hd' : 0 < d)
    (hr : Even r) (he : fee r < 1) (n : ℕ) :
    n/(q.totient:ℝ) * (1/(d:ℝ)) * ((1-fee r) * V z) - (z:ℝ)^(2*r+5) ≤
      hits n z q a d ∧
    hits n z q a d ≤
      n/(q.totient:ℝ) * (1/(d:ℝ)) * (V z / (1-fee r)) + (z:ℝ)^(2*r+5) := by
  have hc : Nat.Coprime q d := by
    by_contra hf
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
    exact hd p hp ((Nat.le_of_dvd hq h1).trans hz) h2
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hc a 1
  have hcop : Nat.Coprime b (q*d) :=
    Nat.Coprime.mul_right (hb.gcd_eq.trans ha) (hb'.gcd_eq.trans (Nat.gcd_one_left _))
  have hs : hits n z q a d = ((slice n z (q*d) b).card:ℝ) := by
    rw [hits,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext i
    simp only [slice,Finset.mem_filter]
    refine and_congr_right fun hi => ?_
    have hl := (Nat.zero_le n).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,← Nat.modEq_iff_dvd' hl]
    exact and_congr ⟨fun h => h.trans hb.symm,fun h => h.trans hb⟩
      ⟨fun h => h.symm.trans hb'.symm,fun h => (h.trans hb').symm⟩
  have ht := Nat.totient_pos.mpr hq
  have hf : n/(↑(q*d:ℕ):ℝ) * model (mask (q*d) z) inv =
      n/(q.totient:ℝ) * (1/(d:ℝ)) * V z := by
    rw [Nat.cast_mul]
    field_simp
    linarith only [congrArg (fun x : ℝ => n*x) (convert hq hz hd)]
  have hw := MassClass.bounds (hq.trans_le hz) (Nat.mul_pos hq hd') hcop hr he n
  rw [mul_left_comm (↑n / ↑(q*d:ℕ):ℝ), hf,← mul_div_assoc _ _ (1-fee r),hf] at hw
  rw [hs,mul_left_comm _ (1-fee r),← mul_div_assoc _ _ (1-fee r)]
  exact hw

end BPSW.MassProgression
end

/- Adapted from BPSW.MassSlots in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BoxDyadic BPSW.BoxWeight BPSW.MassClass BPSW.MassRough
open BPSW.MassProgression BPSW.MassBox BPSW.ShortTail

namespace BPSW.MassSlots

variable {s m z r : ℕ}

set_option maxHeartbeats 850000 in
theorem sum_hits (s m n z : ℕ) :
    (∑ i ∈ rough n z, F s m i) =
      ∑ v : Slots (choices s m) (2*s), hits n z 120120 12013 (base v) := by
  unfold hits
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F,formula]
  by_cases h : i % 120120 = 12013
  · have hh : Nat.ModEq 120120 i 12013 := h
    simp only [if_pos h,hh,true_and]
  have hh : ¬ Nat.ModEq 120120 i 12013 := h
  simp [hh,h]

set_option maxHeartbeats 850000 in
theorem bounds (hz : 120120 ≤ z) (hu : z ≤ 2^left s m) (hr : Even r)
    (he : fee r < 1) (n : ℕ) :
    n * center s m * ((1-fee r) * V z) - BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5)
      ≤ (∑ i ∈ rough n z, F s m i) ∧
    (∑ i ∈ rough n z, F s m i) ≤
      n * center s m * (V z / (1-fee r)) + BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5) := by
  let A := choices s m
  let k := 2*s
  have hc (v : Slots A k) : 0 < base v :=
    Finset.prod_pos fun i _ => (Finset.mem_filter.mp (v i).property).2.pos
  have hD (v : Slots A k) : base v ≤ D s m := by
    have hh : base v ≤ ∏ _i : Fin k, 2^right s m :=
      Finset.prod_le_prod' fun i _ =>
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (v i).property).1).2
    simpa [k,D,pow_mul] using hh
  have hd (v : Slots A k) (p : ℕ) (hp : p.Prime) (hl : p ≤ z) : ¬p ∣ base v := by
    intro hh
    obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (v i).val)).mp hh
    obtain ⟨hb,hp'⟩ := Finset.mem_filter.mp (v i).property
    rw [(Nat.prime_dvd_prime_iff_eq hp hp').mp hi] at hl
    exact (not_lt.mpr (hl.trans hu)) (Finset.mem_Ioc.mp hb).1
  have hh (v : Slots A k) :=
    MassProgression.bounds (by decide : 0 < 120120) hz
      (by decide : Nat.Coprime 12013 120120) (hd v) (hc v) hr he n
  have hcost (v : Slots A k) : (z:ℝ)^(2*r+5) ≤
      1/(base v:ℝ) * D s m * (z:ℝ)^(2*r+5) := by
    apply le_mul_of_one_le_left (by positivity)
    rw [one_div,inv_mul_eq_div,one_le_div (by exact_mod_cast hc v)]
    exact_mod_cast hD v
  have heq : n * center s m = n/(↑(Nat.totient 120120):ℝ) * BoxPrime.mass s m := by
    rw [MassBox.phi,center]; push_cast; ring
  rw [heq,sum_hits]
  unfold BoxPrime.mass mass
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum fun v _ => (sub_le_sub_left (hcost v) _).trans (hh v).1,
    Finset.sum_le_sum fun v _ => (hh v).2.trans (add_le_add le_rfl (hcost v))⟩

end BPSW.MassSlots
end

/- Adapted from BPSW.MassBand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeMask BPSW.ShortPair BPSW.PrimeModel

namespace BPSW.MassBand

set_option maxHeartbeats 650000 in
private theorem product_loss {S : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - model S f ≤ ∑ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp [model]
  | @insert p S hp ih =>
    have hp0 := (h p (Finset.mem_insert_self _ _)).1
    have hs (q : ℕ) (hq : q ∈ S) := h q (Finset.mem_insert_of_mem hq)
    have hprod : model S f ≤ 1 := by
      unfold model
      calc
        _ ≤ ∏ _q ∈ S, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun q hq => sub_nonneg.mpr (hs q hq).2)
            (fun q hq => sub_le_self _ (hs q hq).1)
        _ = 1 := Finset.prod_const_one
    rw [model, Finset.prod_insert hp, Finset.sum_insert hp]
    change 1 - (1 - f p) * model S f ≤ f p + ∑ q ∈ S, f q
    calc
      _ = f p * model S f + (1 - model S f) := by ring
      _ ≤ f p * 1 + ∑ q ∈ S, f q := add_le_add (mul_le_mul_of_nonneg_left hprod hp0) (ih hs)
      _ = _ := by rw [mul_one]

set_option maxHeartbeats 650000 in
theorem upper (t j : ℕ) (ht : 1 < t) :
    model (mask 1 t) inv - model (mask 1 (t * 2^j)) inv ≤
      model (mask 1 t) inv * ((j : ℝ) * (3528 / Real.log t)) := by
  let A := mask 1 t
  let B := mask 1 (t * 2^j)
  have htB : t ≤ t * 2^j := Nat.le_mul_of_pos_right _ (by positivity)
  have hab : A ⊆ B := by
    intro p hp
    obtain ⟨hpp, hpt, hp1⟩ := PrimeMask.mem.mp hp
    exact PrimeMask.mem.mpr ⟨hpp, hpt.trans htB, hp1⟩
  have hmodel : model B inv = model A inv * model (B \ A) inv := by
    calc
      _ = model (A ∪ (B \ A)) inv := by rw [Finset.union_comm, Finset.sdiff_union_of_subset hab]
      _ = _ := by simp only [model, Finset.prod_union Finset.disjoint_sdiff]
  have hBounds : ∀ p ∈ B \ A, 0 ≤ inv p ∧ inv p ≤ 1 := fun p hp =>
    ⟨(limits (Finset.mem_sdiff.mp hp).1).1,
      (limits (Finset.mem_sdiff.mp hp).1).2.1.trans (by norm_num)⟩
  have hSeries : (∑ p ∈ B \ A, inv p) ≤ (j : ℝ) * (3528 / Real.log t) := by
    have h := PrimeBand.upper (Z := t) (m := 1) (S := B \ A) 0 ht (by decide)
      (by simpa using ht.le) j (by
        intro p hp
        obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hpp, hpt, hp1⟩ := PrimeMask.mem.mp hpB
        have hlt : t < p := lt_of_not_ge fun h => hpA (PrimeMask.mem.mpr ⟨hpp, h, hp1⟩)
        exact ⟨hpp, hlt, hpt, Nat.modEq_one⟩)
    simpa [inv] using h
  have hA : 0 ≤ model A inv := by
    unfold model
    exact Finset.prod_nonneg fun p hp =>
      sub_nonneg.mpr ((limits hp).2.1.trans (by norm_num))
  change model A inv - model B inv ≤ _
  calc
    _ = model A inv * (1 - model (B \ A) inv) := by rw [hmodel]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((product_loss hBounds).trans hSeries) hA

end BPSW.MassBand
end

/- Adapted from BPSW.MassDyad in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter

namespace BPSW.MassDyad

set_option maxHeartbeats 650000 in
private def interval (n : ℕ) : Finset ℕ := (Finset.Ioc n (2*n)).filter Nat.Prime

set_option maxHeartbeats 650000 in
private theorem central_bound {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) * (2*n)^(interval n).card := by
  let S := (Finset.range (2*n/3+1)).filter Nat.Prime
  let T := interval n
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hn₀ : 0 < 2*n := by omega
  have hS : S ⊆ Finset.range (2*n+1) := by
    intro p hp
    have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr (by omega)
  have hT : T ⊆ Finset.range (2*n+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
  have hdis : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hpt
    have hs := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have ht := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpt).1).1
    omega
  have hsplit : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ T, f p := by
    rw [← Finset.prod_union hdis, ← n.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_subset (Finset.union_subset hS hT)
    intro q hq hnot
    by_cases hqp : q.Prime
    · have hqsmall : q ≤ n := by
        by_contra! h
        exact hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨h, Nat.le_of_lt_succ (Finset.mem_range.mp hq)⟩, hqp⟩)))
      have hqlarge : 2*n < 3*q := by
        by_contra! h
        have hle : q ≤ 2*n/3 := by omega
        exact hnot (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hqp⟩)))
      simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hqsmall hqlarge,
        pow_zero]
    · simp [f, Nat.factorization_eq_zero_of_not_prime n.centralBinom hqp]
  have hsmall : (∏ p ∈ S, f p) ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' (fun p _ => show f p ≤ 2*n from
        Nat.pow_factorization_choose_le hn₀)).trans ?_
      have hsub : S.filter (fun p => p ≤ Nat.sqrt (2*n)) ⊆ Finset.Icc 1 (Nat.sqrt (2*n)) := by
        intro p hp
        obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2.one_le, hle⟩
      have hc : (S.filter fun p => p ≤ Nat.sqrt (2*n)).card ≤ Nat.sqrt (2*n) :=
        (Finset.card_le_card hsub).trans_eq (by simp)
      rw [Finset.prod_const]
      exact Nat.pow_le_pow_right hn₀ hc
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' (g := fun p : ℕ => p) (fun p hp => ?_)).trans ?_
      · obtain ⟨hs, hgt⟩ := Finset.mem_filter.mp hp
        have hp' := (Finset.mem_filter.mp hs).2
        have he := Nat.factorization_choose_le_one (k := n) (Nat.sqrt_lt'.mp (not_le.mp hgt))
        exact (Nat.pow_le_pow_right hp'.pos he).trans_eq (pow_one _)
      · exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have hlarge : (∏ p ∈ T, f p) ≤ (2*n)^T.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨hpI, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hpI
    have he : 2*n < p^2 := by
      rw [pow_two]
      have hh := Nat.mul_le_mul (show 2 ≤ p by omega) (show n+1 ≤ p by omega)
      omega
    exact ((Nat.pow_le_pow_right hp'.pos (Nat.factorization_choose_le_one he)).trans_eq
      (pow_one _)).trans hhi
  rw [hsplit]
  exact Nat.mul_le_mul hsmall hlarge

set_option maxHeartbeats 650000 in
private theorem log_error {n : ℕ} (hn : (200 : ℕ)^4 ≤ n) :
    Real.log (n : ℝ) + (Nat.sqrt (2*n) : ℝ)*Real.log (↑(2*n : ℕ) : ℝ) ≤ (n : ℝ)/12 := by
  let q : ℝ := ↑(2*n : ℕ)
  let z := Real.sqrt (Real.sqrt q)
  have hq : q = 2*(n : ℝ) := by dsimp [q]; push_cast; rfl
  have hn₁ : (200 : ℝ)^4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hq₁ : (200 : ℝ)^4 ≤ q := by rw [hq]; linarith
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hz₂ : z^2 = Real.sqrt q := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hz₄ : z^4 = q := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hz₂, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hz : (200 : ℝ) ≤ z :=
    (pow_le_pow_iff_left₀ (by norm_num) hz₀ (by decide : (4 : ℕ) ≠ 0)).mp (hq₁.trans_eq hz₄.symm)
  have hlogq : Real.log q ≤ 4*z := by
    rw [← hz₄, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < z by linarith)]
  have hlogn : Real.log (n : ℝ) ≤ 4*z :=
    (Real.log_le_log (by linarith : 0 < (n : ℝ)) (by rw [hq]; linarith)).trans hlogq
  have hsqrt : (Nat.sqrt (2*n) : ℝ) ≤ z^2 := by
    rw [hz₂]
    exact Real.nat_sqrt_le_real_sqrt
  have hqlog₀ : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hz₃ : z ≤ z^3 := le_self_pow₀ (by linarith) (by decide)
  have hlarge : 8*z^3 ≤ (n : ℝ)/12 := by
    have h := mul_le_mul_of_nonneg_right hz (pow_nonneg hz₀ 3)
    rw [← pow_succ', hz₄, hq] at h
    linarith only [h, pow_nonneg hz₀ 3]
  change Real.log (n : ℝ) + (Nat.sqrt (2*n) : ℝ)*Real.log q ≤ _
  calc
    _ ≤ 4*z+z^2*(4*z) := add_le_add hlogn (mul_le_mul hsqrt hlogq hqlog₀ (sq_nonneg _))
    _ = 4*z+4*z^3 := by ring
    _ ≤ 8*z^3 := by linarith only [hz₃]
    _ ≤ _ := hlarge

set_option maxHeartbeats 650000 in
theorem lower : ∀ᶠ n : ℕ in atTop,
    (n : ℝ)/4 ≤ Real.log (↑(2*n : ℕ) : ℝ)*(((Finset.Ioc n (2*n)).filter Nat.Prime).card : ℝ) := by
  filter_upwards [eventually_ge_atTop ((200 : ℕ)^4)] with n hn
  have hn' : 2 < n := (by norm_num : 2 < (200 : ℕ)^4).trans_le hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc₀ : (0 : ℝ) < n.centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have hq₀ : (0 : ℝ) < (↑(2*n : ℕ) : ℝ) := by positivity
  have hlo : (4 : ℝ)^n ≤ (n : ℝ)*(n.centralBinom : ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n (by omega)).le
  have hloglo := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow, Real.log_mul hn₀.ne' hc₀.ne'] at hloglo
  have hup : (n.centralBinom : ℝ) ≤ (↑(2*n : ℕ) : ℝ)^Nat.sqrt (2*n) *
      (4 : ℝ)^(2*n/3 : ℕ) * (↑(2*n : ℕ) : ℝ)^(interval n).card := by
    exact_mod_cast central_bound hn'
  have hlogup := Real.log_le_log hc₀ hup
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    at hlogup
  simp only [Real.log_pow] at hlogup
  have h4 : 1 ≤ Real.log 4 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num at h ⊢
    linarith
  have hdiv : (↑(2*n/3 : ℕ) : ℝ) ≤ 2*(n : ℝ)/3 := by
    calc
      _ ≤ (↑(2*n : ℕ) : ℝ)/3 := Nat.cast_div_le
      _ = _ := by push_cast; rfl
  have hc := mul_le_mul_of_nonneg_right hdiv (show 0 ≤ Real.log 4 by linarith)
  have hmargin := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (n : ℝ)/3 by positivity)
  have he := log_error hn
  change _ ≤ Real.log (↑(2*n : ℕ) : ℝ)*((interval n).card : ℝ)
  linarith only [hloglo, hlogup, hc, hmargin, he]

end BPSW.MassDyad
end

/- Adapted from BPSW.MassCriterion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter
open BPSW.BoxDyadic (X)

namespace BPSW.MassCriterion

open BPSW.MassBox BPSW.MassRough

variable {s m n z t : ℕ} {M : ℝ} {G : ℕ → ℝ}

set_option maxHeartbeats 850000 in
def Gap (s m n z t : ℕ) :=
  -(center s m/64) ≤ scale n*((∑ p ∈ rough n z, F s m p) - center s m*(rough n t).card)

set_option maxHeartbeats 850000 in
def Price (s m n z : ℕ) (M : ℝ) :=
  scale n * (2*((↑(2*n+1:ℕ):ℝ)+1)/z*M) ≤ center s m/64

set_option maxHeartbeats 850000 in
structure Smooth (s m n z t : ℕ) (G : ℕ → ℝ) : Prop where
  range : ∀ i ∈ rough n t \ primes n, 0 ≤ G i ∧ G i ≤ 1
  full : ∀ i ∈ rough n z \ primes n, Squarefree i → G i = 1
  signed : scale n*(∑ i ∈ rough n t \ primes n, G i*(F s m i-center s m)) ≤ center s m/16

set_option maxHeartbeats 850000 in
structure Ready (s m n z t : ℕ) (M : ℝ) : Prop where
  dyad : X s m = 2*n
  large : 0 < n
  lo : 2 ≤ t
  order : t ≤ z
  hi : z ≤ n
  pos : 0 ≤ M
  cap : ∀ i ∈ rough n z, F s m i ≤ M
  square : Price s m n z M
  sieve : Gap s m n z t

set_option maxHeartbeats 850000 in
theorem lower (h : Ready s m n z t M) (hg : Smooth s m n z t G)
    (hp : (n:ℝ)/4 ≤ Real.log (↑(2*n:ℕ):ℝ)*((primes n).card:ℝ)) :
    BoxPrime.Lower (1/368640) s m := by
  have hn := h.large
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hw (i) (_hi : i ∈ rough n t) : 0 ≤ F s m i := by
    unfold F BoxWeight.weight
    split <;> positivity
  have hu := MassRough.bound (h.lo.trans h.order) h.order hw h.pos h.cap
    (fun i hi => (hg.range i hi).1) hg.full
  have hs : 0 ≤ scale n := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))) (Nat.cast_nonneg _)
  apply MassBox.lower hn h.dyad
  refine MassSqueeze.bound (prime_subset h.hi) (prime_subset (h.order.trans h.hi))
    hc ?_ h.sieve ?_ (fun i hi => (hg.range i hi).2) hg.signed le_rfl
  · rw [scale,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hp]
  · have hh := mul_le_mul_of_nonneg_left hu hs
    rw [mul_add] at hh
    exact hh.trans (add_le_add le_rfl h.square)

set_option maxHeartbeats 850000 in
theorem eventual (s : ℕ) :
    ∀ᶠ m : ℕ in atTop, 0 < s → ∀ {n z t M G}, Ready s m n z t M →
      Smooth s m n z t G → BoxPrime.Lower (1/368640) s m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 MassDyad.lower
  filter_upwards [eventually_ge_atTop (2*N)] with m hm
  intro hs n z t M G h hg
  have hl : m ≤ BoxDyadic.bits s m := Nat.le_mul_of_pos_left _ (by positivity)
  have hu : BoxDyadic.bits s m < 2*n := by rw [← h.dyad]; exact Nat.lt_two_pow_self
  exact lower h hg (hN n (by omega))

end BPSW.MassCriterion
end

/- Adapted from BPSW.MassGap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassClass BPSW.MassRough BPSW.MassBox BPSW.ShortTail
open BPSW.BoxDyadic (D left)

namespace BPSW.MassGap

variable {s n m z r j t : ℕ}

set_option maxHeartbeats 850000 in
theorem loss (ht : 1 < t) (hz : z = t * 2^j) (he : fee r ≤ 1/2) :
    Real.log t * (V t/(1-fee r) - (1-fee r)*V z) ≤
      3 * fee r + (j:ℝ)*(3528 / Real.log t) := by
  have hp : 0 ≤ V t := Finset.prod_nonneg fun p h =>
    sub_nonneg.mpr (le_trans (PrimeMask.limits h).2.1 (by norm_num))
  have hl := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  have hc : Real.log t * V t ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (show (t:ℝ) ≤ t+1 by linarith)) hp)
      (PrimeMask.full ht.le (PrimeMask.prime 1 t) ?_)
    exact fun p h h' => PrimeMask.mem.mpr ⟨h,h',h.not_dvd_one⟩
  have hu : V t/(1-fee r) ≤ (1+2*fee r)*V t := by
    rw [div_le_iff₀ (by linarith)]
    have hh : 1 ≤ (1+2*fee r)*(1-fee r) := by
      nlinarith only [mul_nonneg (show 0 ≤ fee r by unfold fee; positivity)
        (sub_nonneg.mpr he)]
    linarith only [mul_le_mul_of_nonneg_right hh hp]
  let b := (j:ℝ)*(3528 / Real.log t)
  have hb : 0 ≤ b := by unfold b; positivity
  have hf : 0 ≤ fee r := by unfold fee; positivity
  have hd : V t - V z ≤ V t*b := by rw [hz]; exact MassBand.upper t j ht
  have hh : V t/(1-fee r) - (1-fee r)*V z ≤ V t*(3*fee r + b) := by
    linarith only [hu,mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 1-fee r by linarith),mul_nonneg hf (mul_nonneg hp hb)]
  refine le_trans (mul_le_mul_of_nonneg_left hh hl.le) ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hc

set_option maxHeartbeats 850000 in
theorem finite {u x c a b e v w p q : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (ha : x*c*((1-e)*v) - c*p ≤ a) (hb : b ≤ x*(w/(1-e)) + q)
    (hl : u*x*(w/(1-e)-(1-e)*v) ≤ 1/128) (hd : u*(p+q) ≤ 1/128) :
    -(c/64) ≤ u*(a-c*b) := by
  have h := mul_le_mul_of_nonneg_left (sub_le_sub ha (mul_le_mul_of_nonneg_left hb hc)) hu
  linarith only [h,mul_le_mul_of_nonneg_left hl hc,mul_le_mul_of_nonneg_left hd hc]

set_option maxHeartbeats 850000 in
theorem gap (ht : 1 < t) (hz : z = t * 2^j) (hz' : 120120 ≤ z)
    (hu : z ≤ 2^left s m) (hr : Even r) (he : fee r ≤ 1/2) (hn : 0 < n)
    (hl : Real.log (↑(2*n:ℕ):ℝ) * (3 * fee r + (j:ℝ)*(3528 / Real.log t)) ≤
      Real.log t / 128)
    (hd : scale n * (23040 * D s m * (z:ℝ)^(2*r+5) + (t:ℝ)^(2*r+5)) ≤ 1/128) :
    MassCriterion.Gap s m n z t := by
  have he' : fee r < 1 := by linarith
  have ha := (MassSlots.bounds hz' hu hr he' n).1
  have hb := (MassClass.plain ht.le hr he' n).2
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ ↑(2*n:ℕ) by exact_mod_cast (show 1 ≤ 2*n by omega))
  have hs : 0 ≤ scale n := div_nonneg hh (Nat.cast_nonneg _)
  refine finite hs hc (e := fee r) (v := V z) ?_ hb ?_ hd
  · rw [show center s m * (23040 * D s m * (z:ℝ)^(2*r+5)) =
        BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5) by unfold center; ring]
    exact ha
  · apply le_of_mul_le_mul_left _ (Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht))
    rw [scale,div_mul_cancel₀ _ (by positivity),mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (loss ht hz he) hh).trans (by linarith only [hl])

end BPSW.MassGap
end

/- Adapted from BPSW.MassFee in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.ShortTail

namespace BPSW.MassFee

set_option maxHeartbeats 850000 in
structure Choice (K r p : ℕ) : Prop where
  pos : 1 ≤ p
  even : Even r
  small : fee r ≤ 1/2
  cost : 8*(K:ℝ)*(↑(2*r+5:ℕ):ℝ)*(3*fee r+7056/p) ≤ 1/128

variable {K r p u m t n : ℕ}

set_option maxHeartbeats 850000 in
theorem choose (hK : 1 ≤ K) : ∃ r p : ℕ, Choice K r p := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (SieveDyadic.dominates (70000*K*Real.exp 216) 1)
  let r := 2*(N+1)
  let L := 2*r+5
  let p := 100000000*K*L
  have hr : 1 ≤ r := by unfold r; omega
  have hL : 1 ≤ L := by unfold L; omega
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 1 ≤ p := by unfold p; exact Nat.mul_pos (Nat.mul_pos (by decide) hK) hL
  have h : 10000*(K:ℝ)*L*fee r ≤ 1 := by
    rw [fee,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    have hh := (hN r (by unfold r; omega)).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) r)
    rw [pow_one] at hh
    have hu : (L:ℝ) ≤ 7*r := by exact_mod_cast (show L ≤ 7*r by unfold L; omega)
    linarith only [hh,mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 10000*K*Real.exp 216)]
  have he : 0 ≤ fee r := by unfold fee; positivity
  have hf : 1 ≤ (K:ℝ)*L := one_le_mul_of_one_le_of_one_le hk hl
  refine ⟨r,p,hp,⟨N+1,two_mul _⟩,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hf he,h]
  · have hh : 8*(K:ℝ)*L*(7056/p) ≤ 1/256 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      unfold p
      push_cast
      linarith only [hf]
    change 8*(K:ℝ)*L*(3*fee r+7056/p) ≤ _
    linarith only [h,hh]

set_option maxHeartbeats 850000 in
theorem main (c : Choice K r p) (hu : 1 ≤ u)
    (hm : m ≤ 2*(4*p*(2*r+5))*u) (ht : t = 2^(p*u)) (hn : 2*n = 2^(K*m)) :
    Real.log (↑(2*n:ℕ):ℝ) * (3 * fee r + (u:ℝ)*(3528 / Real.log t)) ≤
      Real.log t / 128 := by
  let L := 2*r+5
  have hp := c.pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.log t = (p:ℝ)*u*Real.log 2 := by
    rw [ht,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hpos : 0 < Real.log t := by rw [he]; positivity
  have hh : (u:ℝ)*(3528 / Real.log t) ≤ 7056/p := by
    rw [← mul_div_assoc,div_le_div_iff₀ hpos (by positivity),he]
    linarith only [mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1
      (by positivity : 0 ≤ (p:ℝ)*u)]
  have hx : Real.log (↑(2*n:ℕ):ℝ) ≤ 8*(K:ℝ)*L*Real.log t := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,he]
    have h : (m:ℝ) ≤ 2*(4*(p:ℝ)*L)*u := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ K*Real.log 2)]
  have hf : 0 ≤ fee r := by unfold fee; positivity
  refine le_trans (mul_le_mul hx (add_le_add le_rfl hh)
    (by positivity) (by positivity)) ?_
  have h : 8*(K:ℝ)*L*(3*fee r+7056/p) ≤ 1/128 := c.cost
  linarith only [mul_le_mul_of_nonneg_left h hpos.le]

end BPSW.MassFee
end

/- Adapted from BPSW.MassData in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.MassBox BPSW.MassRough

namespace BPSW.MassData

set_option maxHeartbeats 850000 in
def K (s : ℕ) := 24*s*s
set_option maxHeartbeats 850000 in
def step (r p : ℕ) := 4*p*(2*r+5)
set_option maxHeartbeats 850000 in
def N (s m : ℕ) := 2^(bits s m-1)
set_option maxHeartbeats 850000 in
def lo (p u : ℕ) := 2^(p*u)
set_option maxHeartbeats 850000 in
def hi (p u : ℕ) := lo p u * 2^u
set_option maxHeartbeats 850000 in
noncomputable def capValue (s : ℕ) := (↑(4*s:ℕ):ℝ)^(2*s)

variable {s m u p r : ℕ}

set_option maxHeartbeats 850000 in
structure Facts (s m u p r : ℕ) : Prop where
  pos : 0 < N s m
  equal : X s m = 2*N s m
  zmin : 120120 ≤ hi p u
  tmin : 1 < lo p u
  order : lo p u ≤ hi p u
  zmax : hi p u ≤ N s m
  fits : hi p u ≤ 2^left s m
  exp : 2^u ≤ hi p u
  size : D s m * (hi p u)^(2*r+5) * 2^u ≤ N s m
  slots : m ≤ left s m
  width : 3*m + left s m ≤ right s m
  count : bits s m < left s m * (4*s+1)

set_option maxHeartbeats 850000 in
theorem bounds (hs : 100 ≤ s) (hp : 1 ≤ p) (hu : 17 ≤ u) (hm : step r p*u ≤ m) :
    Facts s m u p r := by
  obtain ⟨hl,hw,hc,hd,hz,hb⟩ :=
    MassGrid.widths hs hp (by omega : 1 ≤ 2*r+5) (by omega : 1 ≤ u) hm
  have he : hi p u = 2^(p*u+u) := by rw [hi,lo,pow_add]
  have hx : p*u+u ≤ m := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*r+5)).trans hz
  have hu' : 2^u ≤ hi p u := he.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ p*u+u)
  have ht : 1 < lo p u := one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (Nat.mul_pos hp (by omega : 0 < u)).ne'
  refine ⟨by unfold N; positivity,?_,?_,ht,Nat.le_mul_of_pos_right _ (by positivity),
    ?_,?_,hu',?_,hl,hw,hc⟩
  · rw [X,N,mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  · exact le_trans (by decide : 120120 ≤ 2^17)
      ((Nat.pow_le_pow_right (by decide) hu).trans hu')
  · rw [he,N]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [he]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [D,N,he,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 850000 in
theorem cap (h : Facts s m u p r) (hm : 1 ≤ m)
    (i : ℕ) (hi' : i ∈ rough (N s m) (hi p u)) : F s m i ≤ capValue s := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi').1
  rw [← h.equal] at hu
  have hn := h.pos
  have he : 1 < 2^left s m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.ne_of_gt (hm.trans h.slots))
  have hx : X s m < (2^left s m)^(4*s+1) := by
    rw [X,← pow_mul]; exact Nat.pow_lt_pow_right (by decide) h.count
  rw [F]
  split
  · exact BoxWeight.cap (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun _ hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le) he hx
      (by omega) (by omega) _
  · unfold capValue; positivity

end BPSW.MassData
end

/- Adapted from BPSW.MassCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassBox
open BPSW.BoxDyadic (D)

namespace BPSW.MassCost

variable {K w m n s t z u L : ℕ} {M μ : ℝ}

set_option maxHeartbeats 850000 in
theorem costs (hn : 0 < n) (hu : 2^u ≤ z) (ht : t ≤ z)
    (hd : D s m * z^L * 2^u ≤ n)
    (ha : 128*23041*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u)
    (hb : 512*M*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u * μ) (hc : μ ≤ center s m) (hM : 0 ≤ M) (hμ : 0 < μ) :
    scale n * (23040 * D s m * (z:ℝ)^L + (t:ℝ)^L) ≤ 1/128 ∧
    MassCriterion.Price s m n z M := by
  let h := Real.log (↑(2*n:ℕ):ℝ)
  let Y := (D s m:ℝ) * (z:ℝ)^L
  have hh : 0 ≤ h := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
  have hz : (2:ℝ)^u ≤ z := by exact_mod_cast hu
  have hz' : 0 < (z:ℝ) := lt_of_lt_of_le (by positivity) hz
  have hD : 1 ≤ D s m := by unfold D; exact Nat.pow_pos (by decide)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hd' : Y*(2:ℝ)^u ≤ n := by unfold Y; exact_mod_cast hd
  have hu' : (t:ℝ)^L ≤ Y := by
    unfold Y
    exact_mod_cast (Nat.pow_le_pow_left ht L).trans (Nat.le_mul_of_pos_left _ hD)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change 128*23041*h ≤ _ at ha
  change 512*M*h ≤ _ at hb
  constructor
  · rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change h * _ ≤ _
    have hr : h * (t:ℝ)^L ≤ h*Y := mul_le_mul_of_nonneg_left hu' hh
    have hc' := mul_le_mul_of_nonneg_right ha hy
    unfold Y at *
    linarith only [hr,hc',hd']
  · have h1 := hb.trans (mul_le_mul hz hc hμ.le (by positivity))
    rw [MassCriterion.Price,scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change h * _ ≤ _
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hz']
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hn' (mul_nonneg hh hM)]

set_option maxHeartbeats 850000 in
theorem eventual (K w : ℕ) (hM : 0 ≤ M) (hμ : 0 < μ) :
    ∀ᶠ u : ℕ in atTop, ∀ {m n : ℕ}, m ≤ 2*w*u → 2*n = 2^(K*m) →
      128*23041*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u ∧
      512*M*Real.log (↑(2*n:ℕ):ℝ) ≤ (2:ℝ)^u * μ := by
  filter_upwards [SieveDyadic.dominates (128*23041*K*2*w) 1,
    SieveDyadic.dominates (512*M*K*2*w/μ) 1] with u ha hb
  intro m n hm hn
  have hh : Real.log (↑(2*n:ℕ):ℝ) ≤ (K:ℝ)*(2*w*u) := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul]
    exact (mul_le_of_le_one_right (by positivity) SieveDyadic.log_bounds.2).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity))
  rw [pow_one] at ha hb
  rw [div_mul_eq_mul_div,div_le_iff₀ hμ] at hb
  constructor
  · linarith only [hh,ha]
  · linarith only [mul_le_mul_of_nonneg_left hh hM,hb]

end BPSW.MassCost
end

/- Adapted from BPSW.MassReady in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.MassBox BPSW.MassData BPSW.MassCriterion

namespace BPSW.MassReady

variable {s r p : ℕ}

set_option maxHeartbeats 850000 in
theorem ready (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p) :
    ∀ᶠ m : ℕ in atTop, Ready s m (N s m) (hi p (m/step r p)) (lo p (m/step r p)) (capValue s) := by
  let w := step r p
  have hp := c.pos
  have hw : 0 < w := by unfold w step; positivity
  have hM : 0 ≤ capValue s := by unfold capValue; positivity
  have hμ : 0 < BoxPrime.mu s / 23040 := div_pos (BoxPrime.mu_pos hs) (by norm_num)
  obtain ⟨T₀,hT⟩ := BoxMass.mass_lower
  obtain ⟨U,hU⟩ := eventually_atTop.1 (MassCost.eventual (K s) w hM hμ)
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop 1,
    eventually_ge_atTop (17*w),eventually_ge_atTop (U*w)] with m hT' hm hu' hU'
  let u := m/w
  have hu : 17 ≤ u := (Nat.le_div_iff_mul_le hw).mpr hu'
  have hu₀ : U ≤ u := (Nat.le_div_iff_mul_le hw).mpr hU'
  have hh : w*u ≤ m := Nat.mul_div_le m w
  have he : m ≤ 2*w*u := by
    have hz : m < w*(u+1) := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self u)
    have hb : w ≤ w*u := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_add,mul_one] at hz
    rw [mul_assoc]
    omega
  have b : Facts s m u p r := MassData.bounds hs hp hu hh
  have hc : BoxPrime.mu s / 23040 ≤ center s m := by
    have ht : T₀ ≤ 2^left s m := (hT'.trans b.slots).trans (Nat.lt_two_pow_self.le)
    have hx : 8^m * 2^left s m ≤ 2^right s m := by
      rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) b.width
    exact div_le_div_of_nonneg_right (hT _ m (12*s-3) (2*s) ht hm (by omega) hx) (by norm_num)
  obtain ⟨ha,hb⟩ := hU u hu₀ he (n := N s m) b.equal.symm
  obtain ⟨hd,hq⟩ := MassCost.costs b.pos b.exp b.order b.size ha hb hc hM hμ
  exact ⟨b.equal,b.pos,b.tmin,b.order,b.zmax,hM,MassData.cap b hm,hq,
    MassGap.gap b.tmin (j := u) rfl b.zmin b.fits c.even c.small b.pos
      (MassFee.main c (by omega : 1 ≤ u) he rfl b.equal.symm) hd⟩

set_option maxHeartbeats 850000 in
def Signed (s r p m : ℕ) :=
  ∃ G : ℕ → ℝ, Smooth s m (N s m) (hi p (m/step r p)) (lo p (m/step r p)) G

set_option maxHeartbeats 850000 in
theorem reduction (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (h : ∃ᶠ m : ℕ in atTop, Signed s r p m) :
    ∃ᶠ m : ℕ in atTop, BoxPrime.Lower (1/368640) s m := by
  apply (h.and_eventually ((ready hs c).and (MassCriterion.eventual s))).mono
  rintro m ⟨⟨G,hG⟩,h1,h2⟩
  exact h2 (by omega) h1 hG

end BPSW.MassReady
end

/- Adapted from BPSW.MassRamp in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.MassData

namespace BPSW.MassRamp

set_option maxHeartbeats 850000 in
noncomputable def cut (p R : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 ((R*x - (↑(4*p+1:ℕ):ℝ))/2))

set_option maxHeartbeats 850000 in
noncomputable def ramp (p R i q : ℕ) := cut p R (Real.log q / Real.log i)

set_option maxHeartbeats 850000 in
theorem range (p R i q : ℕ) : 0 ≤ ramp p R i q ∧ ramp p R i q ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

variable {i q R p s m r u a b : ℕ}

set_option maxHeartbeats 850000 in
theorem zero (hi : 1 < i) (hq : 1 ≤ q) (hl : 2^a ≤ i) (hu : q ≤ 2^b)
    (h : R*b ≤ (4*p+1)*a) : ramp p R i q = 0 := by
  have hh : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi)
  have he := Real.log_le_log (by positivity : 0 < (↑(2^a:ℕ):ℝ)) (Nat.cast_le.mpr hl)
  have hf := Real.log_le_log (by exact_mod_cast (show 0 < q from hq) : 0 < (q:ℝ))
    (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he hf
  have hh' : R * (Real.log q / Real.log i) ≤ (↑(4*p+1:ℕ):ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hh]
    have h' : (R:ℝ)*b ≤ (↑(4*p+1:ℕ):ℝ)*a := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (4*p+1)),
      mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) R)]
  rw [ramp,cut,max_eq_left (by linarith only [hh']),min_eq_right zero_le_one]

set_option maxHeartbeats 850000 in
theorem one (hi : 1 < i) (hl : i ≤ 2^a) (hu : 2^b ≤ q)
    (h : (4*p+3)*a ≤ R*b) : ramp p R i q = 1 := by
  have hh : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi)
  have he := Real.log_le_log (by positivity : 0 < (↑(2^b:ℕ):ℝ)) (Nat.cast_le.mpr hu)
  have hf := Real.log_le_log (by exact_mod_cast (show 0 < i by omega) : 0 < (i:ℝ))
    (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he hf
  have hh' : (↑(4*p+3:ℕ):ℝ) ≤ R * (Real.log q / Real.log i) := by
    rw [← mul_div_assoc,le_div_iff₀ hh]
    have h' : (↑(4*p+3:ℕ):ℝ)*a ≤ (R:ℝ)*b := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (4*p+3))]
  rw [ramp,cut,min_eq_left]
  apply le_max_of_le_right
  push_cast at hh' ⊢
  linarith only [hh']

set_option maxHeartbeats 850000 in
def denom (s r p : ℕ) := 4*K s*step r p

set_option maxHeartbeats 850000 in
theorem both (hs : 100 ≤ s) (hp : 1 ≤ p) (hu : 4*p+3 ≤ u)
    (hu' : u = m/step r p) (hi : i ∈ Finset.Ioc (N s m) (2*N s m))
    (he : X s m = 2*N s m) :
    (∀ q : ℕ, 1 ≤ q → q ≤ lo p u → ramp p (denom s r p) i q = 0) ∧
    (∀ q : ℕ, MassData.hi p u ≤ q → ramp p (denom s r p) i q = 1) := by
  have hw : 0 < step r p := by unfold step; positivity
  have hK : 1 ≤ K s := by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hl : step r p*u ≤ m := by rw [hu']; exact Nat.mul_div_le _ _
  have hh : m < step r p*(u+1) := by
    rw [mul_comm]; apply (Nat.div_lt_iff_lt_mul hw).mp; omega
  obtain ⟨hl',hh'⟩ := MassGrid.ramp hK hw hu hl hh
  obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
  rw [← he] at h2
  have hi' : 1 < i := lt_of_le_of_lt (by unfold N; exact Nat.pow_pos (by decide)) h1
  refine ⟨fun q hq h => zero hi' hq h1.le h hl',fun q hq => ?_⟩
  rw [MassData.hi,lo,← pow_add] at hq
  exact one hi' h2 hq hh'

end BPSW.MassRamp
end

/- Adapted from BPSW.MassFilter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassRamp BPSW.MassRough

namespace BPSW.MassFilter

set_option maxHeartbeats 850000 in
def orders (i : ℕ) := i.primeFactorsList.permutations.toFinset

set_option maxHeartbeats 850000 in
noncomputable def piece (p R i : ℕ) (l : List ℕ) :=
  (l.map (ramp p R i)).prod / (l.length.factorial:ℝ)

set_option maxHeartbeats 850000 in
noncomputable def weight (p R i : ℕ) :=
  ∑ l ∈ orders i, piece p R i l

variable {p R i n t z : ℕ}

set_option maxHeartbeats 850000 in
private theorem perm {l : List ℕ} (h : l ∈ orders i) :
    l.Perm i.primeFactorsList := List.mem_permutations.mp (List.mem_toFinset.mp h)

set_option maxHeartbeats 850000 in
private theorem eq_piece {l : List ℕ} (h : l ∈ orders i) :
    piece p R i l = piece p R i i.primeFactorsList := by
  rw [piece,piece,(perm h).length_eq,((perm h).map _).prod_eq]

set_option maxHeartbeats 850000 in
theorem range (p R i : ℕ) : 0 ≤ weight p R i ∧ weight p R i ≤ 1 := by
  have hb (l : List ℕ) : 0 ≤ (l.map (ramp p R i)).prod ∧ (l.map (ramp p R i)).prod ≤ 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons]
      obtain ⟨hl,hu⟩ := MassRamp.range p R i a
      exact ⟨mul_nonneg hl ih.1,(mul_le_of_le_one_left ih.1 hu).trans ih.2⟩
  have hc : (orders i).card ≤ i.primeFactorsList.length.factorial :=
    (List.toFinset_card_le _).trans_eq (List.length_permutations _)
  have he : weight p R i = (orders i).card * piece p R i i.primeFactorsList := by
    rw [weight,Finset.sum_congr rfl (fun l h => eq_piece (p := p) (R := R) h),
      Finset.sum_const,nsmul_eq_mul]
  have hf : 0 < (i.primeFactorsList.length.factorial:ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [he,piece,← mul_div_assoc]
  exact ⟨div_nonneg (mul_nonneg (by positivity) (hb _).1) hf.le,
    (div_le_one hf).mpr ((mul_le_of_le_one_right (Nat.cast_nonneg _) (hb _).2).trans
      (Nat.cast_le.mpr hc))⟩

set_option maxHeartbeats 850000 in
theorem full (hi : i ∈ rough n z) (hs : Squarefree i)
    (hu : ∀ q : ℕ, z ≤ q → ramp p R i q = 1) : weight p R i = 1 := by
  have hh : (i.primeFactorsList.map (ramp p R i)).prod = 1 := by
    refine List.prod_eq_one fun v hv => ?_
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have hp := Nat.prime_of_mem_primeFactorsList hq
    apply hu
    by_contra! h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,h.le⟩,hp⟩)
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  have hc : (orders i).card = i.primeFactorsList.length.factorial := by
    rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _
      hs.nodup_primeFactorsList),List.length_permutations]
  rw [weight,Finset.sum_congr rfl (fun l h => eq_piece (p := p) (R := R) h),
    Finset.sum_const,nsmul_eq_mul,hc,piece,hh,mul_one_div,div_self]
  exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'

set_option maxHeartbeats 850000 in
theorem vanish (hi : i ∈ Finset.Ioc n (2*n)) (ht : i ∉ rough n t)
    (hl : ∀ q : ℕ, 1 ≤ q → q ≤ t → ramp p R i q = 0) : weight p R i = 0 := by
  have hd : ¬Disjoint (small t) i.primeFactors := fun h =>
    ht (Finset.mem_filter.mpr ⟨hi,h⟩)
  obtain ⟨q,hq,h⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨hl',hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hh : (i.primeFactorsList.map (ramp p R i)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨q,Nat.mem_primeFactors_iff_mem_primeFactorsList.mp h,
      hl q hl' hu⟩)
  exact Finset.sum_eq_zero fun l h => by rw [eq_piece h,piece,hh,zero_div]

end BPSW.MassFilter
end

/- Adapted from BPSW.MassTarget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassRamp BPSW.MassData

namespace BPSW.MassTarget

set_option maxHeartbeats 850000 in
def composites (n : ℕ) := Finset.Ioc n (2*n) \ primes n

set_option maxHeartbeats 850000 in
noncomputable def total (s r p m : ℕ) :=
  scale (N s m) * ∑ i ∈ composites (N s m),
    MassFilter.weight p (denom s r p) i * (F s m i - center s m)

set_option maxHeartbeats 850000 in
def Correlation (s r p m : ℕ) := total s r p m ≤ center s m / 16

variable {s r p m u : ℕ}

set_option maxHeartbeats 850000 in
theorem sufficient (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hu : 4*p+3 ≤ u) (hu' : u = m / step r p)
    (a : MassCriterion.Ready s m (N s m) (hi p u) (lo p u) (capValue s))
    (h : Correlation s r p m) : MassReady.Signed s r p m := by
  let G := MassFilter.weight p (denom s r p)
  unfold MassReady.Signed
  rw [← hu']
  refine ⟨G,fun i _ => MassFilter.range _ _ i,?_,?_⟩
  · intro i hi' hi
    have hh := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi').1).1
    exact MassFilter.full (Finset.mem_sdiff.mp hi').1 hi
      (MassRamp.both hs c.pos hu hu' hh a.dyad).2
  · refine le_trans (le_of_eq ?_) h
    unfold total
    congr 1
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi ht => ?_)
    · obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hl).1,hh⟩
    obtain ⟨hl,hh⟩ := Finset.mem_sdiff.mp hi
    have hv := MassFilter.vanish hl (fun he => ht (Finset.mem_sdiff.mpr ⟨he,hh⟩))
      (MassRamp.both hs c.pos hu hu' hl a.dyad).1
    unfold G
    rw [hv,zero_mul]

set_option maxHeartbeats 850000 in
theorem reduction (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (h : ∃ᶠ m : ℕ in atTop, Correlation s r p m) :
    ∃ᶠ m : ℕ in atTop, BoxPrime.Lower (1/368640) s m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  apply MassReady.reduction hs c
  apply (h.and_eventually ((MassReady.ready hs c).and
    (eventually_ge_atTop ((4*p+3)*step r p)))).mono
  rintro m ⟨hc,ha,hm⟩
  exact sufficient hs c ((Nat.le_div_iff_mul_le hw).mpr hm) rfl ha hc

end BPSW.MassTarget
end

