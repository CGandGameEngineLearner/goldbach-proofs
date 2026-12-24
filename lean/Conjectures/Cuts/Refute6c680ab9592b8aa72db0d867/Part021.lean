import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part020
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.Order.Group.MinMax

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

/- Adapted from BPSW.TwistBudget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.TwistBudget

set_option maxHeartbeats 850000 in
theorem eventual (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ b : ℕ in atTop,
      let δ := (D:ℝ)*Real.log b/b
      let a := 2000*δ
      let K := 4*Real.log b
      let R := 400*a*K
      2 ≤ Real.log b ∧ R^2*(b:ℝ) ≤ 1 := by
  let C := 3200000*D
  have hC : (1:ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by dsimp [C]; omega)
  filter_upwards [RareLimit.eventual C 4, eventually_ge_atTop ⌈Real.exp 2⌉₊]
    with b hbRare hbExp
  let l := Nat.log 2 b+1
  let δ := (D:ℝ)*Real.log b/b
  let a := 2000*δ
  let K := 4*Real.log b
  let R := 400*a*K
  change 2 ≤ Real.log b ∧ R^2*(b:ℝ) ≤ 1
  have hExp : Real.exp 2 ≤ (b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbExp)
  have hb₀ : (0:ℝ) < b := (Real.exp_pos _).trans_le hExp
  have hlog : 2 ≤ Real.log b := (Real.le_log_iff_exp_le hb₀).mpr hExp
  have hlog₀ : 0 ≤ Real.log b := (by norm_num : (0:ℝ) ≤ 2).trans hlog
  have hpow : b < (2:ℕ)^l := Nat.lt_pow_succ_log_self (by decide) b
  have hlog' : Real.log b ≤ (l:ℝ) := calc
    _ ≤ Real.log (↑((2:ℕ)^l):ℝ) := Real.log_le_log hb₀ (by exact_mod_cast hpow.le)
    _ = (l:ℝ)*Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2
  have hr : ((C:ℝ)*(l:ℝ))^4 ≤ (b:ℝ) := by exact_mod_cast hbRare
  have hpow' : ((C:ℝ)*Real.log b^2)^2 ≤ (b:ℝ) := calc
    _ = (C:ℝ)^2*Real.log b^4 := by ring
    _ ≤ (C:ℝ)^4*(l:ℝ)^4 := mul_le_mul (pow_le_pow_right₀ hC (by decide))
      (pow_le_pow_left₀ hlog₀ hlog' _) (by positivity) (by positivity)
    _ = ((C:ℝ)*(l:ℝ))^4 := (mul_pow _ _ _).symm
    _ ≤ _ := hr
  have hR : R = (C:ℝ)*Real.log b^2/(b:ℝ) := by
    dsimp [R, a, δ, K, C]
    push_cast
    ring
  refine ⟨hlog, ?_⟩
  calc
    R^2*(b:ℝ) = ((C:ℝ)*Real.log b^2)^2/(b:ℝ) := by
      rw [hR, div_pow, pow_two (b:ℝ), div_mul_eq_mul_div, mul_div_mul_right _ _ hb₀.ne']
    _ ≤ 1 := (div_le_one hb₀).mpr hpow'

end BPSW.TwistBudget
end

/- Adapted from BPSW.TwistInverse in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped  ArithmeticFunction.Moebius
open LSeries DirichletCharacter

namespace BPSW.TwistInverse

set_option maxHeartbeats 650000 in
theorem lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hz : 1 < z.re) : 1 ≤ ‖LFunction χ z‖ * ‖riemannZeta (z.re:ℂ)‖ := by
  have hh := LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz)
  have he := LSeries.mul_mu_eq_one χ hz
  rw [LFunction_eq_LSeries χ hz]
  calc
    (1:ℝ) = ‖LSeries (fun n : ℕ => (χ n : ℂ)) z‖ * ‖LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (μ n : ℂ))) z‖ := by rw [← norm_mul, he, norm_one]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hh.hasSum.norm_le_of_bounded (SieveInverse.absolute hz) ?_)
        (norm_nonneg _)
      intro n
      calc
        _ ≤ ‖term 1 z n‖ := by
          refine norm_term_le _ ?_
          rw [Pi.mul_apply, Pi.one_apply, norm_one, norm_mul]
          refine mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) ?_
          rw [Complex.norm_intCast]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
        _ = _ := by simp only [norm_term_eq, Complex.ofReal_re]

end BPSW.TwistInverse
end

/- Adapted from BPSW.TwistDisk in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Metric

namespace BPSW.TwistDisk

set_option maxHeartbeats 850000 in
noncomputable def shift (f : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ := f (z+(t:ℂ)*Complex.I)

set_option maxHeartbeats 850000 in
theorem score (f : ℂ → ℂ) (a t : ℝ)
    (hd : DifferentiableAt ℂ f (SieveZero.center a+(t:ℂ)*Complex.I)) :
    SieveZero.score (shift f t) a =
      a * (logDeriv f (SieveZero.center a+(t:ℂ)*Complex.I)).re := by
  have hh := HasDerivAt.comp_add_const (SieveZero.center a) ((t:ℂ)*Complex.I) hd.hasDerivAt
  unfold SieveZero.score
  rw [logDeriv_apply, logDeriv_apply]
  unfold shift
  rw [hh.deriv]

set_option maxHeartbeats 850000 in
private theorem dist_shift (z c w : ℂ) : dist (z+w) (c+w) = dist z c := by
  simp only [dist_eq_norm]
  congr 1
  ring

set_option maxHeartbeats 850000 in
theorem test {f : ℂ → ℂ} {a t R K : ℝ} (ha : 0 < a) (hR : 0 < R) (hK : 0 < K)
    (hgap : (101/100)*a < R) (hsize : a*(4*K/R) ≤ 1/100)
    (hd : DifferentiableOn ℂ f (ball (SieveZero.center a+(t:ℂ)*Complex.I) (4*R)))
    (hb : ∀ z ∈ closedBall (SieveZero.center a+(t:ℂ)*Complex.I) (3*R),
      ‖f z‖ ≤ Real.exp K * ‖f (SieveZero.center a+(t:ℂ)*Complex.I)‖)
    (hnz : ∀ z : ℂ, 1 < z.re → f z ≠ 0) : SieveZero.Test (shift f t) a := by
  let c := SieveZero.center a
  let w := (t:ℂ)*Complex.I
  let M := Real.exp K * ‖f (c+w)‖
  have hre (z : ℂ) : (z+w).re = z.re := by simp [w, Complex.add_re, Complex.mul_re]
  have hc : 1 < c.re := by
    simp only [c, SieveZero.center, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith only [ha]
  have hDisk : SieveDivide.Disk (shift f t) c R M := by
    refine ⟨hR, ?_, ?_, hnz (c+w) (by rwa [hre]), ?_⟩
    · intro z hz
      have hz' : z+w ∈ ball (c+w) (4*R) := by
        rw [mem_ball, dist_shift]
        exact mem_ball.mp hz
      have hfAt := (hd _ hz').differentiableAt (isOpen_ball.mem_nhds hz')
      exact (HasDerivAt.comp_add_const z w hfAt.hasDerivAt).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z+w ∈ closedBall (c+w) (3*R) := by
        rw [mem_closedBall, dist_shift]
        exact mem_closedBall.mp hz
      exact hb _ hz'
    · intro z _ hzero
      have hz : z.re ≤ 1 := le_of_not_gt fun h => hnz (z+w) (by rwa [hre]) hzero
      exact hz.trans hc.le
  exact SieveZero.test hDisk ha (by linarith only [hgap]) hK le_rfl hsize

end BPSW.TwistDisk
end

/- Adapted from BPSW.TwistRange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistRange

open DirichletCharacter BPSW.SieveZero BPSW.SievePage Metric

set_option maxHeartbeats 850000 in
def Growth (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R M T : ℝ) :=
  ∀ z : ℂ, |z.re-1| ≤ 4*R → |z.im| ≤ 2*T+3*R →
    (χ ≠ 1 ∨ R ≤ ‖z-1‖) → ‖LFunction χ z‖ ≤ M

set_option maxHeartbeats 850000 in
structure Params (a R K M : ℝ) : Prop where
  small : SievePage.Small a
  inner : SievePage.Small (a/2000)
  hr : 0 < R
  hk : 0 < K
  gap : (101/100)*a < R
  size : a*(4*K/R) ≤ 1/100
  fee : 2*M ≤ (a/2000)*Real.exp K

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T t : ℝ}

set_option maxHeartbeats 850000 in
theorem ratio (χ : DirichletCharacter ℂ q) (hs : SievePage.Small a) (h : 2*M ≤ a*Real.exp K)
    (t : ℝ) : M ≤ Real.exp K * ‖LFunction χ (center a+t*Complex.I)‖ := by
  let z := center a+t*Complex.I
  have he : z.re = 1+a := by simp [z,center]
  have hi := TwistInverse.lower χ (show 1 < z.re by rw [he]; linarith only [hs.pos])
  rw [he,Complex.ofReal_add,Complex.ofReal_one] at hi
  change 1 ≤ ‖LFunction χ z‖ * ‖riemannZeta (center a)‖ at hi
  have hl : a ≤ 2 * ‖LFunction χ z‖ := by
    linarith only [mul_le_mul_of_nonneg_left hi hs.pos.le,
      mul_le_mul_of_nonneg_left hs.zeta (norm_nonneg (LFunction χ z))]
  change M ≤ Real.exp K * ‖LFunction χ z‖
  linarith only [h,mul_le_mul_of_nonneg_left hl (Real.exp_pos K).le]

set_option maxHeartbeats 850000 in
theorem sides {z : ℂ} (ha : 0 < a) (ha' : a ≤ R)
    (ht : |t| ≤ 2*T) (hz : z ∈ closedBall (center a+t*Complex.I) (3*R)) :
    |z.re-1| ≤ 4*R ∧ |z.im| ≤ 2*T+3*R ∧ |t| ≤ ‖z-1‖ + 3*R := by
  have hu := mem_closedBall_iff_norm.mp hz
  have hs := abs_le.mp ((Complex.abs_re_le_norm _).trans hu)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hu)
  have hv := abs_le.mp (Complex.abs_im_le_norm (z-1))
  simp [center] at hs hi hv
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

set_option maxHeartbeats 850000 in
theorem test (p : Params a R K M) (g : Growth q χ R M T) (ht : |t| ≤ 2*T)
    (hc : χ ≠ 1 ∨ 4*R ≤ |t|) : Test (TwistDisk.shift (LFunction χ) t) a := by
  have ha := p.small.pos
  have ha' : a ≤ R := by linarith only [p.gap,ha]
  refine TwistDisk.test ha p.hr p.hk p.gap p.size ?_ ?_ ?_
  · intro z hz
    refine (differentiableAt_LFunction χ z ?_).differentiableWithinAt
    rcases hc with h | h
    · exact Or.inr h
    left
    intro he
    subst z
    have hu := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.mp hz)
    simp [center] at hu
    exact h.not_gt hu
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := sides ha ha' ht hz
    refine (g z h₁ h₂ (hc.imp_right (by intro h; linarith))).trans (ratio χ p.small ?_ t)
    linarith only [p.fee,mul_pos ha (Real.exp_pos K)]
  · intro z hz
    rw [LFunction_eq_LSeries χ hz]
    exact LSeries_ne_zero_of_one_lt_re χ hz

end BPSW.TwistRange
end

/- Adapted from BPSW.TwistPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistPrice

open BPSW.TwistRange
set_option maxHeartbeats 850000 in
noncomputable def width (D b : ℕ) := (D:ℝ) * Real.log b / b
set_option maxHeartbeats 850000 in
noncomputable def scale (D b : ℕ) := 2000*width D b
set_option maxHeartbeats 850000 in
noncomputable def fee (b : ℕ) := 4*Real.log b
set_option maxHeartbeats 850000 in
noncomputable def radius (D b : ℕ) := 400*scale D b*fee b

variable {D b : ℕ}

set_option maxHeartbeats 850000 in
theorem size (hd : 1 ≤ D) (hb : 2 ≤ b) (hl : 2 ≤ Real.log b) :
    0 < width D b ∧ 101*scale D b < radius D b ∧
    (radius D b)⁻¹ ≤ (b:ℝ) ∧ 8*fee b/(16*(scale D b/2000)) ≤ 2*b ∧
    2*(b:ℝ)^2 ≤ scale D b/2000*Real.exp (fee b) := by
  have hB : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hp : (0:ℝ) < b := by linarith
  have hu : Real.log b ≤ D * Real.log b :=
    le_mul_of_one_le_left (by linarith) hD
  have hw : 0 < width D b := div_pos (by linarith) hp
  have hw' : width D b * b = D * Real.log b := div_mul_cancel₀ _ hp.ne'
  have hk : 8 ≤ fee b := by unfold fee; linarith
  have ha : 0 < scale D b := by unfold scale; positivity
  have hr : 101*scale D b < radius D b := by
    unfold radius
    linarith only [mul_le_mul_of_nonneg_left hk ha.le,ha]
  refine ⟨hw,hr,?_,?_,?_⟩
  · rw [← one_div,div_le_iff₀ (by linarith : 0 < radius D b)]
    unfold scale at hr
    linarith only [mul_lt_mul_of_pos_left hr hp,hw',hu,hl]
  · rw [div_le_iff₀ (by positivity)]
    unfold scale fee
    linarith only [hw',hu]
  · have he : Real.exp (fee b) = (b:ℝ)^4 := by
      unfold fee
      rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
    rw [he]
    unfold scale
    have h3 : (b:ℝ)^2 ≤ (b:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith only [h3,mul_le_mul_of_nonneg_right
      (show 2 ≤ width D b * b by linarith only [hl,hu,hw']) (by positivity : 0 ≤ (b:ℝ)^3)]

set_option maxHeartbeats 850000 in
theorem disk (hd : 1 ≤ D) (hb : 2 ≤ b) (hl : 2 ≤ Real.log b)
    (ha : SievePage.Small (scale D b)) (hi : SievePage.Small (scale D b/2000)) :
    Params (scale D b) (radius D b) (fee b) ((b:ℝ)^2) := by
  obtain ⟨_,hr,_,_,he⟩ := size hd hb hl
  have hp := ha.pos
  have hR : 0 < radius D b := by linarith
  have hk : 0 < fee b := by unfold fee; linarith
  refine ⟨ha,hi,hR,hk,by linarith,?_,he⟩
  rw [← mul_div_assoc,div_le_iff₀ hR]
  unfold radius
  exact le_of_eq (by ring)

set_option maxHeartbeats 850000 in
theorem tiny {R A : ℝ} (ha : 0 < A) (hb : 25 < A^2*b) (hr : R^2*b ≤ 1) :
    5*R < A := by
  by_contra! h
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le h 2) (Nat.cast_nonneg (α := ℝ) b)
  linarith only [he,hb,hr]

end BPSW.TwistPrice
end

/- Adapted from BPSW.WideLate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.WideLate

set_option maxHeartbeats 850000 in
def C (D : ℕ) := 3200000*D

set_option maxHeartbeats 850000 in
def K (D : ℕ) := 2^17*C D

set_option maxHeartbeats 850000 in
def ell (b : ℕ) := 1+Nat.log 2 b

set_option maxHeartbeats 850000 in
def start (D b : ℕ) := b/(1024*C D*ell b)

set_option maxHeartbeats 850000 in
def u (D b : ℕ) := 128*C D*(ell b)^2

set_option maxHeartbeats 850000 in
theorem eventual {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ b : ℕ in atTop, 64 ≤ b ∧ 2 ≤ Real.log b ∧ Real.log b ≤ (ell b : ℝ) ∧
      start D b ≤ 5*b ∧ 2^12*b^2560 ≤ 2^(start D b) ∧ 6^200 ≤ 2^(start D b) ∧
      2^17*(K D)^7*(ell b)^7 ≤ start D b ∧ 18*b ≤ start D b*K D*ell b ∧
      4*TwistPrice.radius D b ≤ 1/4 := by
  let F := 1024*C D
  let G := 2^17*(K D)^7+2600
  let A := F*G
  have hF : 0 < F := by unfold F C; omega
  have hG : 2600 ≤ G := by unfold G; omega
  have hA : 1 ≤ A := Nat.mul_pos hF (by omega : 0 < G)
  filter_upwards [RareLimit.eventual A 8, TwistBudget.eventual D hD,
    eventually_ge_atTop (256 : ℕ)] with b hRare hBudget hb
  have hRare' : (A*ell b)^8 ≤ b := by simpa only [ell, Nat.add_comm 1] using hRare
  change 2 ≤ Real.log b ∧ (TwistPrice.radius D b)^2*(b : ℝ) ≤ 1 at hBudget
  obtain ⟨hlogB, hRadius⟩ := hBudget
  let l := ell b
  let J := F*l
  let m := start D b
  have hl : 1 ≤ l := by unfold l ell; omega
  have hJ : 0 < J := Nat.mul_pos hF hl
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h2l : b < (2 : ℕ)^l := by
    simpa only [l, ell, Nat.add_comm 1] using Nat.lt_pow_succ_log_self
      (by decide : 1 < (2 : ℕ)) b
  have hlogL : Real.log b ≤ (l : ℝ) := calc
    _ ≤ Real.log (↑(2^l : ℕ) : ℝ) := Real.log_le_log hb₀ (by exact_mod_cast h2l.le)
    _ = (l : ℝ)*Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2
  have hAl : A*l^8 ≤ b := calc
    _ ≤ A^8*l^8 := Nat.mul_le_mul_right _ (by
      simpa only [pow_one] using Nat.pow_le_pow_right hA (by decide : 1 ≤ 8))
    _ = (A*l)^8 := (mul_pow _ _ _).symm
    _ ≤ _ := hRare'
  have hstart : G*l^7 ≤ m := (Nat.le_div_iff_mul_le hJ).2 (calc
    _ = A*l^8 := by dsimp only [J, A]; ring
    _ ≤ _ := hAl)
  have hstart₇ : 2^17*(K D)^7*l^7 ≤ m :=
    (Nat.mul_le_mul_right _ (show 2^17*(K D)^7 ≤ G by unfold G; omega)).trans hstart
  have hconst : 2600*l^7 ≤ m := (Nat.mul_le_mul_right _ hG).trans hstart
  have hl₇ : l ≤ l^7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hl (by decide : 1 ≤ 7)
  have hExp : 12+2560*l ≤ m := calc
    _ ≤ 2600*l := by omega
    _ ≤ 2600*l^7 := Nat.mul_le_mul_left _ hl₇
    _ ≤ _ := hconst
  have h600 : 600 ≤ m := by omega
  have htop : m ≤ 5*b := (Nat.div_le_self b J).trans (by omega)
  have hpow : 2^12*b^2560 ≤ 2^m := calc
    _ ≤ 2^12*(2^l)^2560 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2l.le _)
    _ = 2^(12+2560*l) := by rw [← pow_mul, ← pow_add, mul_comm l 2560]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp
  have hpow6 : 6^200 ≤ 2^m := calc
    _ ≤ ((2 : ℕ)^3)^200 := Nat.pow_le_pow_left (by decide) _
    _ = 2^600 := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h600
  have htimes : 18*b ≤ m*K D*l := by
    have hu : b < (m+1)*J := (Nat.div_lt_iff_lt_mul hJ).mp
      (show b/J < m+1 from Nat.lt_succ_self m)
    have hJ' : 36*J ≤ K D*l := calc
      _ = (36*1024)*C D*l := by dsimp only [J,F]; ring
      _ ≤ 2^17*C D*l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := rfl
    calc
      _ ≤ 18*((m+1)*J) := Nat.mul_le_mul_left _ hu.le
      _ ≤ 18*((2*m)*J) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = m*(36*J) := by ring
      _ ≤ m*(K D*l) := Nat.mul_le_mul_left _ hJ'
      _ = _ := by ring
  have hR₂ : (TwistPrice.radius D b)^2 * 256 ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (sq_nonneg _)).trans hRadius
  have hRest : 4*TwistPrice.radius D b ≤ 1/4 := by
    nlinarith only [hR₂, sq_nonneg (TwistPrice.radius D b-1/16)]
  exact ⟨by omega, hlogB, hlogL, htop, hpow, hpow6, hstart₇, htimes, hRest⟩

end BPSW.WideLate
end

/- Adapted from BPSW.WideFee in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.WideLate BPSW.TwistPrice

namespace BPSW.WideFee

set_option maxHeartbeats 850000 in
theorem radius_eq (D b : ℕ) : radius D b = (C D : ℝ)*(Real.log b)^2/b := by
  unfold radius scale width fee C
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem price {b D : ℕ} (hD : 1 ≤ D) (hb : 64 ≤ b) (hl : 2 ≤ Real.log b)
    (he : Real.log b ≤ (ell b : ℝ)) :
    start D b ≤ b ∧
    Real.exp (4*radius D b*((start D b : ℝ)*Real.log 2)) ≤ Real.sqrt b ∧
    ∀ m : ℕ, m ≤ 5*b →
      Real.exp (4*radius D b*((m : ℝ)*Real.log 2)) / (2 : ℝ)^(u D b) ≤ 1/(b : ℝ)^2 := by
  let c : ℝ := C D
  let L : ℝ := Real.log b
  let E : ℝ := ell b
  let a : ℝ := start D b
  let R : ℝ := radius D b
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc : (1 : ℝ) ≤ c := by unfold c; exact_mod_cast (show 1 ≤ C D by unfold C; omega)
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hL : 0 ≤ L := by linarith only [show 2 ≤ L from hl]
  have hLE : L ≤ E := he
  have hE : 1 ≤ E := by linarith only [show 2 ≤ L from hl, hLE]
  have hE₀ : 0 < E := zero_lt_one.trans_le hE
  have hR : R = c*L^2/(b : ℝ) := radius_eq D b
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hlog₂ := SieveDyadic.log_bounds
  have hstart : a*(1024*c*E) ≤ (b : ℝ) := by
    unfold a c E
    exact_mod_cast (show start D b*(1024*C D*ell b) ≤ b from Nat.div_mul_le_self _ _)
  have hstart' : a ≤ (b : ℝ)/(1024*c*E) := (le_div_iff₀ (by positivity)).2 hstart
  have hearly : 4*R*(a*Real.log 2) ≤ L/2 := calc
    _ = (4*c*L^2/(b : ℝ))*a*Real.log 2 := by rw [hR]; ring
    _ ≤ (4*c*L^2/(b : ℝ))*a := mul_le_of_le_one_right (by positivity) hlog₂.2
    _ ≤ (4*c*L^2/(b : ℝ))*((b : ℝ)/(1024*c*E)) :=
      mul_le_mul_of_nonneg_left hstart' (by positivity)
    _ = L^2/(256*E) := by
      field_simp [hb₀.ne', hc₀.ne', hE₀.ne']
      ring
    _ ≤ L/256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [mul_le_mul_of_nonneg_left hLE hL]
    _ ≤ _ := by linarith only [hL]
  have hsqrt : Real.exp (L/2) = Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb₀]
    congr 1
    unfold L
    ring
  refine ⟨Nat.div_le_self _ _, (Real.exp_le_exp.mpr hearly).trans_eq hsqrt, ?_⟩
  intro m hm
  have hm' : (m : ℝ) ≤ 5*(b : ℝ) := by exact_mod_cast hm
  have hdyad : 4*R*((m : ℝ)*Real.log 2) ≤ 20*c*E^2 := calc
    _ ≤ 4*R*((m : ℝ)*1) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog₂.2 (Nat.cast_nonneg m)) (by positivity)
    _ ≤ 4*R*(5*(b : ℝ)) := mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hm') (by positivity)
    _ = 20*c*L^2 := by
      rw [hR]
      field_simp [hb₀.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLE 2) (by positivity)
  have hu : (u D b : ℝ) = 128*c*E^2 := by
    unfold u
    push_cast
    rfl
  have hU : 64*c*E^2 ≤ (u D b : ℝ)*Real.log 2 := by
    rw [hu]
    rw [show 64*c*E^2 = (128*c*E^2)*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left hlog₂.1 (by positivity)
  have hsmall : L ≤ c*E^2 := calc
    _ ≤ E := hLE
    _ ≤ E^2 := by rw [pow_two]; exact le_mul_of_one_le_right hE₀.le hE
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hc
  have hgap : 4*R*((m : ℝ)*Real.log 2)-(u D b : ℝ)*Real.log 2 ≤ -2*L := calc
    _ ≤ 20*c*E^2 - 64*c*E^2 := sub_le_sub hdyad hU
    _ ≤ _ := by linarith only [hsmall, mul_nonneg hc₀.le (sq_nonneg E)]
  have hexp : (2 : ℝ)^(u D b) = Real.exp ((u D b : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hexp, ← Real.exp_sub]
  refine (Real.exp_le_exp.mpr hgap).trans_eq ?_
  rw [show -2*L = -(↑(2 : ℕ) * Real.log (b : ℝ)) by unfold L; push_cast; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hb₀, one_div]

end BPSW.WideFee
end

/- Adapted from BPSW.WideCutoff in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.WideCutoff

set_option maxHeartbeats 850000 in
private theorem square_conductor {m₀ b q : ℕ} (hm : m₀ ≤ 5*b) (hq : q ≤ b^64)
    (hN : 2^12*b^2560 ≤ 2^m₀) : q^2 ≤ 2^(b/4+1) := by
  have hb : b^128 ≤ 2^(b/4+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (20 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul]
    calc
      _ = b^2560 := rfl
      _ ≤ 2^12*b^2560 := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 2^m₀ := hN
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (b^64)^2 := Nat.pow_le_pow_left hq _
    _ = b^128 := by rw [← pow_mul]
    _ ≤ _ := hb

set_option maxHeartbeats 850000 in
theorem exists_index {m₀ b q : ℕ} {T : ℝ} (hb : 64 ≤ b) (hm : m₀ ≤ 5*b)
    (hq : 1 ≤ q) (hq' : q ≤ b^64) (hN : 2^12*b^2560 ≤ 2^m₀)
    (hT : 0 ≤ T) (ht : T+3 ≤ (2 : ℝ)^(2*b+3)) :
    ∃ m : ℕ, m₀ ≤ m ∧ m ≤ 5*b ∧ ((q : ℝ)*(T+3))^2 ≤ (2 : ℝ)^m ∧
      (m₀ < m → (2 : ℝ)^m ≤ T^3) := by
  classical
  let Y : ℝ := (q : ℝ)*(T+3)
  let P (m : ℕ) := m₀ ≤ m ∧ Y^2 ≤ (2 : ℝ)^m
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqPow : (q : ℝ)^2 ≤ (2 : ℝ)^(b/4+1) := by exact_mod_cast square_conductor hm hq' hN
  have hT₃ : 0 ≤ T+3 := by linarith only [hT]
  have hcap : Y^2 ≤ (2 : ℝ)^(5*b) := calc
    _ = (q : ℝ)^2*(T+3)^2 := by dsimp only [Y]; rw [mul_pow]
    _ ≤ (2 : ℝ)^(b/4+1)*((2 : ℝ)^(2*b+3))^2 :=
      mul_le_mul hqPow (pow_le_pow_left₀ hT₃ ht _) (sq_nonneg _) (by positivity)
    _ = (2 : ℝ)^((b/4+1)+(2*b+3)*2) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : ∃ m, P m := ⟨5*b, hm, hcap⟩
  let m := Nat.find he
  obtain ⟨hm₀, hY⟩ : P m := Nat.find_spec he
  refine ⟨m, hm₀, Nat.find_min' he (show P (5*b) from ⟨hm, hcap⟩), hY, ?_⟩
  intro hgt
  have hprev : (2 : ℝ)^(m-1) < Y^2 := by
    apply lt_of_not_ge
    intro h
    exact (Nat.find_min he (show m-1 < m by omega)) ⟨by omega, h⟩
  have hpow : (2 : ℝ)^m ≤ 2*Y^2 := calc
    _ = 2*(2 : ℝ)^(m-1) := by
      have h := pow_succ' (2 : ℝ) (m-1)
      rwa [show m-1+1 = m by omega] at h
    _ ≤ _ := mul_le_mul_of_nonneg_left hprev.le (by norm_num)
  have hbig : 16*(q : ℝ)^2 < T := by
    apply lt_of_not_ge
    intro hsmall
    have hq₂ : (1 : ℝ) ≤ (q : ℝ)^2 := one_le_pow₀ hqR
    have hTsmall : T+3 ≤ 19*(q : ℝ)^2 := by linarith only [hsmall, hq₂]
    have hSix : (q : ℝ)^6 ≤ (b : ℝ)^2560 := by
      exact_mod_cast (calc
        q^6 ≤ (b^64)^6 := Nat.pow_le_pow_left hq' _
        _ = b^(64*6) := by rw [pow_mul]
        _ ≤ b^2560 := Nat.pow_le_pow_right (by omega) (by decide : 64*6 ≤ 2560))
    have hY₀ : Y^2 ≤ (2 : ℝ)^m₀ := calc
      _ ≤ ((q : ℝ)*(19*(q : ℝ)^2))^2 :=
        pow_le_pow_left₀ (mul_nonneg hq₀ hT₃) (mul_le_mul_of_nonneg_left hTsmall hq₀) 2
      _ = 361*(q : ℝ)^6 := by ring
      _ ≤ (2 : ℝ)^12*(b : ℝ)^2560 := mul_le_mul (by norm_num) hSix (by positivity) (by positivity)
      _ ≤ _ := by exact_mod_cast hN
    exact (Nat.find_min he hgt) ⟨le_rfl, hY₀⟩
  have hT₂ : T+3 ≤ 2*T := by
    have hq₂ : (1 : ℝ) ≤ (q : ℝ)^2 := one_le_pow₀ hqR
    linarith only [hbig, hq₂]
  calc
    _ ≤ 2*Y^2 := hpow
    _ ≤ 2*((q : ℝ)*(2*T))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hq₀ hT₃) (mul_le_mul_of_nonneg_left hT₂ hq₀) 2) (by norm_num)
    _ = (8*(q : ℝ)^2)*T^2 := by ring
    _ ≤ T^3 := by
      rw [show T^3 = T*T^2 by ring]
      have h₈ : 8*(q : ℝ)^2 ≤ T := by linarith only [hbig, sq_nonneg (q : ℝ)]
      exact mul_le_mul_of_nonneg_right h₈ (sq_nonneg T)

end BPSW.WideCutoff
end

/- Adapted from BPSW.WideShort in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.WideShort

open BPSW.WideDiff BPSW.BalanceWave
variable {b m a : ℕ} {R : ℝ} {z : ℂ}

set_option maxHeartbeats 850000 in
private theorem piece {q n : ℕ} (χ : DirichletCharacter ℂ q) (hz : |z.re-1| ≤ 4*R)
    (hn : 0 < n) (hu : n ≤ 2^a)
    (hl : Real.exp (4*R*((a:ℝ)*Real.log 2)) ≤ Real.sqrt b) :
    ‖wave χ z n‖ ≤ Real.sqrt b * (n:ℝ)⁻¹ := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he : Real.log n ≤ (a:ℝ)*Real.log 2 := by
    have h := Real.log_le_log hn' (Nat.cast_le.mpr hu)
    rwa [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  have ht := mul_le_mul (show 1-z.re ≤ 4*R by linarith [(abs_le.mp hz).1]) he
    (Real.log_nonneg (by exact_mod_cast hn)) ((abs_nonneg _).trans hz)
  rw [wave,if_neg hn.ne',norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.neg_re,← div_eq_mul_inv,le_div_iff₀ hn']
  calc
    _ = Real.exp ((1-z.re)*Real.log n) := by
      rw [show (1-z.re)*Real.log n = -z.re*Real.log n + Real.log n by ring,
        Real.exp_add,Real.exp_log hn']
    _ ≤ _ := (Real.exp_le_exp.mpr ht).trans hl

set_option maxHeartbeats 850000 in
theorem initial {q : ℕ} (χ : DirichletCharacter ℂ q) (hb : 64 ≤ b) (ha : a ≤ b)
    (hz : |z.re-1| ≤ 4*R) (hl : Real.exp (4*R*((a:ℝ)*Real.log 2)) ≤ Real.sqrt b) :
    ‖S χ (2^a) z‖ ≤ 2*(b:ℝ)*Real.sqrt b := by
  have hh := harmonic_le_one_add_log (2^a)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow] at hh
  have he : Finset.Ioc 0 (2^a:ℕ) = Finset.Icc 1 (2^a) := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hc : (a:ℝ)*Real.log 2 ≤ b :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) SieveDyadic.log_bounds.2).trans (Nat.cast_le.mpr ha)
  rw [S,he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn =>
    piece χ hz (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 hl).trans ?_)
  rw [← Finset.mul_sum,mul_comm (2*(b:ℝ))]
  exact mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 850000 in
theorem pole (hb : 64 ≤ b) (ha : a ≤ m) (hz : |z.re-1| ≤ 4*R)
    (hr : 0 < R) (hr' : 4*R ≤ 1/4) (hi : R⁻¹ ≤ (b:ℝ)) (hn : R ≤ ‖z-1‖)
    (hl : Real.exp (4*R*((a:ℝ)*Real.log 2)) ≤ Real.sqrt b)
    (ht : a < m → (2:ℝ)^m ≤ |z.im|^3) :
    Real.exp ((1-z.re)*Real.log 2)^m ≤ ‖z-1‖*((b:ℝ)*Real.sqrt b) := by
  have hh : 1-z.re ≤ 4*R := by linarith [(abs_le.mp hz).1]
  rw [← Real.exp_nat_mul,mul_left_comm]
  rcases ha.eq_or_lt with he|he
  · subst m
    refine ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ (a:ℝ)*Real.log 2))).trans hl).trans ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) ((inv_le_iff_one_le_mul₀ hr).mp hi |>.trans
      ((mul_comm (b:ℝ) R).le.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))))
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have he' : Real.exp ((1-z.re)*((m:ℝ)*Real.log 2)) ≤ |z.im| := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (abs_nonneg _)
    refine le_trans ?_ (ht he)
    rw [← Real.exp_nat_mul,← Real.exp_log (by positivity : 0 < (2:ℝ)^m),Real.log_pow,
      Real.exp_le_exp,← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    norm_num
    linarith
  have hi' := Complex.abs_im_le_norm (z-1)
  rw [Complex.sub_im,Complex.one_im,sub_zero] at hi'
  exact (he'.trans hi').trans (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le hb' (Real.one_le_sqrt.mpr hb')))

end BPSW.WideShort
end

/- Adapted from BPSW.WideDyad in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.WideDyad

open BPSW.WideDiff BPSW.WideStep
variable {q M n : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

set_option maxHeartbeats 850000 in
private theorem edge (hz : 1/2 < z.re) (hM : 1 ≤ M) (hn : M ≤ n) :
    ‖g χ z * B χ n * f z n‖ ≤ 2*(q:ℝ) * ‖g χ z‖ * scale M := by
  rw [norm_mul,norm_mul,mul_comm ‖g χ z‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (partial_bound χ n) (norm_nonneg _))
    (WideStep.norm hz (Nat.one_le_cast.mpr hM) (Nat.cast_le.mpr hn))
    (norm_nonneg _) (by positivity)

set_option maxHeartbeats 850000 in
theorem bound (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (hM : 1 ≤ M) :
    ‖Q χ (2*M) z - Q χ M z‖ ≤ 2*(q:ℝ)*‖g χ z‖*(2+‖z‖)*scale M := by
  let W := 2*(q:ℝ)*‖g χ z‖
  have hm : M ≤ 2*M := by omega
  have h : ‖R χ (2*M) z - R χ M z‖ ≤ W*(‖z‖*scale M) := by
    rw [← Finset.sum_Ico_sub (fun n => R χ n z) hm]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n hn =>
      step hχ hz hM (Finset.mem_Ico.mp hn).1)).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*M-M=M by omega]
    unfold W
    field_simp
  have hsub : Q χ (2*M) z - Q χ M z = (R χ (2*M) z - R χ M z) +
      (g χ z*B χ (2*M)*f z (2*M:ℕ) - g χ z*B χ M*f z M) := by unfold R; ring
  rw [hsub]
  refine (norm_add_le _ _).trans ((add_le_add h ((norm_sub_le _ _).trans
    (add_le_add (edge hz hM hm) (edge hz hM le_rfl)))).trans_eq ?_)
  unfold W
  ring

set_option maxHeartbeats 850000 in
noncomputable def ratio : ℝ := Real.exp (-(1/2)*Real.log 2)

set_option maxHeartbeats 850000 in
theorem decay : 0 < ratio ∧ ratio ≤ 3/4 := by
  have he : ratio^2 = (1:ℝ)/2 := by
    rw [ratio,sq,← Real.exp_add,show -(1/2)*Real.log 2 + -(1/2)*Real.log 2 = -Real.log 2 by ring,
      Real.exp_neg,Real.exp_log (by norm_num),one_div]
  exact ⟨Real.exp_pos _,by nlinarith⟩

set_option maxHeartbeats 850000 in
noncomputable def jump (χ : DirichletCharacter ℂ q) (j : ℕ) (z : ℂ) : ℂ :=
  Q χ (2^(j+1)) z - Q χ (2^j) z

set_option maxHeartbeats 850000 in
theorem dyad (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (j : ℕ) :
    ‖jump χ j z‖ ≤ 2*(q:ℝ)*‖g χ z‖*(2+‖z‖)*ratio^j := by
  have he : scale (↑((2:ℕ)^j):ℝ) = ratio^j := by
    rw [scale,ratio,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,← Real.exp_nat_mul]
    congr 1
    ring
  rw [jump,pow_succ',← he]
  exact bound hχ hz (one_le_pow₀ (by decide))

end BPSW.WideDyad
end

/- Adapted from BPSW.WideLimit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.WideLimit

open BPSW.WideDyad BPSW.WideDiff Filter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

set_option maxHeartbeats 850000 in
def half := {z : ℂ | 1/2 < z.re}

set_option maxHeartbeats 850000 in
theorem op : IsOpen half := isOpen_lt continuous_const Complex.continuous_re

set_option maxHeartbeats 850000 in
noncomputable def F (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  Q χ 1 z + ∑' j, jump χ j z

set_option maxHeartbeats 850000 in
theorem analytic (hχ : χ.IsPrimitive) : AnalyticOnNhd ℂ (F χ) half := by
  have hd : DifferentiableOn ℂ (F χ) half := by
    intro z hz
    let V := half ∩ {w : ℂ | ‖w‖ < ‖z‖+1}
    have hv : IsOpen V := op.inter (isOpen_lt continuous_norm continuous_const)
    have hw : z ∈ V := ⟨hz,by simp⟩
    let c := 2*(q:ℝ)*(‖z‖+2)*(2+(‖z‖+1))
    have hr := summable_geometric_of_lt_one decay.1.le (by linarith [decay.2] : ratio < 1)
    have ht : DifferentiableOn ℂ (fun w => ∑' j, jump χ j w) V := by
      refine Complex.differentiableOn_tsum_of_summable_norm (F:=jump χ) (hr.mul_left c)
        (fun j => ((WideDiff.diff χ _).sub (WideDiff.diff χ _)).differentiableOn) hv ?_
      intro j w hw'
      have hn : ‖w‖ ≤ ‖z‖+1 := le_of_lt hw'.2
      have hg : ‖g χ w‖ ≤ ‖z‖+2 := by
        unfold g
        split
        · have hs := norm_sub_le w 1
          rw [norm_one] at hs
          linarith
        rw [norm_one]
        linarith [norm_nonneg z]
      refine (dyad hχ hw'.1 j).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg decay.1.le _))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) (add_le_add le_rfl hn)
        (by positivity) (by positivity)
    exact ((WideDiff.diff χ 1 z).add (ht.differentiableAt (hv.mem_nhds hw))).differentiableWithinAt
  exact hd.analyticOnNhd op

set_option maxHeartbeats 850000 in
private theorem sum (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) :
    Summable (fun j => jump χ j z) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one decay.1.le
    (by linarith [decay.2] : ratio < 1)).mul_left _) (dyad hχ hz)

omit [NeZero q] in
set_option maxHeartbeats 850000 in
private theorem partial_sum (χ : DirichletCharacter ℂ q) (z : ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range m, jump χ j z = Q χ (2^m) z - Q χ 1 z := by
  simpa only [jump,pow_zero] using Finset.sum_range_sub (fun j => Q χ (2^j) z) m

set_option maxHeartbeats 850000 in
theorem tends (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) :
    Tendsto (fun j : ℕ => Q χ (2^j) z) atTop (nhds (F χ z)) := by
  have h := (sum hχ hz).hasSum.tendsto_sum_nat
  have ht := h.const_add (Q χ 1 z)
  simpa only [partial_sum,add_sub_cancel,F] using ht

set_option maxHeartbeats 850000 in
theorem error (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (m : ℕ) :
    ‖F χ z - Q χ (2^m) z‖ ≤ 8*(q:ℝ)*‖g χ z‖*(2+‖z‖)*ratio^m := by
  let c := 2*(q:ℝ)*‖g χ z‖*(2+‖z‖)*ratio^m
  have hp := decay.1
  have hc : 0 ≤ c := by unfold c; positivity
  have hm := (sum hχ hz).sum_add_tsum_nat_add m
  rw [partial_sum] at hm
  have he : F χ z - Q χ (2^m) z = ∑' j, jump χ (j+m) z := by
    unfold F
    rw [← hm]
    abel
  have hr := hasSum_geometric_of_lt_one decay.1.le (by linarith [decay.2] : ratio < 1)
  have he' : (1-ratio)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith [decay.2] : 0 < 1-ratio)]
    linarith [decay.2]
  rw [he]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he' hc).trans_eq (by unfold c; ring))
  exact ((summable_nat_add_iff m).mpr (sum hχ hz)).hasSum.norm_le_of_bounded
    (hr.mul_left c) (fun j => (dyad hχ hz _).trans_eq (by rw [pow_add]; unfold c; ring))

end BPSW.WideLimit
end

/- Adapted from BPSW.TwistThree in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistThree

open DirichletCharacter BPSW.SieveZero BPSW.TwistSeries BPSW.TwistDisk
variable {q : ℕ} [NeZero q] {a : ℝ}

set_option maxHeartbeats 850000 in
theorem bridge (χ : DirichletCharacter ℂ q) (ha : 0 < a) (t : ℝ) :
    SieveZero.score (shift (LFunction χ) t) a = value (LFunction χ) a t := by
  apply TwistDisk.score
  refine differentiableAt_LFunction χ _ (.inl ?_)
  intro he
  have hz := congrArg Complex.re he
  simp [center,ha.ne'] at hz

set_option maxHeartbeats 850000 in
private theorem trig (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4*z.re + (z^2).re := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply] at ht
  rw [pow_two,Complex.mul_re]
  nlinarith only [ht,sq_nonneg (1+z.re)]

set_option maxHeartbeats 850000 in
theorem three (χ : DirichletCharacter ℂ q) (ha : 0 < a) (t : ℝ) :
    ∃ d : ℕ, ∃ _ : NeZero d, d ∣ q ∧ ∃ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive ∧
      3*SieveZero.score riemannZeta a +
      4*SieveZero.score (shift (LFunction χ) t) a +
      SieveZero.score (shift (LFunction ψ) (2*t)) a ≤ 0 := by
  let ψ := (χ^2).primitiveCharacter
  haveI : NeZero (χ^2).conductor := ⟨(χ^2).conductor_ne_zero⟩
  refine ⟨_,inferInstance,(χ^2).conductor_dvd_level,ψ,(χ^2).primitiveCharacter_isPrimitive,?_⟩
  rw [bridge χ ha,bridge ψ ha]
  have hh := (((SieveTwist.principal ha).mul_left (3:ℝ)).add
    ((series χ ha t).mul_left (4:ℝ))).add (series ψ ha (2*t))
  have ht (n : ℕ) :
      0 ≤ 3 + 4*(χ n * spin t n).re + (ψ n * spin (2*t) n).re := by
    by_cases hn : n.Coprime q
    · have he := (χ^2).primitiveCharacter_apply_of_isCoprime
        (Nat.isCoprime_iff_coprime.mpr hn)
      simp only [Int.cast_natCast,MulChar.pow_apply' _ two_ne_zero] at he
      unfold ψ
      rw [he,twice,← mul_pow]
      apply trig
      rw [norm_mul,norm_spin,mul_one]
      exact χ.norm_le_one _
    rw [χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime _ _).mp h)),zero_mul,Complex.zero_re]
    have hs : ‖ψ n * spin (2*t) n‖ ≤ 1 := by
      rw [norm_mul,norm_spin,mul_one]
      exact ψ.norm_le_one _
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans hs)).1]
  have he (n : ℕ) : 0 ≤ 3*SieveTwist.mass a n +
      4*(SieveTwist.mass a n * (χ n * spin t n).re) +
      SieveTwist.mass a n * (ψ n * spin (2*t) n).re := by
    linarith only [mul_nonneg (SieveTwist.nonneg ha n) (ht n)]
  linarith only [hh.nonneg he]

set_option maxHeartbeats 850000 in
theorem exclude (χ : DirichletCharacter ℂ q) (ha : 0 < a) (t : ℝ)
    (hz : -(11/10) ≤ SieveZero.score riemannZeta a)
    (ht : Test (shift (LFunction χ) t) a)
    (hl : ∀ d : ℕ, ∀ [NeZero d], d ∣ q → ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
      -(21/100) ≤ SieveZero.score (shift (LFunction ψ) (2*t)) a) :
    ¬ Near (shift (LFunction χ) t) a := by
  obtain ⟨d,hd,hq,ψ,hψ,he⟩ := three χ ha t
  intro hn
  linarith only [he,hz,ht.zero hn,hl d hq ψ hψ]

end BPSW.TwistThree
end

/- Adapted from BPSW.TwistNear in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.TwistNear

set_option maxHeartbeats 850000 in
theorem lower {a t ε : ℝ} (ha : 0 < a) (ht : 2*a ≤ |t|) (hε : a+|t| < ε)
    (hr : ∀ z : ℂ, 0 < ‖z-1‖ → ‖z-1‖ < ε →
      riemannZeta z ≠ 0 ∧ ‖(z-1)*logDeriv riemannZeta z + 1‖ ≤ 1/100) :
    -(21/100) ≤ SieveZero.score (TwistDisk.shift riemannZeta t) a := by
  let z := SieveZero.center a+(t:ℂ)*Complex.I
  let w := z-1
  let g := logDeriv riemannZeta z
  have hw : w = (a:ℂ)+(t:ℂ)*Complex.I := by unfold w z SieveZero.center; ring
  have hre : w.re = a := by simp [hw, Complex.add_re, Complex.mul_re]
  have him : w.im = t := by simp [hw, Complex.add_im, Complex.mul_im]
  have hnlo : a ≤ ‖w‖ := by simpa only [hre] using Complex.re_le_norm w
  have hnhi : ‖w‖ ≤ a+|t| := calc
    _ ≤ ‖(a:ℂ)‖ + ‖(t:ℂ)*Complex.I‖ := by rw [hw]; exact norm_add_le _ _
    _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hpos := ha.trans_le hnlo
  have hne : w ≠ 0 := norm_pos_iff.mp hpos
  have hd : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta (sub_ne_zero.mp hne)
  have he : ‖w*g+1‖ ≤ 1/100 := (hr z hpos (hnhi.trans_lt hε)).2
  have hprod : ‖g+w⁻¹‖ * ‖w‖ ≤ 1/100 := by
    rw [← norm_mul, add_mul, inv_mul_cancel₀ hne, mul_comm g w]
    exact he
  have hErrNorm : a * ‖g+w⁻¹‖ ≤ 1/100 := by
    rw [mul_comm a]
    exact (mul_le_mul_of_nonneg_left hnlo (norm_nonneg _)).trans hprod
  have hErr : -(1/100) ≤ a*(g+w⁻¹).re := by
    have hh := Complex.re_le_norm (-(g+w⁻¹))
    rw [Complex.neg_re, norm_neg] at hh
    linarith only [mul_le_mul_of_nonneg_left hh ha.le, hErrNorm]
  have htSq : 4*a^2 ≤ t^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 2*a by positivity) ht 2
    rw [mul_pow, sq_abs] at hh
    norm_num at hh
    exact hh
  have hsq : Complex.normSq w = a^2+t^2 := by
    rw [Complex.normSq_apply, hre, him]
    ring
  have hmain : a*(w⁻¹).re ≤ 1/5 := by
    rw [Complex.inv_re, hre, hsq, ← mul_div_assoc]
    have hden : 0 < a^2+t^2 := add_pos_of_pos_of_nonneg (pow_pos ha _) (sq_nonneg _)
    apply (div_le_iff₀ hden).mpr
    nlinarith only [htSq]
  have hscore : SieveZero.score (TwistDisk.shift riemannZeta t) a = a*g.re :=
    TwistDisk.score _ _ _ hd
  rw [hscore]
  rw [Complex.add_re, mul_add] at hErr
  linarith only [hErr, hmain]

end BPSW.TwistNear
end

/- Adapted from BPSW.TwistZero in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistZero

open DirichletCharacter BPSW.SieveZero BPSW.TwistDisk BPSW.TwistRange
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T t ε : ℝ}

set_option maxHeartbeats 850000 in
def Pole (ε : ℝ) : Prop := ∀ z : ℂ, 0 < ‖z-1‖ → ‖z-1‖ < ε →
  riemannZeta z ≠ 0 ∧ ‖(z-1)*logDeriv riemannZeta z + 1‖ ≤ 1/100

set_option maxHeartbeats 850000 in
theorem principal (hχ : χ.IsPrimitive) (he : χ = 1) :
    LFunction χ = riemannZeta := by
  have hq : q = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp he)
  subst q
  exact LFunction_modOne_eq

set_option maxHeartbeats 850000 in
theorem lower (p : Params a R K M) (g : Growth q χ R M T)
    (hχ : χ.IsPrimitive) (hr : Pole ε) (he : 5*R ≤ ε)
    (ht : |t| ≤ 2*T) (ha : 2*a ≤ |t|) :
    -(21/100) ≤ SieveZero.score (shift (LFunction χ) t) a := by
  by_cases h : χ ≠ 1 ∨ 4*R ≤ |t|
  · linarith only [(TwistRange.test p g ht h).lower]
  push Not at h
  rw [principal hχ h.1]
  exact TwistNear.lower p.small.pos ha (by linarith only [p.small.pos,p.gap,h.2,he]) hr

set_option maxHeartbeats 850000 in
def All (U : ℕ) (R M T : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], d ≤ U → ∀ ψ : DirichletCharacter ℂ d,
    ψ.IsPrimitive → Growth d ψ R M T

set_option maxHeartbeats 850000 in
theorem exclude {U : ℕ} (p : Params a R K M) (g : All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (ht : |t| ≤ T) (ha : a ≤ |t|) (hc : χ ≠ 1 ∨ 4*R ≤ |t|) :
    ¬Near (shift (LFunction χ) t) a := by
  have ht' : |t| ≤ 2*T := by linarith only [ht,abs_nonneg t]
  refine TwistThree.exclude χ p.small.pos t p.small.score_le
    (TwistRange.test p (g q hq χ hχ) ht' hc) ?_
  intro d hd hdiv ψ hψ
  refine lower p (g _ ((Nat.le_of_dvd (NeZero.pos q) hdiv).trans hq) ψ hψ)
    hψ hr he ?_ ?_ <;> rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] <;> linarith

end BPSW.TwistZero
end

/- Adapted from BPSW.TwistRegular in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Topology
open Filter Metric DirichletCharacter

namespace BPSW.TwistRegular

set_option maxHeartbeats 850000 in
noncomputable abbrev G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
set_option maxHeartbeats 850000 in
noncomputable def Z : ℂ → ℂ := dslope G 1

set_option maxHeartbeats 850000 in
theorem G_one : G 1 = 1 := by simp [G, LFunctionTrivChar₁]

set_option maxHeartbeats 850000 in
theorem G_apply {z : ℂ} (hz : z ≠ 1) : G z = (z-1)*riemannZeta z := by
  unfold G LFunctionTrivChar₁
  rw [Function.update_of_ne hz, LFunctionTrivChar, LFunction_modOne_eq]

set_option maxHeartbeats 850000 in
theorem logDeriv_G {z : ℂ} (hz : z ≠ 1) (hne : riemannZeta z ≠ 0) :
    logDeriv G z = (z-1)⁻¹ + logDeriv riemannZeta z := by
  rw [add_comm ((z-1)⁻¹), logDeriv_apply, logDeriv_apply, G_apply hz,
    deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hz, LFunctionTrivChar, LFunction_modOne_eq]
  field_simp [sub_ne_zero.mpr hz, hne]

set_option maxHeartbeats 850000 in
theorem differentiable_Z : Differentiable ℂ Z := by
  exact differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (Filter.univ_mem : (Set.univ : Set ℂ) ∈ nhds (1:ℂ))).mpr
      (differentiable_LFunctionTrivChar₁ 1).differentiableOn)

set_option maxHeartbeats 850000 in
theorem Z_apply {z : ℂ} (hz : z ≠ 1) : Z z = riemannZeta z - (z-1)⁻¹ := by
  rw [Z, dslope_of_ne _ hz, slope_def_field, G_apply hz, G_one, sub_div,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz), one_div]

set_option maxHeartbeats 850000 in
theorem radius : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z : ℂ, ‖z-1‖ < ε →
    G z ≠ 0 ∧ ‖logDeriv G z‖ ≤ C ∧ ‖Z z‖ ≤ C := by
  have hd : Differentiable ℂ G := differentiable_LFunctionTrivChar₁ 1
  have hc : ContinuousAt (logDeriv G) 1 :=
    (hd.contDiff.continuous_deriv le_rfl).continuousAt.div hd.continuous.continuousAt
      (by rw [G_one]; exact one_ne_zero)
  let C := max ‖logDeriv G (1:ℂ)‖ ‖Z (1:ℂ)‖ + 1
  have hC₁ : ‖logDeriv G (1:ℂ)‖ < C :=
    (le_max_left ‖logDeriv G (1:ℂ)‖ ‖Z (1:ℂ)‖).trans_lt (by dsimp [C]; linarith)
  have hC₂ : ‖Z (1:ℂ)‖ < C :=
    (le_max_right ‖logDeriv G (1:ℂ)‖ ‖Z (1:ℂ)‖).trans_lt (by dsimp [C]; linarith)
  have hC : 0 < C := (norm_nonneg _).trans_lt hC₁
  have hnz : ∀ᶠ z : ℂ in nhds 1, 0 < ‖G z‖ :=
    hd.continuous.continuousAt.norm.eventually (lt_mem_nhds (by
      change 0 < ‖G (1:ℂ)‖
      rw [G_one, norm_one]
      norm_num))
  have hLog : ∀ᶠ z : ℂ in nhds 1, ‖logDeriv G z‖ < C := hc.norm.eventually (gt_mem_nhds hC₁)
  have hZ : ∀ᶠ z : ℂ in nhds 1, ‖Z z‖ < C :=
    differentiable_Z.continuous.continuousAt.norm.eventually (gt_mem_nhds hC₂)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hnz.and (hLog.and hZ))
  refine ⟨ε, C, hε, hC, ?_⟩
  intro z hz
  obtain ⟨hn, hl, hZ'⟩ := hb z (by simpa only [mem_ball, dist_eq_norm] using hz)
  exact ⟨norm_pos_iff.mp hn, hl.le, hZ'.le⟩

end BPSW.TwistRegular
end

/- Adapted from BPSW.WideIdent in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.WideIdent

open BPSW.WideDiff BPSW.WideStep BPSW.WideLimit BPSW.TwistRegular
open DirichletCharacter Filter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

set_option maxHeartbeats 850000 in
theorem power (z : ℂ) (m : ℕ) :
    ‖(↑((2:ℕ)^m):ℂ) * f z (↑((2:ℕ)^m))‖ =
      Real.exp ((1-z.re)*Real.log 2)^m := by
  rw [norm_mul,Complex.norm_natCast,f,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,← Real.exp_nat_mul]
  have h : (0:ℝ) < ↑((2:ℕ)^m) := by positivity
  conv_lhs => lhs; rw [← Real.exp_log h]
  rw [← Real.exp_add,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  congr 1
  ring

set_option maxHeartbeats 850000 in
private theorem initial (χ : DirichletCharacter ℂ q) (hz : 1 < z.re) :
    Tendsto (fun m : ℕ => S χ (2^m) z) atTop (nhds (LFunction χ z)) := by
  have ht : Tendsto (fun m : ℕ => (2:ℕ)^m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.le_succ _)) tendsto_id
  refine ((BalanceWave.basic χ hz).tendsto_sum_nat.comp ht).congr' (Eventually.of_forall ?_)
  intro m
  have he : Finset.range (2^m+1) = insert 0 (Finset.Ioc 0 (2^m)) := by
    ext n
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioc]
    have hn : 0 ≤ (2:ℕ)^m := Nat.zero_le _
    omega
  rw [Function.comp_apply,he,Finset.sum_insert (by simp)]
  simp [S,BalanceWave.wave]

set_option maxHeartbeats 850000 in
theorem right (hχ : χ.IsPrimitive) (hz : 1 < z.re) : F χ z = g χ z * LFunction χ z := by
  have hu : Tendsto (fun m : ℕ => (↑((2:ℕ)^m):ℂ) * f z (↑((2:ℕ)^m))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [power]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by norm_num))))
  have hv := (initial χ hz).const_mul (g χ z)
  refine tendsto_nhds_unique (tends hχ (by linarith : 1/2 < z.re)) ?_
  by_cases h : χ = 1
  · simpa only [Q,if_pos h,add_zero] using hv.add hu
  simpa only [Q,if_neg h,add_zero] using hv

set_option maxHeartbeats 850000 in
private theorem conn : IsPreconnected half := by
  suffices Convex ℝ half from this.isPreconnected
  intro x hx y hy a b ha hb he
  change 1/2 < x.re at hx
  change 1/2 < y.re at hy
  change 1/2 < (a • x + b • y).re
  rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at he
    simpa [← h,he] using hy
  nlinarith only [mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb,he]

set_option maxHeartbeats 850000 in
theorem eq (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (hn : χ ≠ 1 ∨ z ≠ 1) :
    F χ z = g χ z * LFunction χ z := by
  have ht : (2:ℂ) ∈ half := by norm_num [half]
  have hw : ∀ᶠ u : ℂ in nhds 2, 1 < u.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2:ℂ).re)
  by_cases he : χ = 1
  · rw [g,if_pos he,TwistZero.principal hχ he,← G_apply (hn.resolve_left (not_not.mpr he))]
    refine (analytic hχ).eqOn_of_preconnected_of_eventuallyEq
      ((differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd op)
      conn ht ?_ hz
    filter_upwards [hw] with u hu
    change F χ u = G u
    rw [right hχ hu,g,if_pos he,TwistZero.principal hχ he,G_apply (by intro h; simp [h] at hu)]
  rw [g,if_neg he,one_mul]
  refine (analytic hχ).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_LFunction he).differentiableOn.analyticOnNhd op) conn ht ?_ hz
  filter_upwards [hw] with u hu
  rw [right hχ hu,g,if_neg he,one_mul]

end BPSW.WideIdent
end

/- Adapted from BPSW.WideTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.WideTail

open BPSW.WideDiff BPSW.WideDyad BPSW.WideLimit DirichletCharacter
variable {q m : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

omit [NeZero q] in
set_option maxHeartbeats 850000 in
theorem price (hz : |z.re-1| ≤ 1/4) (hm : ((q:ℝ)*(|z.im|+3))^2 ≤ (2:ℝ)^m) :
    8*(q:ℝ)*(2+‖z‖)*ratio^m ≤ 16 := by
  have he : ratio^2 = (1:ℝ)/2 := by
    rw [ratio,sq,← Real.exp_add,show -(1/2)*Real.log 2 + -(1/2)*Real.log 2 = -Real.log 2 by ring,
      Real.exp_neg,Real.exp_log (by norm_num),one_div]
  have hr := decay.1
  have hu : (q:ℝ)*(|z.im|+3)*ratio^m ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,← pow_mul,mul_comm m 2,pow_mul,he,div_pow,one_pow,one_pow,
      mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact hm
  have hs : 2+‖z‖ ≤ 2*(|z.im|+3) := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    have hl := (abs_le.mp hz).1
    have hh := (abs_le.mp hz).2
    rw [abs_of_nonneg (by linarith : 0 ≤ z.re)] at h
    linarith [abs_nonneg z.im]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8*(q:ℝ))) (by positivity : 0 ≤ ratio^m)).trans ?_
  linarith only [hu]

set_option maxHeartbeats 850000 in
theorem bound {P : ℝ} (hχ : χ.IsPrimitive) (hz : |z.re-1| ≤ 1/4)
    (hn : χ ≠ 1 ∨ z ≠ 1) (hm : ((q:ℝ)*(|z.im|+3))^2 ≤ (2:ℝ)^m)
    (hp : 0 ≤ P) (hP : χ = 1 → Real.exp ((1-z.re)*Real.log 2)^m ≤ ‖z-1‖*P) :
    ‖LFunction χ z‖ ≤ ‖S χ (2^m) z‖ + P + 16 := by
  have hh : 1/2 < z.re := by linarith [(abs_le.mp hz).1]
  have hg : 0 < ‖g χ z‖ := by
    rw [norm_pos_iff,g]
    split
    · next he => exact sub_ne_zero.mpr (hn.resolve_left (not_not.mpr he))
    exact one_ne_zero
  have he := error hχ hh m
  rw [WideIdent.eq hχ hh hn] at he
  have h₁ : ‖g χ z * LFunction χ z - Q χ (2^m) z‖ ≤ ‖g χ z‖ * 16 :=
    he.trans (by
      have h := mul_le_mul_of_nonneg_left (price hz hm) hg.le
      convert h using 1
      ring)
  have h₂ : ‖Q χ (2^m) z‖ ≤ ‖g χ z‖*(‖S χ (2^m) z‖+P) := by
    rw [Q,mul_add]
    refine (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le ?_)
    split
    · next hc => rw [WideIdent.power,g,if_pos hc]; exact hP hc
    rw [norm_zero]
    exact mul_nonneg hg.le hp
  have hi := norm_add_le (g χ z * LFunction χ z - Q χ (2^m) z) (Q χ (2^m) z)
  rw [sub_add_cancel,norm_mul] at hi
  apply le_of_mul_le_mul_left _ hg
  rw [mul_add]
  exact hi.trans ((add_le_add h₁ h₂).trans_eq (add_comm _ _))

end BPSW.WideTail
end

/- Adapted from BPSW.TwistInterior in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Metric

namespace BPSW.TwistInterior

set_option maxHeartbeats 850000 in
private theorem normalized {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hne : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ G : ℂ → ℂ, G c = 0 ∧ (∀ z ∈ ball c r, HasDerivAt G (logDeriv f z) z) ∧
      ∀ z ∈ ball c r, f z = f c * Complex.exp (G z) := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c r) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨G, h0, hG⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨G, h0, hG, ?_⟩
  let g := fun z => Complex.exp (G z)
  have hg (z : ℂ) (hz : z ∈ ball c r) : HasDerivAt g (g z * logDeriv f z) z :=
    (hG z hz).cexp
  have hgn (z : ℂ) (_ : z ∈ ball c r) : g z ≠ 0 := Complex.exp_ne_zero _
  have he : Set.EqOn (logDeriv f) (logDeriv g) (ball c r) := by
    intro z hz
    rw [logDeriv_apply g, (hg z hz).deriv, mul_div_cancel_left₀ _ (hgn z hz)]
  obtain ⟨a, _, ha⟩ := (logDeriv_eqOn_iff hf
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    isOpen_ball (convex_ball c r).isPreconnected hgn hne).mp he
  have hac : f c = a := by
    simpa [g, h0] using ha (mem_ball_self hr)
  intro z hz
  rw [hac]
  exact ha hz

set_option maxHeartbeats 850000 in
theorem bound {f : ℂ → ℂ} {c : ℂ} {r K : ℝ} (hr : 0 < r) (hk : 0 < K)
    (hf : DifferentiableOn ℂ f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0)
    (hb : ∀ z ∈ ball c r, ‖f z‖ ≤ Real.exp K * ‖f c‖)
    {z : ℂ} (hz : z ∈ closedBall c (r/4)) :
    ‖logDeriv f z‖ ≤ 8*K/r := by
  obtain ⟨G, h0, hG, he⟩ := normalized hr hf hne
  have hd : DifferentiableOn ℂ G (ball c r) :=
    fun w hw => (hG w hw).differentiableAt.differentiableWithinAt
  have hshift (u : ℂ) (hu : u ∈ ball 0 r) : u+c ∈ ball c r := by
    simpa [mem_ball, dist_eq_norm] using hu
  have hRe (u : ℂ) (hu : u ∈ ball 0 r) : (G (u+c)).re ≤ K := by
    have hh := hb _ (hshift u hu)
    rw [he _ (hshift u hu), norm_mul, Complex.norm_exp, mul_comm] at hh
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right hh
      (norm_pos_iff.mpr (hne c (mem_ball_self hr))))
  have hd' : DifferentiableOn ℂ (fun u => G (u+c)) (ball 0 r) :=
    hd.comp (differentiableOn_id.add_const c) (fun u hu => hshift u hu)
  have hNorm (w : ℂ) (hw : dist w c ≤ r/2) : ‖G w‖ ≤ 2*K := by
    have hw' : ‖w-c‖ ≤ r/2 := by simpa only [dist_eq_norm] using hw
    have hh := Complex.borelCaratheodory_zero hk hd' (fun {u} hu => hRe u hu) hr
      (mem_ball_zero_iff.mpr (show ‖w-c‖ < r by linarith only [hw', hr])) (by simp [h0])
    rw [sub_add_cancel] at hh
    refine hh.trans ((div_le_iff₀ (by linarith only [hw', hr])).mpr ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [hw']) (by positivity)
  have hNear (w : ℂ) (hw : w ∈ closedBall z (r/4)) : dist w c ≤ r/2 := calc
    _ ≤ dist w z + dist z c := dist_triangle _ _ _
    _ ≤ r/4+r/4 := add_le_add (mem_closedBall.mp hw) (mem_closedBall.mp hz)
    _ = _ := by ring
  have hSub : closedBall z (r/4) ⊆ ball c r := fun w hw =>
    mem_ball.mpr ((hNear w hw).trans_lt (by linarith only [hr]))
  have hz' : z ∈ ball c r :=
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith only [hr]))
  rw [← (hG z hz').deriv]
  calc
    _ ≤ (2*K)/(r/4) := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by positivity) (hd.diffContOnCl_ball hSub)
      (fun w hw => hNorm w (hNear w (mem_closedBall.mpr (mem_sphere.mp hw).le)))
    _ = _ := by rw [div_div_eq_mul_div]; congr 1; ring

end BPSW.TwistInterior
end

/- Adapted from BPSW.TwistBand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistBand

open DirichletCharacter BPSW.SieveZero BPSW.TwistDisk BPSW.TwistRange BPSW.TwistZero Metric

variable {U q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T t ε : ℝ}

set_option maxHeartbeats 850000 in
theorem zeroFree (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (ht : |t| ≤ T) (hc : χ ≠ 1 ∨ 4*R ≤ |t|)
    (hpage : χ ≠ 1 → ¬Near (LFunction χ) (101*a)) :
    ¬Near (shift (LFunction χ) t) a := by
  rcases le_or_gt a |t| with h | h
  · exact TwistZero.exclude p g hr he hq hχ ht h hc
  have hn := hc.resolve_right (by linarith only [p.small.pos,p.gap,h])
  rintro ⟨z,hz,h0⟩
  apply hpage hn
  refine ⟨z+t*Complex.I,mem_closedBall.mpr ?_,h0⟩
  have hd : dist (z+t*Complex.I) z = |t| := by
    simp [dist_eq_norm]
  exact (dist_triangle _ z _).trans (by linarith only [hd,h,mem_closedBall.mp hz])

set_option maxHeartbeats 850000 in
theorem window (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (ht : |t| ≤ T) (hc : χ ≠ 1 ∨ 4*R ≤ |t|)
    (hpage : χ ≠ 1 → ¬Near (LFunction χ) (101*a)) :
    let δ := a/2000
    let c := center δ + t*Complex.I
    DifferentiableOn ℂ (LFunction χ) (ball c (16*δ)) ∧
    ∀ z ∈ ball c (16*δ), LFunction χ z ≠ 0 ∧
      ‖LFunction χ z‖ ≤ Real.exp K * ‖LFunction χ c‖ := by
  intro δ c
  have hd : 0 < δ := p.inner.pos
  have hd' : 16*δ ≤ R := by unfold δ; linarith only [p.gap,p.small.pos]
  have hi (z : ℂ) (hz : z ∈ ball c (16*δ)) :
      |z.re-1| ≤ 4*R ∧ |z.im| ≤ 2*T+3*R ∧ (χ ≠ 1 ∨ R ≤ ‖z-1‖) := by
    obtain ⟨h₁,h₂,h₃⟩ := sides hd (by linarith : δ ≤ R)
      (by linarith only [ht,abs_nonneg t] : |t| ≤ 2*T)
      (show z ∈ closedBall c (3*R) from mem_closedBall.mpr ((mem_ball.mp hz).le.trans
        (by linarith only [hd',p.hr])))
    exact ⟨h₁,h₂,hc.imp_right (by intro h; linarith)⟩
  constructor
  · intro z hz
    refine (differentiableAt_LFunction χ z ?_).differentiableWithinAt
    rcases (hi z hz).2.2 with h | h
    · exact Or.inr h
    · left
      exact sub_ne_zero.mp (norm_pos_iff.mp (p.hr.trans_le h))
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := hi z hz
  refine ⟨?_,(g q hq χ hχ z h₁ h₂ h₃).trans (ratio χ p.inner p.fee t)⟩
  intro h0
  apply zeroFree p g hr he hq hχ ht hc hpage
  refine ⟨z-t*Complex.I,mem_closedBall.mpr ?_,by unfold shift; rwa [sub_add_cancel]⟩
  have hh : dist (z-t*Complex.I) (center δ) = dist z c := by
    unfold c
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    ring
  refine (dist_triangle _ (center δ) _).trans ?_
  rw [hh,dist_one hd]
  have hδ : a = 2000*δ := by unfold δ; ring
  linarith only [mem_ball.mp hz,hδ,hd]

end BPSW.TwistBand
end

/- Adapted from BPSW.TwistStrip in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistStrip

open DirichletCharacter BPSW.SieveZero BPSW.TwistRange BPSW.TwistZero Metric

variable {U q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T ε : ℝ} {z : ℂ}

set_option maxHeartbeats 850000 in
theorem close {δ : ℝ} (hd : 0 < δ) (hz : |z.re-1| ≤ 2*δ) :
    z ∈ closedBall (center δ+z.im*Complex.I) (16*δ/4) := by
  have he : z-(center δ+z.im*Complex.I) = (↑(z.re-1-δ):ℂ) := by
    apply Complex.ext <;> simp [center]
    ring
  rw [mem_closedBall_iff_norm,he,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hz).1,hd],by linarith only [(abs_le.mp hz).2,hd]⟩

set_option maxHeartbeats 850000 in
def Free (U : ℕ) (a : ℝ) : Prop := ∀ i, ¬SievePage.Exceptional U (101*a) i

set_option maxHeartbeats 850000 in
theorem bound (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hf : Free U a) (hq : q ≤ U) (hχ : χ.IsPrimitive)
    (hz : |z.re-1| ≤ 2*(a/2000)) (ht : |z.im| ≤ T) (hc : χ ≠ 1 ∨ 4*R ≤ |z.im|) :
    LFunction χ z ≠ 0 ∧ ‖LFunction χ z‖ ≤ M ∧
      ‖logDeriv (LFunction χ) z‖ ≤ 8*K/(16*(a/2000)) := by
  have hp (hn : χ ≠ 1) : ¬Near (LFunction χ) (101*a) := by
    have hu : 1 < q := by
      have hq' := NeZero.pos q
      have hh : q ≠ 1 := fun h => hn (eq_one_iff_conductor_eq_one.mpr (hχ.trans h))
      omega
    exact fun h => hf ⟨q,χ⟩ ⟨hu,hq,hχ,inferInstance,h⟩
  obtain ⟨hd,hw⟩ := TwistBand.window p g hr he hq hχ ht hc hp
  have hδ := p.inner.pos
  have hl := close hδ hz
  have hi := closedBall_subset_ball (show 16*(a/2000)/4 < 16*(a/2000) by linarith) hl
  refine ⟨(hw z hi).1,g q hq χ hχ z ?_ ?_ ?_,
    TwistInterior.bound (by positivity) p.hk hd (fun w h => (hw w h).1)
      (fun w h => (hw w h).2) hl⟩
  · linarith only [hz,p.gap,p.small.pos]
  · linarith only [ht,p.hr,abs_nonneg z.im]
  · refine hc.imp_right fun h => ?_
    have he' := Complex.abs_im_le_norm (z-1)
    rw [Complex.sub_im,Complex.one_im,sub_zero] at he'
    linarith only [he',h,p.hr]

end BPSW.TwistStrip
end

/- Adapted from BPSW.PageAdjacent in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PageAdjacent

open BPSW.SievePage BPSW.SieveLandau Filter

set_option maxHeartbeats 850000 in
def Good (v : ℕ) := ∀ i, ¬Exceptional (2^v) (scale (2^(v+1))) i

set_option maxHeartbeats 850000 in
theorem enlarge {R T : ℕ} {a b : ℝ} {i : Family}
    (hr : R ≤ T) (ha : a ≤ b) (hi : Exceptional R a i) : Exceptional T b i := by
  obtain ⟨hl,hu,hp,hn,z,hz,he⟩ := hi
  exact ⟨hl,hu.trans hr,hp,hn,z,Metric.closedBall_subset_closedBall
    (div_le_div_of_nonneg_right ha (by norm_num)) hz,he⟩

set_option maxHeartbeats 850000 in
theorem same {v : ℕ} {i k : Family}
    (h : Single (2^(v+1)) (scale (2^(v+1))))
    (hi : Exceptional (2^v) (scale (2^(v+1))) i)
    (hk : Exceptional (2^(v+1)) (scale (2^(v+1+1))) k) : i = k := by
  refine h.unique i k (enlarge (Nat.pow_le_pow_right (by decide) (Nat.le_succ v)) le_rfl hi)
    (enlarge le_rfl ?_ hk)
  have hl : 1 < (2:ℕ)^(v+1) := Nat.one_lt_two_pow (by omega)
  have hh : (2:ℕ)^(v+1) ≤ 2^(v+1+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hp := Real.log_pos (by exact_mod_cast hl : (1:ℝ) < ↑((2:ℕ)^(v+1)))
  exact one_div_le_one_div_of_le (by positivity : 0 < 20000 * Real.log (↑((2:ℕ)^(v+1))))
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.cast_le.mpr hh)) (by norm_num))

set_option maxHeartbeats 850000 in
theorem frequent : ∃ᶠ v : ℕ in atTop, Good v := by
  obtain ⟨B,hB⟩ := page
  rw [frequently_atTop]
  intro m
  by_contra! h
  have bad (v : ℕ) (hv : m ≤ v) : ∃ i, Exceptional (2^v) (scale (2^(v+1))) i :=
    not_forall_not.mp (h v hv)
  let t := max m B
  obtain ⟨i,hi⟩ := bad t (le_max_left _ _)
  have allv (v : ℕ) (hv : t ≤ v) : Exceptional (2^v) (scale (2^(v+1))) i := by
    induction v, hv using Nat.le_induction with
    | base => exact hi
    | @succ v hv ih =>
      have hm := (le_max_left m B).trans hv
      have hb : B ≤ 2^(v+1) := ((le_max_right m B).trans hv).trans
        ((Nat.le_succ v).trans Nat.lt_two_pow_self.le)
      obtain ⟨k,hk⟩ := bad (v+1) (by omega)
      exact (same (hB _ hb).2 ih hk).symm ▸ hk
  obtain ⟨A,hA⟩ := SieveEscape.escape i.1
  let v := max A t
  have ha : A ≤ 2^(v+1) :=
    (le_max_left A t).trans ((Nat.le_succ v).trans Nat.lt_two_pow_self.le)
  exact (lt_irrefl i.1) (hA _ ha i (enlarge
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ v)) le_rfl (allv v (le_max_right _ _))))

end BPSW.PageAdjacent
end

/- Adapted from BPSW.SlotAverage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotAverage

variable {n w : ℕ} {δ : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def paid (n w : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ rough n w, (Real.log (↑(2*n:ℕ):ℝ) / Real.log i) * f i

set_option maxHeartbeats 850000 in
theorem weighted (w : ℕ) (hn : 2 ≤ n)
    (hl : Real.log (↑(2*n:ℕ):ℝ) ≤ (1+δ)*Real.log n) (hd : 0 ≤ δ)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ rough n w, f i) ≤ paid n w f ∧
      paid n w f ≤ (1+δ)*(∑ i ∈ rough n w, f i) := by
  have hh (i : ℕ) (hi : i ∈ rough n w) :
      1 ≤ Real.log (↑(2*n:ℕ):ℝ) / Real.log i ∧
      Real.log (↑(2*n:ℕ):ℝ) / Real.log i ≤ 1+δ := by
    obtain ⟨hl',hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
    have hp := Real.log_pos (by exact_mod_cast (show 1 < i by omega) : (1:ℝ) < i)
    exact ⟨(one_le_div hp).mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hu)),
      (div_le_iff₀ hp).mpr (hl.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl'.le)) (by positivity)))⟩
  rw [paid,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi => le_mul_of_one_le_left (hf i) (hh i hi).1,
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hh i hi).2 (hf i)⟩

set_option maxHeartbeats 850000 in
theorem scaled (w n : ℕ) (f : ℕ → ℝ) :
    scale n * (∑ i ∈ Finset.Ioc n (2*n), single w (C w) i * f i) =
      paid n w f / (n * V w) := by
  rw [scale,paid,rough,Finset.sum_filter,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold single MassConvolution.U C
  split <;> ring

set_option maxHeartbeats 850000 in
theorem subtract (s m w : ℕ) :
    centerSum s m (single w (C w)) =
      (paid (N s m) w (F s m) - center s m * paid (N s m) w (fun _ => 1)) /
        (N s m * V w) := by
  unfold centerSum
  rw [scaled]
  unfold paid
  simp only [mul_sub,Finset.sum_sub_distrib,mul_one,Finset.mul_sum]
  simp only [mul_comm (center s m)]

end BPSW.SlotAverage
end

/- Adapted from BPSW.SlotApprox in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotApprox

variable {a b d δ e s t u x c y : ℝ}

set_option maxHeartbeats 850000 in
theorem enclose (hx : 0 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/8) (he : e ≤ δ)
    (hl : (1-e)*x-d ≤ s) (hh : s ≤ x/(1-e)+d)
    (hc : d ≤ δ*x) (ha : s ≤ a) (hb : a ≤ (1+δ)*s) :
    (1-2*δ)*x ≤ a ∧ a ≤ (1+5*δ)*x := by
  have ht : x/(1-e) ≤ (1+2*δ)*x := by
    rw [div_le_iff₀ (by linarith)]
    have h : 1 ≤ (1+2*δ)*(1-e) := by
      nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*δ by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h hx]
  have hw : s ≤ (1+3*δ)*x := by linarith only [hh,ht,hc]
  constructor
  · linarith only [hl,hc,ha,mul_le_mul_of_nonneg_right he hx]
  · have h : (1+δ)*(1+3*δ) ≤ 1+5*δ := by nlinarith
    linarith only [hb,mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+δ by positivity),
      mul_le_mul_of_nonneg_right h hx]

set_option maxHeartbeats 850000 in
theorem difference (hx : 0 < x) (hc : 0 ≤ c)
    (ha : (1-2*δ)*(x*c) ≤ a ∧ a ≤ (1+5*δ)*(x*c))
    (hb : (1-2*δ)*x ≤ b ∧ b ≤ (1+5*δ)*x) :
    |(a - c*b)/x| ≤ 7*δ*c := by
  rw [abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_le]
  constructor <;> linarith only [ha.1,ha.2,mul_le_mul_of_nonneg_left hb.1 hc,
    mul_le_mul_of_nonneg_left hb.2 hc]

end BPSW.SlotApprox
end

/- Adapted from BPSW.SlotAnchor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotAnchor

open BPSW.SlotApprox BPSW.SlotAverage BPSW.ShortTail
open BPSW.BoxDyadic (D left)
variable {s m w r : ℕ} {δ : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (hn : 2 ≤ N s m) (hw : 120120 ≤ w) (hl : w ≤ 2^left s m)
    (hr : Even r) (he : fee r ≤ δ) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hx : Real.log (↑(2*N s m:ℕ):ℝ) ≤ (1+δ)*Real.log (N s m))
    (ha : 23040 * (D s m:ℝ) * (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w)) :
    |centerSum s m (single w (C w))| ≤ 7*δ*center s m := by
  let n := N s m
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have he' : fee r < 1 := by linarith
  have hp := (SlotEuler.upper (show 1 < w by omega)).1
  have hn' : 0 < n := by unfold n; omega
  have hD : 1 ≤ (D s m:ℝ) := by
    exact_mod_cast (show 1 ≤ D s m by unfold D; exact Nat.pow_pos (by decide))
  have hb : (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hD])) ha
  have hf : BoxPrime.mass s m * D s m * (w:ℝ)^(2*r+5) ≤
      δ * (N s m * V w * center s m) := by
    have hh := mul_le_mul_of_nonneg_right ha hc
    unfold center at *
    linarith only [hh]
  rw [subtract]
  refine difference (mul_pos (Nat.cast_pos.mpr hn') hp) hc ?_ ?_
  · obtain ⟨hl',hu'⟩ := MassSlots.bounds hw hl hr he' n
    obtain ⟨ha',hb'⟩ := weighted w hn hx hd.le (f := F s m) (by
      intro i; unfold F BoxWeight.weight; split <;> positivity)
    refine enclose (by positivity) hd hu he ?_ ?_ hf ha' hb'
    · unfold n at hl'
      linarith only [hl']
    · unfold n at hu'
      rw [← mul_div_assoc _ _ (1-fee r)] at hu'
      convert hu' using 1
      ring
  · obtain ⟨hl',hu'⟩ := MassClass.plain (by omega : 1 ≤ w) hr he' (N s m)
    obtain ⟨ha',hb'⟩ := weighted w hn hx hd.le (f := fun _ => 1) (fun _ => zero_le_one)
    rw [Finset.sum_const,nsmul_eq_mul,mul_one] at ha' hb'
    refine enclose (by positivity) hd hu he ?_ ?_ hb ha' hb'
    · linarith only [hl']
    · rw [← mul_div_assoc _ _ (1-fee r)] at hu'
      exact hu'

end BPSW.SlotAnchor
end

/- Adapted from BPSW.SlotSize in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.BoxDyadic BPSW.MassData

namespace BPSW.SlotSize

set_option maxHeartbeats 650000 in
private theorem dyadic {s m : ℕ} (hs : 100 ≤ s) (hm : 1 ≤ m) :
    (2:ℕ)^m ≤ 2^left s m ∧ 2^m ≤ N s m ∧ D s m * 2^m * 2^m ≤ N s m := by
  have ha : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have hl : left s m + 9*m = 12*s*m := by
    unfold left
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hr : right s m + 3*m = 12*s*m := by
    unfold right
    rw [mul_comm m, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hslack : right s m * (2*s) + 6*(s*m) = bits s m := by
    unfold bits
    nlinarith only [congrArg (fun x => x*s) hr]
  have hroom : right s m * (2*s) + m + m ≤ bits s m-1 := by omega
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by linarith only [ha, hl]), ?_, ?_⟩
  · unfold N
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [D, N, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hroom

set_option maxHeartbeats 650000 in
theorem eventual {s : ℕ} (hs : 100 ≤ s) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 2^m ≤ 2^left s m ∧ 2 ≤ N s m ∧
      Real.log (↑(2*N s m:ℕ):ℝ) ≤ (1+δ)*Real.log (N s m) ∧
      (23040:ℝ)*D s m*(2:ℝ)^m ≤ δ*N s m := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈(23040:ℝ)/δ⌉₊)] with m hm
  obtain ⟨hm1, hmceil⟩ := max_le_iff.mp hm
  obtain ⟨hl, hmN, hprod⟩ := dyadic hs hm1
  have hN : 2 ≤ N s m := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm1).trans hmN
  have hlarge : (23040:ℝ)/δ ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hmceil)
  have hpay : (23040:ℝ) ≤ δ*m := by
    simpa only [mul_comm] using (div_le_iff₀ hd).mp hlarge
  refine ⟨hl, hN, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity : 0 < (↑(2^m:ℕ):ℝ)) (Nat.cast_le.mpr hmN)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hpos : (0:ℝ) < N s m := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hpos.ne']
    have hone : (1:ℝ) ≤ δ*m := (by norm_num : (1:ℝ) ≤ 23040).trans hpay
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hone hlog2,
      mul_le_mul_of_nonneg_left hlog hd.le]
  · have hpow : (m:ℝ) ≤ (2:ℝ)^m := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hprod' : (D s m:ℝ)*(2:ℝ)^m*(2:ℝ)^m ≤ (N s m:ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le.mpr hprod : (↑(D s m*2^m*2^m:ℕ):ℝ) ≤ (N s m:ℝ))
    calc
      _ = (23040:ℝ)*((D s m:ℝ)*(2:ℝ)^m) := by ring
      _ ≤ (δ*(2:ℝ)^m)*((D s m:ℝ)*(2:ℝ)^m) :=
        mul_le_mul_of_nonneg_right (hpay.trans (mul_le_mul_of_nonneg_left hpow hd.le))
          (by positivity)
      _ = δ*((D s m:ℝ)*(2:ℝ)^m*(2:ℝ)^m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod' hd.le

end BPSW.SlotSize
end

/- Adapted from BPSW.SlotSingle in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotSingle

open BPSW.ShortTail
open BPSW.BoxDyadic (D left)

set_option maxHeartbeats 850000 in
theorem eventual {s : ℕ} (hs : 100 ≤ s) (e : ℝ) :
    ∃ L W : ℕ, ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, W ≤ w → w^L ≤ 2^m →
      e * centerSum s m (single w (C w)) ≤ center s m/64 := by
  let δ := 1/(512*(|e|+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (512*(|e|+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hu : δ ≤ 1/8 := by linarith only [he,mul_nonneg hd.le (abs_nonneg e)]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.exp 216/δ) (by norm_num : (1:ℝ) < 4)
  let r := k+k
  have hf : fee r ≤ δ := by
    rw [fee,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hd).mp (hk.le.trans (pow_le_pow_right₀ (by norm_num)
      (by unfold r; omega : k ≤ r)))
  obtain ⟨W,hW⟩ := eventually_atTop.1 (SlotPrice.decay (by norm_num : (0:ℝ) ≤ 1))
  refine ⟨2*r+6,max 120120 W,?_⟩
  filter_upwards [SlotSize.eventual hs hd,SlotCenter.eventual hs] with m hh hm
  obtain ⟨hl,hn,hx,ha⟩ := hh
  have hc := (SlotCenter.positive hs).1.trans_le hm.2.1
  intro w hw hz
  obtain ⟨hw,hw'⟩ := max_le_iff.mp hw
  have hp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hh : C w ≤ w := by
    have hu' := hW w hw'
    rw [one_mul,div_le_iff₀ hp] at hu'
    linarith only [hu',hp]
  have hv := (SlotEuler.upper (show 1 < w by omega)).1
  have hm' : w ≤ 2^left s m := le_trans
    (Nat.le_self_pow (by omega : 2*r+6 ≠ 0) w) (hz.trans hl)
  have ha' : 23040 * (D s m:ℝ) * (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w) := by
    have he' : (w:ℝ)^(2*r+5) * w ≤ 2^m := by
      rw [← pow_succ]; exact_mod_cast hz
    rw [← mul_assoc,← div_le_iff₀ hv]
    have hb := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (w:ℝ)^(2*r+5))) he') (by positivity : (0:ℝ) ≤ 23040 * D s m)
    unfold C at hb
    convert hb.trans ha using 1
    ring
  have hu' := SlotAnchor.bound hn hw hm' (show Even r from ⟨k,rfl⟩) hf hd hu hx ha'
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hu' (abs_nonneg e)).trans ?_
  have h : |e| * (7*δ) ≤ 1/64 := by linarith only [he,hd]
  linarith only [mul_le_mul_of_nonneg_right h hc.le]

end BPSW.SlotSingle
end

/- Adapted from BPSW.SlotCut in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BoxDyadic (bits)
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotCut

set_option maxHeartbeats 850000 in
def index (s m : ℕ) := Nat.sqrt (Nat.sqrt (bits s m))
set_option maxHeartbeats 850000 in
def W (s m : ℕ) := 2^index s m

variable {s : ℕ}

set_option maxHeartbeats 850000 in
theorem root (s m a : ℕ) : a ≤ index s m ↔ a^4 ≤ bits s m := by
  rw [index,Nat.le_sqrt,Nat.le_sqrt]
  ring_nf

set_option maxHeartbeats 850000 in
theorem lower (hs : 100 ≤ s) (a : ℕ) : ∀ᶠ m : ℕ in atTop, a ≤ W s m := by
  filter_upwards [eventually_ge_atTop (a^4)] with m hm
  have hs' : 0 < s := by omega
  have hh : a ≤ index s m := (root s m a).mpr
    (hm.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  exact hh.trans Nat.lt_two_pow_self.le

set_option maxHeartbeats 850000 in
theorem small (hs : 100 ≤ s) (L : ℕ) : ∀ᶠ m : ℕ in atTop, index s m * L ≤ m := by
  filter_upwards [eventually_ge_atTop ((K s*L+1)^4)] with m hm
  have hs' : 0 < s := by omega
  have ht : 0 < K s := by unfold K; positivity
  have hh : K s*L+1 ≤ index s m := (root s m _).mpr (hm.trans (Nat.le_mul_of_pos_left _ ht))
  have hl : 1 ≤ index s m := by omega
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = index s m * (K s*L) := by ring
    _ ≤ index s m * index s m := Nat.mul_le_mul_left _ (by omega)
    _ ≤ index s m ^ 4 := by
      rw [← sq]; exact Nat.pow_le_pow_right hl (by decide)
    _ ≤ _ := (root s m _).mp le_rfl

end BPSW.SlotCut
end

/- Adapted from BPSW.PageIndex in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PageIndex

set_option maxHeartbeats 650000 in
theorem realize {s : ℕ} (hs : 100 ≤ s) (m₀ v : ℕ) (hv : (24*s*s)*(m₀+1) ≤ v) :
    ∃ m : ℕ, m₀ ≤ m ∧ SlotCut.index s m = v := by
  let k := 24*s*s
  let m := v^4/k+1
  have hs₀ : 0 < s := by omega
  have hk : 0 < k := by dsimp [k]; positivity
  change k*(m₀+1) ≤ v at hv
  have hkv : k ≤ v := (Nat.le_mul_of_pos_right _ (Nat.succ_pos m₀)).trans hv
  have hv₀ : 0 < v := hk.trans_le hkv
  have hvpow : v ≤ v^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hv₀ (by decide : 1 ≤ 4))
  have hm₀ : m₀+1 ≤ v^4/k := (Nat.le_div_iff_mul_le hk).mpr
    (by simpa only [mul_comm (m₀+1) k] using hv.trans hvpow)
  have hlo : v^4 ≤ BoxDyadic.bits s m := by
    have hh := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (v^4/k))
    change v^4 < m*k at hh
    change v^4 ≤ k*m
    simpa only [mul_comm k m] using hh.le
  have hgap : v^4+v < (v+1)^4 := calc
    _ < v^4+(4*v^3+6*v^2+4*v+1) := Nat.add_lt_add_left (by omega) _
    _ = _ := by ring
  have hhi : BoxDyadic.bits s m < (v+1)^4 := calc
    _ = v^4/k*k+k := by
      change k*(v^4/k+1) = v^4/k*k+k
      ring
    _ ≤ v^4+k := Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
    _ ≤ v^4+v := Nat.add_le_add le_rfl hkv
    _ < _ := hgap
  refine ⟨m, by dsimp [m]; omega, le_antisymm ?_ ((SlotCut.root s m v).mpr hlo)⟩
  apply Nat.le_of_lt_succ
  exact lt_of_not_ge (fun h => (not_le_of_gt hhi) ((SlotCut.root s m (v+1)).mp h))

end BPSW.PageIndex
end

/- Adapted from BPSW.PageWidth in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter

namespace BPSW.PageWidth

set_option maxHeartbeats 850000 in
theorem scale {v : ℕ} (hv : 40000 ≤ v) :
    1/(v:ℝ)^2 ≤ SieveLandau.scale (2^(v+1)) := by
  have hvR : (40000:ℝ) ≤ v := by exact_mod_cast hv
  have hlog₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at hlog₁
  rw [SieveLandau.scale, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 20000*((v:ℝ)+1) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) hlog₁) (by norm_num)
    _ ≤ 20000*(2*(v:ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hvR]) (by norm_num)
    _ = 40000*(v:ℝ) := by ring
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hvR (Nat.cast_nonneg _)

set_option maxHeartbeats 850000 in
theorem eventual {s : ℕ} (hs : 100 ≤ s) :
    ∀ᶠ m : ℕ in atTop, (BoxDyadic.bits s m)^64 ≤ SlotCut.W s m := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (SieveDyadic.dominates (↑((2:ℕ)^256):ℝ) 256)
  filter_upwards [eventually_ge_atTop ((max 1 T)^4)] with m hm
  let v := SlotCut.index s m
  have hs₀ : 0 < s := by omega
  have hmb : m ≤ BoxDyadic.bits s m :=
    Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hv : max 1 T ≤ v := (SlotCut.root s m (max 1 T)).mpr (hm.trans hmb)
  have hv₁ : 1 ≤ v := (le_max_left _ _).trans hv
  have hpower : (2:ℕ)^256 * v^256 ≤ 2^v := by
    exact_mod_cast (hT v ((le_max_right _ _).trans hv))
  have hhi : BoxDyadic.bits s m < (v+1)^4 := by
    apply lt_of_not_ge
    intro hh
    have hg : v+1 ≤ v := (SlotCut.root s m (v+1)).mpr hh
    omega
  change (BoxDyadic.bits s m)^64 ≤ (2:ℕ)^v
  calc
    _ ≤ ((v+1)^4)^64 := Nat.pow_le_pow_left hhi.le _
    _ ≤ ((2*v)^4)^64 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _
    _ = (2:ℕ)^256*v^256 := by
      rw [← pow_mul]
      exact mul_pow _ _ _
    _ ≤ _ := hpower

end BPSW.PageWidth
end

/- Adapted from BPSW.PageRoot in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PageRoot

open Filter BPSW.SlotCut

set_option maxHeartbeats 850000 in
def Good (s m : ℕ) := ∀ i, ¬SievePage.Exceptional (W s m) (1/(index s m:ℝ)^2) i

set_option maxHeartbeats 850000 in
theorem frequent {s : ℕ} (hs : 100 ≤ s) :
    ∃ᶠ m : ℕ in atTop, Good s m := by
  rw [frequently_atTop]
  intro m₀
  obtain ⟨v,hv,hg⟩ := frequently_atTop.mp (PageAdjacent.frequent.and_eventually (eventually_ge_atTop 40000)) ((24*s*s)*(m₀+1))
  obtain ⟨m,hm,he⟩ := PageIndex.realize hs m₀ v hv
  refine ⟨m,hm,?_⟩
  unfold Good W
  rw [he]
  exact fun i hi => hg.1 i (PageAdjacent.enlarge le_rfl (PageWidth.scale hg.2) hi)

end BPSW.PageRoot
end

/- Adapted from BPSW.TwistReady in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistReady

open Filter BPSW.TwistPrice BPSW.TwistRange BPSW.SlotCut BPSW.BoxDyadic

set_option maxHeartbeats 850000 in
theorem eventual {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      2 ≤ b ∧ 2 ≤ Real.log b ∧ (radius D b)^2*b ≤ 1 ∧ 5*radius D b ≤ ε ∧
      Params (scale D b) (radius D b) (fee b) ((b:ℝ)^2) := by
  obtain ⟨η,hη,ha⟩ := SievePage.small
  let A := min η ε
  have hp : 0 < A := lt_min hη hε
  obtain ⟨n,hn⟩ := exists_nat_gt (25/A^2)
  filter_upwards [TwistBudget.eventual D hD,eventually_ge_atTop (n+2)] with b hb hn'
  obtain ⟨hl,hr⟩ := hb
  have ht : 2 ≤ b := by omega
  have hi : 25 < A^2*b := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (hn.trans_le (Nat.cast_le.mpr (by omega)))
  have hh := tiny hp hi (show (radius D b)^2*b ≤ 1 from hr)
  have he := hh.trans_le (min_le_left η ε)
  have ha' : 0 < scale D b := mul_pos (by norm_num) (size hD ht hl).1
  have hg := (size hD ht hl).2.1
  exact ⟨ht,hl,hr,hh.le.trans (min_le_right η ε),disk hD ht hl
    (ha _ ha' (by linarith)) (ha _ (by positivity) (by linarith))⟩

set_option maxHeartbeats 850000 in
theorem free {D s m : ℕ} (hD : 1 ≤ D) (hg : PageRoot.Good s m)
    (hb : 2 ≤ bits s m) (hl : 2 ≤ Real.log (bits s m))
    (hr : (radius D (bits s m))^2*(bits s m:ℝ) ≤ 1)
    (hw : (bits s m)^64 ≤ W s m) :
    TwistStrip.Free ((bits s m)^64) (scale D (bits s m)) := by
  let v := index s m
  have hv : 0 < v := (root s m 1).mpr (by norm_num; omega)
  have hv' : (v:ℝ)^4 ≤ bits s m := by exact_mod_cast ((root s m v).mp le_rfl)
  have hsq : (radius D (bits s m)*(v:ℝ)^2)^2 ≤ 1 := by
    rw [mul_pow,← pow_mul]
    exact (mul_le_mul_of_nonneg_left hv' (sq_nonneg _)).trans hr
  have he : 101*scale D (bits s m) ≤ 1/(v:ℝ)^2 := by
    refine (size hD hb hl).2.1.le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact le_of_sq_le_sq (by simpa using hsq) zero_le_one
  intro i hi
  exact hg i (PageAdjacent.enlarge hw he hi)

end BPSW.TwistReady
end

/- Adapted from BPSW.TwistBoth in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TwistBoth

open DirichletCharacter BPSW.SieveZero BPSW.TwistRange BPSW.TwistZero
open BPSW.TwistRegular BPSW.TwistStrip

variable {U : ℕ} {a R K M T ε η C : ℝ} {z : ℂ}

set_option maxHeartbeats 850000 in
def Local (η C : ℝ) : Prop := ∀ w : ℂ, ‖w-1‖ < η →
  G w ≠ 0 ∧ ‖logDeriv G w‖ ≤ C ∧ ‖Z w‖ ≤ C

set_option maxHeartbeats 850000 in
theorem zeta (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hf : Free U a) (hu : 1 ≤ U)
    (hl : Local η C) (hη : 5*R ≤ η)
    (hz : |z.re-1| ≤ 2*(a/2000)) (ht : |z.im| ≤ T) :
    G z ≠ 0 ∧ ‖logDeriv G z‖ ≤ max C (R⁻¹ + 8*K/(16*(a/2000))) ∧
      ‖Z z‖ ≤ max C (M + R⁻¹) := by
  by_cases h : 4*R ≤ |z.im|
  · have hh := TwistStrip.bound p g hr he hf hu
      (χ := (1 : DirichletCharacter ℂ 1)) (by exact conductor_one) hz ht (Or.inr h)
    rw [LFunction_modOne_eq] at hh
    have hu : R ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      rw [Complex.sub_im,Complex.one_im,sub_zero] at hi
      linarith only [hi,h,p.hr]
    have hn := norm_pos_iff.mp (p.hr.trans_le hu)
    have hne := sub_ne_zero.mp hn
    have hi : ‖(z-1)⁻¹‖ ≤ R⁻¹ := by
      rw [norm_inv,← one_div,← one_div R]
      exact one_div_le_one_div_of_le p.hr hu
    rw [G_apply hne,logDeriv_G hne hh.1,Z_apply hne]
    exact ⟨mul_ne_zero hn hh.1,le_max_of_le_right ((norm_add_le _ _).trans
      (add_le_add hi hh.2.2)),le_max_of_le_right ((norm_sub_le _ _).trans
      (add_le_add hh.2.1 hi))⟩
  have hh : ‖z-1‖ < η := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
    linarith only [hη,h,hz,p.gap,p.small.pos]
  obtain ⟨hn,h1,h2⟩ := hl z hh
  exact ⟨hn,le_max_of_le_left h1,le_max_of_le_left h2⟩

end BPSW.TwistBoth
end

/- Adapted from BPSW.TwistPole in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Topology
open Filter Metric DirichletCharacter

namespace BPSW.TwistPole

set_option maxHeartbeats 850000 in
private noncomputable abbrev G := LFunctionTrivChar₁ 1

set_option maxHeartbeats 850000 in
private theorem g_one : G 1 = 1 := by simp [G, LFunctionTrivChar₁]

set_option maxHeartbeats 850000 in
private theorem pole {z : ℂ} (hz : z ≠ 1) : G z = (z-1)*riemannZeta z := by
  unfold G LFunctionTrivChar₁
  rw [Function.update_of_ne hz, LFunctionTrivChar, LFunction_modOne_eq]

set_option maxHeartbeats 850000 in
theorem radius : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, 0 < ‖z-1‖ → ‖z-1‖ < ε →
    riemannZeta z ≠ 0 ∧ ‖(z-1)*logDeriv riemannZeta z + 1‖ ≤ 1/100 := by
  have hd : Differentiable ℂ G := differentiable_LFunctionTrivChar₁ 1
  have hc : ContinuousAt (logDeriv G) 1 :=
    (hd.contDiff.continuous_deriv le_rfl).continuousAt.div hd.continuous.continuousAt
      (by rw [g_one]; exact one_ne_zero)
  have hnz : ∀ᶠ z : ℂ in nhds 1, 0 < ‖G z‖ :=
    hd.continuous.continuousAt.norm.eventually (lt_mem_nhds (by
      change 0 < ‖G (1:ℂ)‖
      rw [g_one, norm_one]
      norm_num))
  have hs : ContinuousAt (fun z : ℂ => ‖(z-1)*logDeriv G z‖) 1 :=
    ((continuousAt_id.sub continuousAt_const).mul hc).norm
  have hs' : ∀ᶠ z : ℂ in nhds 1, ‖(z-1)*logDeriv G z‖ < 1/100 :=
    hs.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hnz.and hs')
  refine ⟨ε, hε, ?_⟩
  intro z hz hdist
  obtain ⟨hpos, hsmall⟩ := hb z (by simpa only [mem_ball, dist_eq_norm] using hdist)
  have hzne : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hz)
  have hn : riemannZeta z ≠ 0 := by
    intro h0
    exact (norm_pos_iff.mp hpos) (by rw [pole hzne, h0, mul_zero])
  have he : logDeriv G z = logDeriv riemannZeta z + (z-1)⁻¹ := by
    rw [logDeriv_apply, logDeriv_apply, pole hzne,
      deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hzne, LFunctionTrivChar, LFunction_modOne_eq]
    field_simp [sub_ne_zero.mpr hzne, hn]
  have hid : (z-1)*logDeriv G z = (z-1)*logDeriv riemannZeta z + 1 := by
    rw [he, mul_add, mul_inv_cancel₀ (sub_ne_zero.mpr hzne)]
  exact ⟨hn, hid ▸ hsmall.le⟩

end BPSW.TwistPole
end

/- Adapted from BPSW.TerminalAxis in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.TerminalAxis

set_option maxHeartbeats 650000 in
private theorem denom {R : ℕ} (p : ℕ) (hR : 0 < R) (x : ℝ) :
    let d := max ((↑(4*p+1:ℕ):ℝ)/R) x
    0 < d ∧ 1 ≤ (R:ℝ)*d := by
  dsimp only
  have hp : (1 : ℝ) ≤ (↑(4*p+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd : (↑(4*p+1:ℕ):ℝ)/R ≤ max ((↑(4*p+1:ℕ):ℝ)/R) x := le_max_left _ _
  refine ⟨(div_pos (zero_lt_one.trans_le hp) hR').trans_le hd, ?_⟩
  simpa only [mul_comm] using hp.trans ((div_le_iff₀ hR').mp hd)

set_option maxHeartbeats 650000 in
private theorem cut_bound (p R : ℕ) (x : ℝ) :
    0 ≤ MassRamp.cut p R x ∧ MassRamp.cut p R x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

set_option maxHeartbeats 650000 in
theorem bound {R : ℕ} (p : ℕ) (hR : 0 < R) (x : ℝ) :
    0 ≤ SlotWeight.axis p R x ∧ SlotWeight.axis p R x ≤ R := by
  obtain ⟨hpos, hscale⟩ := denom p hR x
  exact ⟨div_nonneg (cut_bound p R x).1 hpos.le,
    (div_le_iff₀ hpos).mpr ((cut_bound p R x).2.trans hscale)⟩

set_option maxHeartbeats 650000 in
private theorem cut_lip (p R : ℕ) (x y : ℝ) :
    |MassRamp.cut p R x - MassRamp.cut p R y| ≤ ((R:ℝ)/2) * |x-y| := by
  let z (t : ℝ) := ((R:ℝ)*t - (↑(4*p+1:ℕ):ℝ))/2
  have he : z x - z y = ((R:ℝ)/2)*(x-y) := by dsimp [z]; ring
  change |min 1 (max 0 (z x)) - min 1 (max 0 (z y))| ≤ _
  calc
    _ ≤ |max 0 (z x) - max 0 (z y)| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 (z x) - max 0 (z y)))] using
        abs_min_sub_min_le_max 1 (max 0 (z x)) 1 (max 0 (z y))
    _ ≤ |z x - z y| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (z x - z y))] using
        abs_max_sub_max_le_max 0 (z x) 0 (z y)
    _ = _ := by rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)/2)]

set_option maxHeartbeats 650000 in
theorem lip {R : ℕ} (p : ℕ) (hR : 0 < R) (x y : ℝ) :
    |SlotWeight.axis p R x - SlotWeight.axis p R y| ≤ (2*(R:ℝ)^2) * |x-y| := by
  let c := MassRamp.cut p R
  let d (t : ℝ) := max ((↑(4*p+1:ℕ):ℝ)/R) t
  have hx : 0 < d x := (denom p hR x).1
  have hy : 0 < d y := (denom p hR y).1
  have hn : 0 ≤ 1/(d x*d y) := div_nonneg zero_le_one (mul_nonneg hx.le hy.le)
  have hr (t : ℝ) : 1 / d t ≤ (R:ℝ) :=
    (div_le_iff₀ (denom p hR t).1).mpr (denom p hR t).2
  have hInv : 1/(d x*d y) ≤ (R:ℝ)^2 := calc
    _ = (1/d x)*(1/d y) := by rw [div_mul_div_comm, one_mul]
    _ ≤ (R:ℝ)*(R:ℝ) := mul_le_mul (hr x) (hr y) (div_nonneg zero_le_one hy.le) (Nat.cast_nonneg _)
    _ = _ := by rw [pow_two]
  have hD : |d y - d x| ≤ |x-y| := calc
    _ ≤ |y-x| := by
      unfold d
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (y - x))] using
        abs_max_sub_max_le_max ((↑(4*p+1:ℕ):ℝ)/R) y ((↑(4*p+1:ℕ):ℝ)/R) x
    _ = _ := abs_sub_comm y x
  have hFirst : |(c x-c y)*(1/d x)| ≤ (((R:ℝ)/2)*|x-y|)*(R:ℝ) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hx.le)]
    exact mul_le_mul (cut_lip p R x y) (hr x) (div_nonneg zero_le_one hx.le) (by positivity)
  have hSecond : |c y*((d y-d x)*(1/(d x*d y)))| ≤ |x-y| * (R:ℝ)^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (cut_bound p R y).1, abs_of_nonneg hn]
    have hmul := mul_le_mul hD hInv hn (abs_nonneg (x-y))
    calc
      _ ≤ 1 * (|x-y| * (R:ℝ)^2) :=
        mul_le_mul (cut_bound p R y).2 hmul (mul_nonneg (abs_nonneg _) hn) zero_le_one
      _ = _ := one_mul _
  have he : c x/d x-c y/d y = (c x-c y)*(1/d x)+c y*((d y-d x)*(1/(d x*d y))) := by
    field_simp [hx.ne', hy.ne']
    ring
  change |c x/d x-c y/d y| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hFirst hSecond).trans ?_)
  nlinarith only [mul_nonneg (sq_nonneg (R:ℝ)) (abs_nonneg (x-y))]

end BPSW.TerminalAxis
end

/- Adapted from BPSW.TerminalPrefix in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TerminalPrefix

set_option maxHeartbeats 650000 in
noncomputable def prefixValue (m : ℕ) (l : List ℕ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, Real.log (SlotIndex.entry i l)/Real.log m

set_option maxHeartbeats 650000 in
noncomputable def D (m t j : ℕ) (l a : List ℕ) :=
  ∑ k ∈ Finset.range (j-1), |prefixValue m l (k+1) - prefixValue t a (k+1)|

set_option maxHeartbeats 650000 in
private theorem prefix_cons (m q k : ℕ) (l : List ℕ) :
    prefixValue m (q :: l) (k+1) = Real.log q/Real.log m + prefixValue m l k := by
  rw [prefixValue, Finset.sum_range_succ', add_comm]
  rfl

set_option maxHeartbeats 650000 in
theorem prefix_merge {m i k : ℕ} {l : List ℕ} (hi : i+1 < l.length)
    (h : ∀ q ∈ l, 0 < q) :
    prefixValue m (SlotIndex.merge i l) k = prefixValue m l (if k ≤ i then k else k+1) := by
  induction i generalizing l k with
  | zero =>
    match l with
    | [] => simp at hi
    | [_] => simp at hi
    | q :: r :: l =>
      cases k with
      | zero => simp [prefixValue]
      | succ k =>
        have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (h q (by simp)).ne'
        have hr : (r:ℝ) ≠ 0 := by exact_mod_cast (h r (by simp)).ne'
        rw [if_neg (by omega : ¬ k.succ ≤ 0), SlotIndex.merge, prefix_cons,
          prefix_cons, prefix_cons, Nat.cast_mul, Real.log_mul hq hr]
        ring
  | succ i ih =>
    cases k with
    | zero => simp [prefixValue]
    | succ k =>
      cases l with
      | nil => simp at hi
      | cons q l =>
        have hi' : i+1 < l.length := by simp only [List.length_cons] at hi; omega
        have hrec := ih (k := k) hi' (fun r hr => h r (List.mem_cons_of_mem q hr))
        rw [SlotIndex.merge, prefix_cons, hrec]
        by_cases hk : k ≤ i
        · rw [if_pos hk, if_pos (by omega : k.succ ≤ i.succ), prefix_cons]
        · rw [if_neg hk, if_neg (by omega : ¬ k.succ ≤ i.succ), prefix_cons]

set_option maxHeartbeats 650000 in
private def skip (i k : ℕ) : ℕ := if k < i then k else k+1

set_option maxHeartbeats 650000 in
private theorem sum_skip {j i : ℕ} (hi : i < j) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range (j-1), F (skip i k)) =
      ∑ k ∈ (Finset.range j).erase i, F k := by
  refine Finset.sum_bij' (fun k _ => skip i k) (fun k _ => if k < i then k else k-1)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_range.mpr ?_⟩ <;> unfold skip <;> split <;> omega
  · intro k hk
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hk
    have hh := Finset.mem_range.mp hr
    apply Finset.mem_range.mpr
    split <;> omega
  · intro k _
    unfold skip
    split_ifs <;> omega
  · intro k hk
    have hn := (Finset.mem_erase.mp hk).1
    unfold skip
    split_ifs <;> omega

set_option maxHeartbeats 650000 in
theorem sum_merge {m t j : ℕ} {l a : List ℕ} (_hj : 1 ≤ j) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m (j+1)) (ha : a ∈ SlotRows.rows t (j+1)) :
    (∑ i ∈ Finset.range j, D m t j (SlotIndex.merge i l) (SlotIndex.merge i a)) =
      ((j:ℝ)-1)*D m t (j+1) l a := by
  have hm' : 0 < m := (by decide : 0 < 1).trans hm
  have ht' : 0 < t := (by decide : 0 < 1).trans ht
  have hll := ((SlotRows.mem hm').mp hl).1
  have hal := ((SlotRows.mem ht').mp ha).1
  let F (k : ℕ) := |prefixValue m l (k+1) - prefixValue t a (k+1)|
  have hrow (i : ℕ) (hi : i ∈ Finset.range j) :
      D m t j (SlotIndex.merge i l) (SlotIndex.merge i a) =
        ∑ k ∈ (Finset.range j).erase i, F k := by
    have hi' := Finset.mem_range.mp hi
    have hml (k : ℕ) := prefix_merge (m := m) (k := k) (by omega : i+1 < l.length) (SlotRows.positive hm' hl)
    have hma (k : ℕ) := prefix_merge (m := t) (k := k) (by omega : i+1 < a.length) (SlotRows.positive ht' ha)
    calc
      _ = ∑ k ∈ Finset.range (j-1), F (skip i k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hml, hma]
        by_cases hk : k < i
        · simp only [skip, if_pos hk, F, if_pos (by omega : k+1 ≤ i)]
        · simp only [skip, if_neg hk, F, if_neg (by omega : ¬ k+1 ≤ i)]
      _ = _ := sum_skip hi' F
  have herase (i : ℕ) (hi : i ∈ Finset.range j) :
      (∑ k ∈ (Finset.range j).erase i, F k) = (∑ k ∈ Finset.range j, F k) - F i :=
    (eq_sub_iff_add_eq).mpr (Finset.sum_erase_add _ _ hi)
  have he : D m t (j+1) l a = ∑ k ∈ Finset.range j, F k := by
    simp only [D, Nat.add_sub_cancel, F]
  rw [Finset.sum_congr rfl hrow, Finset.sum_congr rfl herase, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_range, he]
  ring

end BPSW.TerminalPrefix
end

/- Adapted from BPSW.TerminalLists in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalLists

open BPSW.TerminalProduct

set_option maxHeartbeats 850000 in
theorem rows_zero (m : ℕ) (hm : 1 ≤ m) :
    rows m 0 = if m = 1 then {[]} else ∅ := by
  ext l
  rw [mem hm]
  cases l <;> split <;> simp_all [eq_comm]

set_option maxHeartbeats 850000 in
theorem total (f : Weight) {x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    (∑ t ∈ Finset.Icc 1 x, ∑ l ∈ rows t j, (l.map f).prod) = H f j x := by
  induction j generalizing x with
  | zero =>
    rw [H,Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hx⟩)]
    · simp [rows_zero 1 le_rfl]
    intro t ht hn
    simp [rows_zero t (Finset.mem_Icc.mp ht).1,hn]
  | succ j ih =>
    rw [TerminalRows.cons,H]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hq
    have hh := (Nat.le_div_iff_mul_le hl).mpr (show 1*q ≤ x by simpa using hu)
    rw [← ih hh]
    simp only [List.map_cons,List.prod_cons,Finset.mul_sum]

set_option maxHeartbeats 850000 in
private theorem divide (l : List ℕ) (f : Weight) :
    (l.map (fun q => f q/q)).prod = (l.map f).prod / l.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.prod_cons,ih,div_mul_div_comm,Nat.cast_mul]

set_option maxHeartbeats 850000 in
theorem weighted (w : ℕ) {x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    (j.factorial:ℝ) * (∑ t ∈ Finset.Icc 1 x, ∑ l ∈ rows t j, (l.map (P w)).prod / (t:ℝ)) ≤
      (Real.log x + 6*j)^j := by
  let f : Weight := fun q => P w q / q
  refine le_trans (le_of_eq ?_) (TerminalProduct.upper (f := f)
    (fun q => div_nonneg (SlotDivisors.nonneg _ _) (Nat.cast_nonneg _))
    (fun _ h => TerminalHarmonic.upper w h) hx j)
  rw [← total f hx]
  congr 1
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun l hl => ?_
  unfold f
  rw [divide,((mem (Finset.mem_Icc.mp ht).1).mp hl).2]

end BPSW.TerminalLists
end

/- Adapted from BPSW.TerminalTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalTail

variable {x y : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def clipped (w y : ℕ) (l : List ℕ) :=
  if l.tail.prod ≤ y then (l.map (P w)).prod else 0

set_option maxHeartbeats 850000 in
theorem prod_pos (w : ℕ) (l : List ℕ) : 0 ≤ (l.map (P w)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => exact mul_nonneg (SlotDivisors.nonneg _ _) ih

set_option maxHeartbeats 850000 in
theorem restricted (w j : ℕ) (hy : 1 ≤ y) (hx : y ≤ x) :
    (j.factorial:ℝ) * (∑ m ∈ Finset.Icc 1 x, ∑ l ∈ rows m (j+1), clipped w y l) ≤
      6 * x * (Real.log y + 6*j)^j := by
  have hh (t : ℕ) (ht : t ∈ Finset.Icc 1 x) :
      (∑ q ∈ Finset.Icc 1 (x/t), ∑ l ∈ rows t j, clipped w y (q::l)) ≤
        if t ≤ y then 6 * x * (∑ l ∈ rows t j, (l.map (P w)).prod / (t:ℝ)) else 0 := by
    have hl := (Finset.mem_Icc.mp ht).1
    rw [Finset.sum_comm]
    split
    · next hu =>
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hh => ?_
      have he := ((mem hl).mp hh).2
      simp only [clipped,List.tail_cons,he,if_pos hu,List.map_cons,List.prod_cons,
        ← Finset.sum_mul]
      have ht' : (↑(x/t:ℕ):ℝ) ≤ x / (t:ℝ) := Nat.cast_div_le
      exact (mul_le_mul_of_nonneg_right ((TerminalHarmonic.raw w _).trans
        (mul_le_mul_of_nonneg_left ht' (by norm_num))) (prod_pos _ _)).trans_eq (by ring)
    · next hu =>
      exact le_of_eq (Finset.sum_eq_zero fun l hh => Finset.sum_eq_zero fun q _ => by
        simp only [clipped,List.tail_cons,((mem hl).mp hh).2,if_neg hu])
  rw [TerminalRows.cons,TerminalRows.flip]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hh) (Nat.cast_nonneg _)).trans ?_
  have he : (Finset.Icc 1 x).filter (fun t => t ≤ y) = Finset.Icc 1 y := by
    ext t; simp only [Finset.mem_filter,Finset.mem_Icc]; omega
  rw [← Finset.sum_filter,he,← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (TerminalLists.weighted w hy j) (by positivity)

end BPSW.TerminalTail
end

/- Adapted from BPSW.TerminalMean in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MassBox BPSW.SlotTelescoping
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalMean

set_option maxHeartbeats 850000 in
abbrev Func := ℕ → List ℕ → ℝ

set_option maxHeartbeats 850000 in
noncomputable def μ (N w n : ℕ) (f : Func) :=
  scale N * ∑ m ∈ Finset.Ioc N (2*N), T (P w) m n (f m)

variable {N w n : ℕ} {f g : Func}

set_option maxHeartbeats 850000 in
theorem mono (hn : 2 ≤ N)
    (h : ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m n, f m l ≤ g m l) :
    μ N w n f ≤ μ N w n g := by
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) hs
  have he := (Finset.mem_Ioc.mp hm).1
  have hl := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : (1:ℝ) < m)
  have ht : 0 ≤ SlotTelescoping.norm m n := by unfold SlotTelescoping.norm; positivity
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l hh =>
    mul_le_mul_of_nonneg_left (h m hm l hh) (TerminalTail.prod_pos _ _)) ht

set_option maxHeartbeats 850000 in
theorem congr (h : ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m n, f m l = g m l) :
    μ N w n f = μ N w n g := by
  unfold μ T pureSum
  exact congrArg (scale N * ·) (Finset.sum_congr rfl fun m hm =>
    congrArg (· * SlotTelescoping.norm m n) (Finset.sum_congr rfl fun l hl => by rw [h m hm l hl]))

set_option maxHeartbeats 850000 in
theorem add (N w n : ℕ) (f g : Func) :
    μ N w n (fun m l => f m l + g m l) = μ N w n f + μ N w n g := by
  simp only [μ,T,pureSum,mul_add,Finset.sum_add_distrib,add_mul]

set_option maxHeartbeats 850000 in
theorem mul (N w n : ℕ) (a : ℝ) (f : Func) :
    μ N w n (fun m l => a * f m l) = a * μ N w n f := by
  rw [μ,μ,mul_left_comm a,Finset.mul_sum _ _ a]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T,T,← mul_assoc,pureSum,pureSum,Finset.mul_sum]
  exact congrArg (· * SlotTelescoping.norm i n) (Finset.sum_congr rfl fun l _ =>
    mul_left_comm _ a _)

set_option maxHeartbeats 850000 in
theorem sum {α : Type*} (N w n : ℕ) (s : Finset α) (h : α → Func) :
    μ N w n (fun m l => ∑ i ∈ s, h i m l) = ∑ i ∈ s, μ N w n (h i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ,T,pureSum]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [add,ih]

set_option maxHeartbeats 850000 in
theorem swap {i j : ℕ} (hi : i < n) (hj : j < n) (f : Func) :
    μ N w n (fun m l => f m (TerminalSwap.swap i j l)) = μ N w n f := by
  unfold μ T pureSum
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hp := (Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp hm).1
  rw [TerminalSwap.sum_eq hp hi hj (P w) (f m)]

end BPSW.TerminalMean
end

/- Adapted from BPSW.TerminalClip in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalClip

open BPSW.TerminalMean BPSW.TerminalTail BPSW.MassBox BPSW.SlotTelescoping

variable {N y : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def test (y : ℕ) : Func := fun _ l => if l.tail.prod ≤ y then 1 else 0

set_option maxHeartbeats 850000 in
theorem upper (w j : ℕ) (hn : 2 ≤ N) (hy : 1 ≤ y) (hx : y ≤ 2*N) :
    μ N w (j+1) (test y) ≤ 12 * (Real.log (↑(2*N:ℕ):ℝ) / Real.log N) *
      ((Real.log y + 6*j) / Real.log N)^j := by
  let S := Finset.Ioc N (2*N)
  let A (m : ℕ) := ∑ l ∈ rows m (j+1), clipped w y l
  have hp (m : ℕ) : 0 ≤ A m := Finset.sum_nonneg fun l _ => by
    unfold clipped
    split
    · exact prod_pos w l
    exact le_rfl
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) hN.le
  have hu (m : ℕ) (hm : m ∈ S) :
      T (P w) m (j+1) (test y m) ≤ A m * ((j.factorial:ℝ) / Real.log N^(j+1)) := by
    have hh := hl.trans_le (Real.log_le_log hN (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).1.le))
    have he : pureSum (P w) m (j+1) (test y m) = A m := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [clipped,test]
    rw [T,he,SlotTelescoping.norm,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ hl.le
        (Real.log_le_log hN (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).1.le)) _)) (hp m)
  have hsub : S ⊆ Finset.Icc 1 (2*N) :=
    fun m h => Finset.mem_Icc.mpr ⟨(Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp h).1,
      (Finset.mem_Ioc.mp h).2⟩
  have hh := Finset.sum_le_sum hu
  rw [← Finset.sum_mul] at hh
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := A) (fun m _ _ => hp m)
  have h2 := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) j.factorial)).trans
    (restricted w j hy hx)
  refine (mul_le_mul_of_nonneg_left hh hs).trans ?_
  rw [← mul_div_assoc,mul_comm _ (j.factorial:ℝ)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) hs).trans_eq ?_
  rw [scale]
  push_cast
  rw [div_pow,pow_succ]
  field_simp
  ring

end BPSW.TerminalClip
end

/- Adapted from BPSW.TerminalLimit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalLimit

open BPSW.TerminalMean BPSW.TerminalClip

set_option maxHeartbeats 850000 in
private theorem ratio (a c : ℝ) :
    Tendsto (fun N : ℕ => (a * Real.log (↑(2*N:ℕ):ℝ) + c)/Real.log N) atTop (nhds a) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh : Tendsto (fun N : ℕ => a + (a*Real.log 2+c)*(Real.log N)⁻¹) atTop (nhds a) := by
    simpa only [Pi.inv_apply,Function.comp_def,mul_zero,add_zero] using
      ((ht.inv_tendsto_atTop).const_mul (a*Real.log 2+c)).const_add a
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hn
  have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)]
  field_simp
  ring

set_option maxHeartbeats 850000 in
theorem uniform (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ w y : ℕ, 1 ≤ y → y ≤ 2*N →
      Real.log y ≤ a*Real.log (↑(2*N:ℕ):ℝ) →
      μ N w (j+1) (test y) ≤ 24*a^j := by
  have ht := ((ratio 1 0).const_mul 12).mul ((ratio a (6*j)).pow j)
  simp only [one_mul,add_zero,mul_one] at ht
  have hh : 12*a^j < 24*a^j := by linarith only [show 0 < a^j by positivity]
  filter_upwards [eventually_ge_atTop 2,ht.eventually (gt_mem_nhds hh)] with N hn he
  intro w y hy hx hl
  have hp := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hu := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega) : 1 ≤ (↑(2*N:ℕ):ℝ))
  refine (upper w j hn hy hx).trans (le_trans ?_ (le_of_lt he))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg
    (add_nonneg (Real.log_nonneg (by exact_mod_cast hy)) (by positivity)) hp.le)
    (div_le_div_of_nonneg_right (add_le_add hl le_rfl) hp.le) j) (by positivity)

end BPSW.TerminalLimit
end

/- Adapted from BPSW.TerminalTheta in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalTheta

set_option maxHeartbeats 850000 in
noncomputable def θ (i : ℕ) : Func := fun m l => Real.log (entry i l)/Real.log m
set_option maxHeartbeats 850000 in
noncomputable def event (δ : ℝ) (i : ℕ) : Func := fun m l => if δ ≤ θ i m l then 1 else 0

variable {m n i N : ℕ} {l : List ℕ} {δ : ℝ}

set_option maxHeartbeats 850000 in
theorem range (hm : 1 < m) (hl : l ∈ rows m n) (hi : i < n) :
    0 ≤ θ i m l ∧ θ i m l ≤ 1 := by
  have hp := SlotDivisors.member (show 0 < m by omega) hl hi
  have hh := Nat.pos_of_mem_divisors hp
  have hu := Nat.le_of_dvd (show 0 < m by omega) (Nat.mem_divisors.mp hp).1
  have he := Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))
  exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ entry i l from hh))) he.le,
    (div_le_one he).mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu))⟩

set_option maxHeartbeats 850000 in
theorem total (hm : 1 < m) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, θ i m l = 1 := by
  unfold θ
  rw [← Finset.sum_div,SlotAxis.log_sum (by omega : 0 < m) hl,
    div_self (Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))).ne']

set_option maxHeartbeats 850000 in
theorem major (hn : 2 ≤ N) (hu : δ < 1) (j : ℕ) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ 2*N ∧ Real.log y ≤ (1-δ)*Real.log (↑(2*N:ℕ):ℝ) ∧
      ∀ m ∈ Finset.Ioc N (2*N), ∀ l ∈ rows m (j+1), event δ 0 m l ≤ test y m l := by
  let A := (1-δ)*Real.log (↑(2*N:ℕ):ℝ)
  let S := (Finset.Icc 1 (2*N)).filter fun (a : ℕ) => Real.log a ≤ A
  have he : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,?_⟩
    rw [Nat.cast_one,Real.log_one]
    exact mul_nonneg (sub_nonneg.mpr hu.le)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega)))
  let y := S.max' ⟨1,he⟩
  obtain ⟨hy,ha⟩ := Finset.mem_filter.mp (show y ∈ S from S.max'_mem _)
  refine ⟨y,(Finset.mem_Icc.mp hy).1,(Finset.mem_Icc.mp hy).2,ha,?_⟩
  intro m hm l hl
  obtain ⟨h0,h1⟩ := Finset.mem_Ioc.mp hm
  have hh : 1 < m := by omega
  by_cases h : δ ≤ θ 0 m l
  · have hb : l.tail.prod ∈ S := by
      obtain ⟨h3,h4⟩ := (mem (by omega : 0 < m)).mp hl
      cases l with
      | nil => simp at h3
      | cons q l =>
        rw [List.prod_cons] at h4
        have hmul : 0 < q*l.prod := by omega
        have hq := Nat.pos_of_mul_pos_right hmul
        have ht := Nat.pos_of_mul_pos_left hmul
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht,
          (Nat.le_mul_of_pos_left _ hq).trans (h4.le.trans h1)⟩,?_⟩
        have hm' := Real.log_pos (by exact_mod_cast hh : 1 < (m:ℝ))
        change δ ≤ Real.log q/Real.log m at h
        have hdiv := (le_div_iff₀ hm').mp h
        have hlog : Real.log m = Real.log q + Real.log l.prod := by
          rw [← h4,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
        exact le_trans (show Real.log l.prod ≤ (1-δ)*Real.log m by linarith only [hdiv,hlog])
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
            (Nat.cast_le.mpr h1)) (sub_nonneg.mpr hu.le))
    rw [event,if_pos h,test,if_pos (Finset.le_max' _ _ hb)]
  · rw [event,if_neg h,test]; split <;> norm_num

end BPSW.TerminalTheta
end

/- Adapted from BPSW.TerminalDifference in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.TerminalTheta BPSW.TerminalPrefix

namespace BPSW.TerminalDifference

variable {m t j : ℕ} {l a : List ℕ}

set_option maxHeartbeats 650000 in
theorem prefix_bound {k : ℕ} (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m j) (ha : a ∈ SlotRows.rows t j) (hk : k ≤ j) :
    |prefixValue m l k - prefixValue t a k| ≤ D m t j l a := by
  have hD : 0 ≤ D m t j l a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hk0 : k = 0
  · simpa only [hk0, prefixValue, Finset.range_zero, Finset.sum_empty, sub_self, abs_zero] using hD
  by_cases hkj : k = j
  · have hl' : prefixValue m l j = 1 := total hm hl
    have ha' : prefixValue t a j = 1 := total ht ha
    simpa only [hkj, hl', ha', sub_self, abs_zero] using hD
  have hmem : k-1 ∈ Finset.range (j-1) := Finset.mem_range.mpr (by omega)
  have he : k-1+1 = k := by omega
  have hs := Finset.single_le_sum
    (f := fun i => |prefixValue m l (i+1) - prefixValue t a (i+1)|)
    (fun _ _ => abs_nonneg _) hmem
  simpa only [he, D] using hs

set_option maxHeartbeats 650000 in
theorem bound {i : ℕ} (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m j) (ha : a ∈ SlotRows.rows t j) (hi : i < j) :
    |θ i m l - θ i t a| ≤ 2*D m t j l a := by
  let d (k : ℕ) := prefixValue m l k - prefixValue t a k
  have h : θ i m l - θ i t a = d (i+1) - d i := by
    simp only [d, prefixValue, Finset.sum_range_succ, θ]
    ring
  have hp (k : ℕ) (hk : k ≤ j) : |d k| ≤ D m t j l a := prefix_bound hm ht hl ha hk
  rw [h, sub_eq_add_neg]
  calc
    _ ≤ |d (i+1)| + |-d i| := abs_add_le _ _
    _ = |d (i+1)| + |d i| := by rw [abs_neg]
    _ ≤ D m t j l a + D m t j l a := add_le_add (hp _ hi) (hp _ hi.le)
    _ = _ := by rw [two_mul]

end BPSW.TerminalDifference
end

/- Adapted from BPSW.TerminalVanish in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TerminalVanish

set_option maxHeartbeats 650000 in
private theorem axis_zero {R : ℕ} (p : ℕ) (hR : 0 < R) {x : ℝ} (hx : x ≤ 1/(R:ℝ)) :
    SlotWeight.axis p R x = 0 := by
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have he : (R:ℝ)*x ≤ (↑(4*p+1:ℕ):ℝ) := calc
    _ ≤ (R:ℝ)*(1/(R:ℝ)) := mul_le_mul_of_nonneg_left hx hR'.le
    _ = 1 := mul_div_cancel₀ _ hR'.ne'
    _ ≤ _ := by exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hc : MassRamp.cut p R x = 0 := by
    unfold MassRamp.cut
    rw [max_eq_left (by linarith only [he]), min_eq_right zero_le_one]
  rw [SlotWeight.axis, hc, zero_div]

set_option maxHeartbeats 650000 in
theorem vanish {p R m j : ℕ} {l : List ℕ} (hRj : R ≤ j) (hm : 1 < m) (hR : 0 < R)
    (hl : l ∈ SlotRows.rows m j) : SlotValue.tests p R m j l = 0 := by
  have hj : 0 < j := hR.trans_le hRj
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hindex : ∃ i < j, TerminalTheta.θ i m l ≤ 1/(R:ℝ) := by
    by_contra! h
    have hs : (∑ _i ∈ Finset.range j, 1/(R:ℝ)) < ∑ i ∈ Finset.range j, TerminalTheta.θ i m l :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hj⟩
        (fun i hi => h i (Finset.mem_range.mp hi))
    rw [TerminalTheta.total hm hl, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
      mul_one_div] at hs
    have hle : (1:ℝ) ≤ (j:ℝ)/(R:ℝ) := (le_div_iff₀ hR').mpr (by
      simpa only [one_mul] using (Nat.cast_le.mpr hRj : (R:ℝ) ≤ j))
    exact (not_lt_of_ge hle) hs
  obtain ⟨i, hi, hθ⟩ := hindex
  have hlen := ((SlotRows.mem (by omega : 0 < m)).mp hl).1
  have hip : i < l.length := hi.trans_eq hlen.symm
  have hq : SlotIndex.entry i l ∈ l := by
    rw [SlotIndex.entry, List.getElem?_eq_getElem hip, Option.getD_some]
    exact List.getElem_mem hip
  have hz : (l.map (fun (q : ℕ) => SlotWeight.axis p R (Real.log q / Real.log m))).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨SlotIndex.entry i l, hq, axis_zero p hR hθ⟩)
  rw [SlotValue.tests, SlotWeight.g, hz, zero_div]

end BPSW.TerminalVanish
end

