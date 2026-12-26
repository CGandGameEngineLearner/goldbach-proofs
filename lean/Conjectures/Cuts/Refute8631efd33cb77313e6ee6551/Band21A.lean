import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band20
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


/- Upstream section TwistBudget. -/
section
open Filter

namespace FiveCycle.TwistBudget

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

end FiveCycle.TwistBudget
end

/- Upstream section TwistInverse. -/
section
open scoped  ArithmeticFunction.Moebius
open LSeries DirichletCharacter

namespace FiveCycle.TwistInverse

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

end FiveCycle.TwistInverse
end

/- Upstream section TwistDisk. -/
section
open Metric

namespace FiveCycle.TwistDisk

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

end FiveCycle.TwistDisk
end

/- Upstream section TwistRange. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistRange

open DirichletCharacter FiveCycle.SieveZero FiveCycle.SievePage Metric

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

end FiveCycle.TwistRange
end

/- Upstream section TwistPrice. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistPrice

open FiveCycle.TwistRange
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

end FiveCycle.TwistPrice
end

/- Upstream section WideLate. -/
section
open Filter

namespace FiveCycle.WideLate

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

end FiveCycle.WideLate
end

/- Upstream section WideFee. -/
section
open FiveCycle.WideLate FiveCycle.TwistPrice

namespace FiveCycle.WideFee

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

end FiveCycle.WideFee
end

/- Upstream section WideCutoff. -/
section
namespace FiveCycle.WideCutoff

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

end FiveCycle.WideCutoff
end

/- Upstream section WideShort. -/
section
open scoped BigOperators Classical

namespace FiveCycle.WideShort

open FiveCycle.WideDiff FiveCycle.BalanceWave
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

end FiveCycle.WideShort
end

/- Upstream section WideDyad. -/
section
open scoped BigOperators Classical

namespace FiveCycle.WideDyad

open FiveCycle.WideDiff FiveCycle.WideStep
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

end FiveCycle.WideDyad
end

/- Upstream section WideLimit. -/
section
open scoped BigOperators Classical

namespace FiveCycle.WideLimit

open FiveCycle.WideDyad FiveCycle.WideDiff Filter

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

end FiveCycle.WideLimit
end

/- Upstream section TwistThree. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistThree

open DirichletCharacter FiveCycle.SieveZero FiveCycle.TwistSeries FiveCycle.TwistDisk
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

end FiveCycle.TwistThree
end

/- Upstream section TwistNear. -/
section
namespace FiveCycle.TwistNear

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

end FiveCycle.TwistNear
end

/- Upstream section TwistZero. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistZero

open DirichletCharacter FiveCycle.SieveZero FiveCycle.TwistDisk FiveCycle.TwistRange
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

end FiveCycle.TwistZero
end

/- Upstream section TwistRegular. -/
section
open scoped Topology
open Filter Metric DirichletCharacter

namespace FiveCycle.TwistRegular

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

end FiveCycle.TwistRegular
end

/- Upstream section WideIdent. -/
section
open scoped BigOperators Classical

namespace FiveCycle.WideIdent

open FiveCycle.WideDiff FiveCycle.WideStep FiveCycle.WideLimit FiveCycle.TwistRegular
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

end FiveCycle.WideIdent
end

/- Upstream section WideTail. -/
section
open scoped BigOperators Classical

namespace FiveCycle.WideTail

open FiveCycle.WideDiff FiveCycle.WideDyad FiveCycle.WideLimit DirichletCharacter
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

end FiveCycle.WideTail
end

/- Upstream section TwistInterior. -/
section
open Metric

namespace FiveCycle.TwistInterior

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

end FiveCycle.TwistInterior
end

/- Upstream section TwistBand. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistBand

open DirichletCharacter FiveCycle.SieveZero FiveCycle.TwistDisk FiveCycle.TwistRange FiveCycle.TwistZero Metric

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

end FiveCycle.TwistBand
end
