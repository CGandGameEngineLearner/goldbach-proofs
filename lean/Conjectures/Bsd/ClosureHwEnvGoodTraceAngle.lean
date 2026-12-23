import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Goldbach.Bsd386Hasse

/-
At a good prime the Frobenius trace `t` satisfies `t ^ 2 ≤ 4 p`, by the verified Manin
argument in `Conjectures.Goldbach.Bsd386Hasse` (adapted there from atlas-lean,
Apache-2.0). Hence `t / (2 √p)` lies in `[-1, 1]`, its arccosine lies in `[0, π]`,
and `2 √p cos θ = t` is an integer.
-/

namespace ClosureHwEnvGoodTraceAngle

open Conjectures.Bsd.SeedEc

/-- Hasse bound for the reduction of a short integral curve at a good prime, from the
verified Manin proof `MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF`
in `Conjectures.Goldbach.Bsd386Hasse`. -/
theorem trace_sq_le (a b : ℤ) (p : Nat.Primes) (h5 : 5 ≤ p.val)
    (hd : ¬ (p.val : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2) :
    (curveTrace (shortCurve a b) p) ^ 2 ≤ 4 * (p.val : ℤ) := by
  haveI : Fact p.val.Prime := ⟨p.prop⟩
  let W : WeierstrassCurve (ZMod p.val) := (shortCurve a b).map (Int.castRingHom (ZMod p.val))
  have ha1 : W.a₁ = 0 := by simp [W, shortCurve]
  have ha3 : W.a₃ = 0 := by simp [W, shortCurve]
  haveI : W.IsCharNeTwoNF := ⟨ha1, ha3⟩
  have hΔ : W.Δ = ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : ZMod p.val) := by
    have e : (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    simp only [W, WeierstrassCurve.map_Δ, e, eq_intCast]
  have hpZ : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.prop
  have hne : W.Δ ≠ 0 := by
    rw [hΔ]
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h16 : ¬ (p.val : ℤ) ∣ -16 := by
      intro h
      have : (p.val : ℤ) ∣ 16 := (dvd_neg).mp h
      have h' : p.val ∣ 2 ^ 4 := by exact_mod_cast this
      have h2 : p.val ∣ 2 := p.prop.dvd_of_dvd_pow h'
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    rcases hpZ.dvd_or_dvd h0 with h | h
    · exact h16 h
    · exact hd h
  haveI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hne⟩
  have bound := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF W
  have hc : Nat.card (ZMod p.val) = p.val := Nat.card_zmod p.val
  rw [hc] at bound
  exact bound

/-- A prime is never a quarter of a perfect square. -/
theorem sq_ne_four_mul (t : ℤ) (p : ℕ) (hp : p.Prime) : t ^ 2 ≠ 4 * (p : ℤ) := by
  intro e
  have hirr := hp.irrational_sqrt
  apply hirr
  refine ⟨(|t| : ℚ) / 2, ?_⟩
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hr : ((t : ℝ) / 2) ^ 2 = (p : ℝ) := by
    have e' : ((t : ℝ)) ^ 2 = 4 * (p : ℝ) := by exact_mod_cast e
    rw [div_pow]; rw [e']; ring
  have hs : Real.sqrt (p : ℝ) = |(t : ℝ) / 2| := by
    rw [← hr, Real.sqrt_sq_eq_abs]
  rw [hs, abs_div]
  push_cast
  simp

theorem ratio_sq_le (t : ℤ) (p : ℕ) (hp : p.Prime) (h : t ^ 2 ≤ 4 * (p : ℤ)) :
    ((t : ℝ) / (2 * Real.sqrt p)) ^ 2 ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : Real.sqrt (p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hR : ((t : ℝ)) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast h
  rw [div_pow, mul_pow, hs, div_le_one (by positivity)]
  linarith

end ClosureHwEnvGoodTraceAngle

open ClosureHwEnvGoodTraceAngle Conjectures.Bsd.SeedEc in
theorem Conjectures.Bsd.ClosureHwEnvGoodTraceAngle : (∀ (e : Conjectures.Bsd.SeedEc.Env) (p : Nat.Primes), p ∉ e.bad → Conjectures.Bsd.SeedTests.Window.TraceAngle p (e.θ p)) := by
  intro e p hp
  have hg := e.clean_good p hp
  have hb := trace_sq_le e.a e.b p hg.1 hg.2
  have hy := ratio_sq_le (curveTrace (shortCurve e.a e.b) p) p.val p.prop hb
  have habs : |(curveTrace (shortCurve e.a e.b) p : ℝ) / (2 * Real.sqrt p.val)| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mp hy
  have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hsp : 0 < Real.sqrt (p.val : ℝ) := Real.sqrt_pos.mpr hp0
  refine ⟨by have := hg.1; omega, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
    ⟨curveTrace (shortCurve e.a e.b) p, ?_⟩⟩
  show 2 * Real.sqrt (p.val : ℝ) *
      Real.cos (Real.arccos ((e.tr p : ℝ) / (2 * Real.sqrt p.val))) = _
  change 2 * Real.sqrt (p.val : ℝ) *
      Real.cos (Real.arccos ((curveTrace (shortCurve e.a e.b) p : ℝ) / (2 * Real.sqrt p.val))) = _
  rw [Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
  field_simp
