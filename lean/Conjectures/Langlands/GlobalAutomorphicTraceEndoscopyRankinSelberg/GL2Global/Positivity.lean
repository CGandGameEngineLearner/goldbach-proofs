
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.EulerLog
import Mathlib.Tactic.Linarith

/-! Hadamard positivity for the self product, and the corresponding mixed
estimate. A mixed trace need not be positive. Both shifts must be retained. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open scoped ComplexConjugate
open Filter Topology

theorem trig341 (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2*θ) = 2 * (1 + Real.cos θ)^2 := by
  rw [Real.cos_two_mul]
  ring

theorem trig341_nonneg (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2*θ) := by
  rw [trig341]; positivity

theorem mixed_square (z w : ℂ) (θ : ℝ) :
    ‖z‖^2 + ‖z‖^2 * Real.cos (2*θ) + 2 * ‖w‖^2 +
      2 * oscillation (z * conj w) θ + 2 * oscillation (z * conj w) (-θ) =
      2 * ‖(Real.cos θ : ℂ) * z + w‖^2 := by
  simp only [oscillation, Real.cos_two_mul, Real.cos_neg, Real.sin_neg,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem mixed_log {a b : Roots} {q σ t : ℝ}
    (ha : InDisk a a q (σ + (0 : ℝ) * Complex.I))
    (ha' : InDisk a a q (σ + ((2*t : ℝ) : ℂ) * Complex.I))
    (hb : InDisk b b q (σ + (0 : ℝ) * Complex.I))
    (hp : InDisk a b q (σ + t * Complex.I))
    (hm : InDisk a b q (σ + ((-t : ℝ) : ℂ) * Complex.I)) :
    0 ≤ Real.log ‖shift (eulerFactor a a q) 0 σ‖ +
      Real.log ‖shift (eulerFactor a a q) (2*t) σ‖ +
      2 * Real.log ‖shift (eulerFactor b b q) 0 σ‖ +
      2 * Real.log ‖shift (eulerFactor a b q) t σ‖ +
      2 * Real.log ‖shift (eulerFactor a b q) (-t) σ‖ := by
  have h := ((((self_log ha).add (self_log ha')).add ((self_log hb).mul_left 2)).add
    ((log_expansion hp).mul_left 2)).add ((log_expansion hm).mul_left 2)
  refine HasSum.nonneg (fun m => ?_) h
  have hw : 0 ≤ weight q σ m := by unfold weight; positivity
  have h0 : phase q 0 m = 0 := by simp [phase]
  have h2 : phase q (2*t) m = 2 * phase q t m := by unfold phase; ring
  have hn : phase q (-t) m = -phase q t m := by unfold phase; ring
  simp only [h0, h2, hn, Real.cos_zero, mul_one]
  have e := mixed_square (tracePower a m) (tracePower b m) (phase q t m)
  exact (mul_nonneg hw (e.symm ▸ (by positivity :
    0 ≤ 2 * ‖(Real.cos (phase q t m) : ℂ) * tracePower a m + tracePower b m‖^2))).trans_eq
      (by ring)

theorem log341 {a : Roots} {q σ t : ℝ}
    (h : ∀ r : ℝ, InDisk a a q (σ + r * Complex.I)) :
    0 ≤ 3 * Real.log ‖shift (eulerFactor a a q) 0 σ‖ +
      4 * Real.log ‖shift (eulerFactor a a q) t σ‖ +
      Real.log ‖shift (eulerFactor a a q) (2*t) σ‖ := by
  have hs := (((self_log (h 0)).mul_left 3).add
    ((self_log (h t)).mul_left 4)).add (self_log (h (2*t)))
  refine HasSum.nonneg (fun m => ?_) hs
  have hw : 0 ≤ weight q σ m := by unfold weight; positivity
  have h0 : phase q 0 m = 0 := by simp [phase]
  have h2 : phase q (2*t) m = 2 * phase q t m := by unfold phase; ring
  simp only [h0, h2, Real.cos_zero, mul_one]
  exact (mul_nonneg (mul_nonneg hw (sq_nonneg ‖tracePower a m‖))
    (trig341_nonneg (phase q t m))).trans_eq (by ring)

theorem local341 {a : Roots} {q σ : ℝ}
    (h : ∀ r : ℝ, InDisk a a q (σ + r * Complex.I)) (t : ℝ) :
    1 ≤ ‖shift (eulerFactor a a q) 0 σ ^ 3 * shift (eulerFactor a a q) t σ ^ 4 *
      shift (eulerFactor a a q) (2*t) σ‖ := by
  have hn (r : ℝ) : shift (eulerFactor a a q) r σ ≠ 0 := euler_ne (h r)
  have hp (r : ℝ) := norm_pos_iff.mpr (hn r)
  simp only [norm_mul, norm_pow]
  apply (Real.log_nonneg_iff (by
    exact mul_pos (mul_pos (pow_pos (hp _) _) (pow_pos (hp _) _)) (hp _))).mp
  rw [Real.log_mul (by exact (mul_pos (pow_pos (hp _) _) (pow_pos (hp _) _)).ne')
    (hp _).ne', Real.log_mul (pow_pos (hp _) _).ne' (pow_pos (hp _) _).ne',
    Real.log_pow, Real.log_pow]
  norm_num
  exact log341 h

variable {V : Type*}

theorem product_lower_bound {f : V → ℂ} {z : ℂ} (hz : HasProd f z)
    (h : ∀ v, 1 ≤ ‖f v‖) : 1 ≤ ‖z‖ := by
  classical
  change Tendsto (fun s : Finset V => ∏ i ∈ s, f i) atTop (𝓝 z) at hz
  apply ge_of_tendsto hz.norm
  exact Eventually.of_forall fun s => by
    rw [norm_prod]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact one_le_mul_of_one_le_of_one_le (h i) ih

/-- The good-place Euler product is assumed convergent in the open half-plane.
The local Taylor bound is imposed one root at a time. -/
structure Euler (q : V → ℝ) (a b : V → Roots) (L : ℂ → ℂ) : Prop where
  disk : ∀ σ : ℝ, 1 < σ → ∀ (v : V) (t : ℝ), InDisk (a v) (b v) (q v) (σ + t * Complex.I)
  product : ∀ σ : ℝ, 1 < σ → ∀ t : ℝ,
    HasProd (fun v => shift (eulerFactor (a v) (b v) (q v)) t σ) (shift L t σ)

def test341 (L : ℂ → ℂ) (t : ℝ) : ℂ → ℂ :=
  shift L 0 ^ 3 * shift L t ^ 4 * shift L (2*t)

theorem Euler.bound {q : V → ℝ} {a : V → Roots} {L : ℂ → ℂ}
    (h : Euler q a a L) (t σ : ℝ) (hσ : 1 < σ) : 1 ≤ ‖test341 L t σ‖ := by
  have hp := h.product σ hσ
  exact product_lower_bound ((((hp 0).pow 3).mul ((hp t).pow 4)).mul (hp (2*t)))
    fun v => local341 (h.disk σ hσ v) t

theorem Euler.log_sum {q : V → ℝ} {a b : V → Roots} {L : ℂ → ℂ}
    (h : Euler q a b L) (t σ : ℝ) (hσ : 1 < σ) (hn : shift L t σ ≠ 0) :
    HasSum (fun v => Real.log ‖shift (eulerFactor (a v) (b v) (q v)) t σ‖)
      (Real.log ‖shift L t σ‖) := by
  let f := fun v => shift (eulerFactor (a v) (b v) (q v)) t σ
  have hp : Tendsto (fun s : Finset V => ∏ v ∈ s, f v) atTop (𝓝 (shift L t σ)) :=
    h.product σ hσ t
  apply (hp.norm.log (norm_ne_zero_iff.mpr hn)).congr'
  filter_upwards with s
  rw [norm_prod, Real.log_prod (fun v _ => norm_ne_zero_iff.mpr
    (show f v ≠ 0 from euler_ne (h.disk σ hσ v t)))]

theorem global_mixed_log {q : V → ℝ} {a b : V → Roots} {L M N : ℂ → ℂ}
    (ha : Euler q a a L) (hb : Euler q b b M) (hab : Euler q a b N)
    (σ t : ℝ) (hσ : 1 < σ) (h₀ : shift L 0 σ ≠ 0) (h₂ : shift L (2*t) σ ≠ 0)
    (h₁ : shift M 0 σ ≠ 0) (hp : shift N t σ ≠ 0) (hm : shift N (-t) σ ≠ 0) :
    0 ≤ Real.log ‖shift L 0 σ‖ + Real.log ‖shift L (2*t) σ‖ +
      2 * Real.log ‖shift M 0 σ‖ + 2 * Real.log ‖shift N t σ‖ +
      2 * Real.log ‖shift N (-t) σ‖ := by
  have h := ((((ha.log_sum 0 σ hσ h₀).add (ha.log_sum (2*t) σ hσ h₂)).add
    ((hb.log_sum 0 σ hσ h₁).mul_left 2)).add ((hab.log_sum t σ hσ hp).mul_left 2)).add
      ((hab.log_sum (-t) σ hσ hm).mul_left 2)
  exact HasSum.nonneg (fun v => mixed_log (ha.disk σ hσ v 0) (ha.disk σ hσ v (2*t))
    (hb.disk σ hσ v 0) (hab.disk σ hσ v t) (hab.disk σ hσ v (-t))) h

end LanglandsAutomorphic.GL2Global
