module

public import EHP.ExteriorParseval
public import EHP.InverseLengthGlobal
public import EHP.FiniteRootParseval

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric Filter
open scoped Topology BigOperators ENNReal NNReal

namespace EHP

/-- The normalized exterior inverse enumerates the whole fiber, with
the standard additive character recording the root directions. -/
theorem exterior_root_fiber_bijective (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : 1 < ‖w‖) :
    ∃ e : ZMod p.natDegree ≃ (p.eval ⁻¹' {w ^ p.natDegree}),
      ∀ ν, (e ν).1 = f (w * ZMod.stdAddChar ν) := by
  classical
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hnorm (ν : ZMod p.natDegree) : ‖w * ZMod.stdAddChar ν‖ = ‖w‖ := by
    rw [norm_mul, AddChar.norm_apply, mul_one]
  have hpow (ν : ZMod p.natDegree) :
      (ZMod.stdAddChar ν : ℂ) ^ p.natDegree = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  let b : ZMod p.natDegree → (p.eval ⁻¹' {w ^ p.natDegree}) := fun ν =>
    ⟨f (w * ZMod.stdAddChar ν), by
      change p.eval (f (w * ZMod.stdAddChar ν)) = w ^ p.natDegree
      rw [hpower _ (by rwa [hnorm]), mul_pow, hpow, mul_one]⟩
  have hb : Function.Injective b := by
    intro ν μ he
    have hv := congrArg Subtype.val he
    change f (w * ZMod.stdAddChar ν) = f (w * ZMod.stdAddChar μ) at hv
    exact ZMod.injective_stdAddChar (mul_left_cancel₀ hw0
      (hinj (by change 1 < ‖w * ZMod.stdAddChar ν‖; rwa [hnorm])
        (by change 1 < ‖w * ZMod.stdAddChar μ‖; rwa [hnorm]) hv))
  have hreg : w ^ p.natDegree ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    change p.eval ζ = w ^ p.natDegree at he
    have H := hcv ζ hζ
    rw [he, norm_pow] at H
    exact (one_lt_pow₀ hw hn.ne').not_ge H
  let : Fintype (p.eval ⁻¹' {w ^ p.natDegree}) := (fiber_finite p hn _).fintype
  have hcard : Fintype.card (ZMod p.natDegree) =
      Fintype.card (p.eval ⁻¹' {w ^ p.natDegree}) := by
    rw [ZMod.card, Set.fintypeCard_eq_ncard]
    exact (regular_fiber_ncard p hn _ hreg).symm
  let e := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨hb, hcard⟩)
  exact ⟨e, fun _ => rfl⟩

/-- The inverse speed is the full root average of the squared
normalized exterior derivative. No inverse branch is omitted. -/
theorem exterior_inverse_speed_root_sum (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (hp : p.Monic) (w : ℂ) (hw : 1 < ‖w‖) :
    inverseSpeed p (w ^ p.natDegree) = ENNReal.ofReal
      ((∑ ν : ZMod p.natDegree, ‖H ((w * ZMod.stdAddChar ν)⁻¹)‖ ^ 2) /
        ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1))) := by
  classical
  let f := inverseFromMultiplier g
  have hpower := inverseFromMultiplier_power p g hg
  obtain ⟨e, he⟩ := exterior_root_fiber_bijective p hn hcv f
    (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg) hpower w hw
  have hd (s : ℂ) (hs : 1 < ‖s‖) :
      p.derivative.eval (f s) * exteriorJacobian g s⁻¹ =
        (p.natDegree : ℂ) * s ^ (p.natDegree - 1) := by
    have hc := (p.hasDerivAt (f s)).comp s (inverseFromMultiplier_hasDerivAt g hga s hs)
    have hpw : (fun u => p.eval (f u)) =ᶠ[𝓝 s] (fun u : ℂ => u ^ p.natDegree) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hs] with u hu
      exact hpower u hu
    simpa only [Function.comp_def, mul_one, id_eq] using
      hc.unique (((hasDerivAt_id s).pow p.natDegree).congr_of_eventuallyEq hpw)
  have hterm (ν : ZMod p.natDegree) :
      (‖p.derivative.eval (f (w * ZMod.stdAddChar ν))‖₊ : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (‖H ((w * ZMod.stdAddChar ν)⁻¹)‖ ^ 2 /
          ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1))) := by
    let s : ℂ := w * ZMod.stdAddChar ν
    have hsn : ‖s‖ = ‖w‖ := by simp only [s, norm_mul, AddChar.norm_apply, mul_one]
    have hs : 1 < ‖s‖ := by rwa [hsn]
    have ht : s⁻¹ ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_one₀ (zero_lt_one.trans hs)).mpr hs
    have heq := congrArg norm (hd s hs)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, ← hH _ ht, norm_pow, hsn] at heq
    have hden : 0 < (p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1) := by positivity
    have hdz : 0 < ‖p.derivative.eval (f s)‖ := by
      have Hpos : 0 < ‖p.derivative.eval (f s)‖ * ‖H s⁻¹‖ ^ 2 := by rwa [heq]
      exact (mul_pos_iff.mp Hpos).resolve_right (by
        intro hh
        exact (norm_nonneg _).not_gt hh.1) |>.1
    have hv : ‖p.derivative.eval (f s)‖⁻¹ =
        ‖H s⁻¹‖ ^ 2 / ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1)) := by
      apply (eq_div_iff hden.ne').mpr
      rw [← heq]
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal ‖p.derivative.eval (f s)‖)⁻¹ =
      ENNReal.ofReal (‖H s⁻¹‖ ^ 2 /
        ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1)))
    rw [← ENNReal.ofReal_inv_of_pos hdz, hv]
  rw [inverseSpeed, ← e.tsum_eq]
  simp only [he, hterm, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_div]

end EHP
