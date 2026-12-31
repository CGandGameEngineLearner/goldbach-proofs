
import Mathlib.Analysis.Calculus.Deriv.Pow
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Continuation

/-! Ordinary residues of Z(u) du under degree twists and pullback by u ↦ u^δ.
The limit formulation includes removable poles. -/
noncomputable section
open Filter Topology
namespace LanglandsAutomorphic.TateAndAdjoint

def SimplePart (f : ℂ → ℂ) (a r : ℂ) : Prop :=
  Tendsto (fun x => (x - a) * f x) (𝓝[≠] a) (𝓝 r)

namespace SimplePart
variable {f g : ℂ → ℂ} {a b c : ℂ}

theorem regular (hf : ContinuousAt f a) : SimplePart f a 0 := by
  have h : ContinuousAt (fun x => (x - a) * f x) a := by fun_prop
  simpa [SimplePart] using (h.continuousWithinAt (s := {a}ᶜ)).tendsto

theorem add (hf : SimplePart f a b) (hg : SimplePart g a c) :
    SimplePart (fun x => f x + g x) a (b + c) := by
  unfold SimplePart at *
  simpa only [mul_add] using hf.add hg

theorem sub (hf : SimplePart f a b) (hg : SimplePart g a c) :
    SimplePart (fun x => f x - g x) a (b - c) := by
  unfold SimplePart at *
  simpa only [mul_sub] using hf.sub hg

theorem unique (hf : SimplePart f a b) (hg : SimplePart f a c) : b = c :=
  tendsto_nhds_unique hf hg

theorem pullback {δ : ℕ} (hδ : δ ≠ 0) (ha : a ≠ 0) (z r : ℂ)
    (hz : z * a ^ δ = 1) :
    SimplePart (fun x => r / (1 - z * x ^ δ)) a (-(a * r / δ)) := by
  have hd : (δ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hδ
  have h : HasDerivAt (fun x : ℂ => 1 - z * x ^ δ) (-(δ / a)) a := by
    have d := (((hasDerivAt_id' a).pow δ).const_mul z).const_sub (1 : ℂ)
    have e : z * ((δ : ℂ) * a ^ (δ - 1) * 1) = δ / a := by
      apply (eq_div_iff ha).mpr
      rw [show z * ((δ : ℂ) * a ^ (δ - 1) * 1) * a = δ * (z * (a ^ (δ - 1) * a)) by ring,
        pow_sub_one_mul hδ, hz, mul_one]
    simpa only [Pi.pow_apply, e] using d
  have t := (hasDerivAt_iff_tendsto_slope.mp h).inv₀ (neg_ne_zero.mpr (div_ne_zero hd ha))
  rw [show -(a * r / (δ : ℂ)) = (-(δ / a))⁻¹ * r by rw [inv_neg, inv_div]; ring]
  apply (t.mul_const r).congr'
  exact Eventually.of_forall fun x => by
    simp only [slope_def_field, hz, sub_self, sub_zero, inv_div]
    ring
end SimplePart

namespace ShellPair
variable (P : ShellPair) {δ : ℕ} {a z : ℂ}

theorem ordinary_residue_one (hδ : δ ≠ 0) (ha : a ≠ 0) (hq : P.Q ≠ 1)
    (hz : z * a ^ δ = 1) :
    SimplePart (fun x => P.Z (z * x ^ δ)) a (a * P.A / δ) := by
  have hr := (P.analytic_regular (show z * a ^ δ ≠ 0 by rw [hz]; exact one_ne_zero)).continuousAt
  have hg : ContinuousAt (fun x => z * x ^ δ) a := by fun_prop
  have hb : ContinuousAt (fun x => P.B / (1 - P.Q * (z * x ^ δ))) a := by
    have h : 1 - P.Q * (z * a ^ δ) ≠ 0 := by rw [hz, mul_one]; exact sub_ne_zero.mpr hq.symm
    fun_prop (disch := assumption)
  simpa only [Z, Function.comp_apply, zero_add, zero_sub, neg_neg] using
    ((SimplePart.regular (hr.comp (f := fun x => z * x ^ δ) hg)).add (.regular hb)).sub
      (SimplePart.pullback hδ ha z P.A hz)

theorem ordinary_residue_norm (hδ : δ ≠ 0) (ha : a ≠ 0) (hq : P.Q ≠ 1)
    (hz : P.Q * (z * a ^ δ) = 1) :
    SimplePart (fun x => P.Z (z * x ^ δ)) a (-(a * P.B / δ)) := by
  have hw : z * a ^ δ ≠ 0 := right_ne_zero_of_mul_eq_one hz
  have hr := (P.analytic_regular hw).continuousAt
  have hg : ContinuousAt (fun x => z * x ^ δ) a := by fun_prop
  have hc : ContinuousAt (fun x => P.A / (1 - z * x ^ δ)) a := by
    have h : 1 - z * a ^ δ ≠ 0 := sub_ne_zero.mpr (fun he => by
      rw [← he, mul_one] at hz
      exact hq hz)
    fun_prop (disch := assumption)
  have hb := SimplePart.pullback hδ ha (P.Q * z) P.B (by rwa [mul_assoc])
  simpa only [Z, Function.comp_apply, zero_add, sub_zero, mul_assoc] using
    ((SimplePart.regular (hr.comp (f := fun x => z * x ^ δ) hg)).add hb).sub (.regular hc)
end ShellPair

end LanglandsAutomorphic.TateAndAdjoint

