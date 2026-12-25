module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Polynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialLeLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ElimPos

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem polynomialDistinct_6 (F : Flat) {T : FamImpl B Z W V X} {y : V → EuclideanPlane} (h0 : T ≠ 0) (hy : 0 < Flat.Vleft y)
    {D : NodePosSigmaData B} {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.valuationIdentity_11 b ⊆ zModGtAdd y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b)) ≤ polynomialInProof_2 F T y fun b => convexHull ℝ (D.posNode t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : SignTypeValCondition D (Fin N → Z) (Fin N → W), t.recInProof (T.finrankEqSubmodule N) ≠ 0 ∧
      (∀ i, κ * N * D.filterAffineMap i ≤ t.evalNeTop i) ∧
      ∑ b, t.sumSmallGt b + N * (e₀ - ε') ≤ F.val (labelledTensor (t.recInProof (T.finrankEqSubmodule N)) (D.elimPos_2 y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, hNeInProof, hs, hvImpl⟩ := UnusedSectionVarsConvexHullTheory.polynomialDistinct_3 F (UnusedSectionVarsConvexHullTheory.valueNeZero_219 h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (polynomialBound_20 F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := UnusedSectionVarsConvexHullTheory.existsInlInr t (S := (T.finrankEqSubmodule q).finrankEqSubmodule n) (T := T.finrankEqSubmodule (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (UnusedSectionVarsConvexHullTheory.equivIdentity_7 T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.lamNeZero hNeInProof, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (hvImpl.trans (F.toTensorValuation.finrankBound hres _))
    simp only [h1]
    push_cast
    ring

end ArithmeticProofFramework.FlatRealization
