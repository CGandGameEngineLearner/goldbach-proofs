module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FlatHG
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.AevalNeIdeal

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace IccMaxData
variable {P : Type} (G : IccMaxData P)

theorem mulIdentity_52 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q s) = |r - s| * G.d p q :=
  SubNonnegConvexOnTheory.mulIdentity_52 G p q hr hs
theorem addBound_94 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' :=
  SubNonnegConvexOnTheory.addBound_94 G p q p' q' hr
theorem convexOnGt_2 (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.aMemIntermediateField a b s) :=
  SubNonnegConvexOnTheory.convexOnGt_2 G a b q
theorem differentiableAtGt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.aMemIntermediateField a b s)) r :=
  SubNonnegConvexOnTheory.differentiableAtGt G a b q h0 h h1

theorem distNonneg (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.aMemIntermediateField a b r))
    (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.IsPositivelyHomogeneous ∧ (∀ O, G.distLeAdd O → F'.distLeAdd O) ∧
      ∀ (x : LabelledTensor P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.SupportBoxLogCardLE N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N :=
  SubNonnegConvexOnTheory.distNonneg G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc

end IccMaxData

end ArithmeticProofFramework
