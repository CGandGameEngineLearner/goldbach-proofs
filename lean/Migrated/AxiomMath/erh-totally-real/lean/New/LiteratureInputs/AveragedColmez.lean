import New.Derivatives.Vacuum.YuanZhangHodgeBridge

/-!
# Averaged Colmez: an explicit literature hypothesis

Source: X. Yuan and S.-W. Zhang, Annals of Mathematics 187 (2018), Theorem 1.1,
pp. 534–535, DOI 10.4007/annals.2018.187.2.4; with the 2023 erratum
(DOI 10.4007/annals.2023.198.2.8).

This is a specialization to the CM fields constructed by `New.Parameters`, not
a claim to formalize the proof or the full generality of the published theorem.
The quantified family consists of actual integral abelian schemes with maximal-order
CM action, specified CM Lie type, and their geometric Faltings heights. It is not
an arbitrary function on CM types. The metric is the Yuan–Zhang convention
`(2*pi)^(-g) * integral |alpha wedge conjugate alpha|`; see
`Lib.CM.Colmez.FaltingsHeight`.

The only assumption below is the displayed average formula. In particular the
Galois invariance required by the ERH receiver is proved in the imported
development and is not silently added to this literature hypothesis.
See docs/averaged-colmez.md for the source-to-Lean dictionary.
-/

noncomputable section
open scoped Classical
open NumberField

namespace ERHLiteratureInputs

/-- Yuan–Zhang Theorem 1.1 for every geometric CM family on each constructed host.
This proposition is an assumption interface, not a proved theorem. -/
def AveragedColmez (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (M : ERH.BottomCMModelFamily P),
    (∑ Φ : P.BottomCMType, M.height Φ) / (2 ^ Module.finrank ℚ k : ℝ) =
      -(1 / 2 : ℝ) *
        ((deriv (New.entireRayHeckeL k P.quadChar) 0) /
          New.entireRayHeckeL k P.quadChar 0).re -
      (1 / 4 : ℝ) * Real.log
        (((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ))

/-- The literature formula supplies the exact existing ERH height input.
The canonical family's Galois invariance is supplied by a proved geometric lemma. -/
theorem averagedColmez_to_hAvg
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h : AveragedColmez k) (P : New.Parameters k) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  refine ⟨ERH.bottomCMModelFamily_gal_invariant P, ?_⟩
  simpa only [P.card_bottomCMType, Nat.cast_pow, Nat.cast_ofNat, logDeriv, Pi.div_apply] using
    h P (ERH.bottomCMModelFamily P)

end ERHLiteratureInputs
