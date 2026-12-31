-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import GaussianModel.Signature
import GaussianModel.QuaternionForms.LocalFactors.Statements.LocalTheorems
import GaussianModel.FiniteCovers.Assembly.ArtinRepresentations
import GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone QuaternionForms.Translations LanglandsGroupTheory Filter MeasureTheory
open GaussianFoundations.Motives (Qbar GalQ Onto)

noncomputable section
namespace GeneralLinearForms.Local
namespace Usual
variable {L : Lin} [World L] [Sheaves L] [Places L] [Large L] {Z : Flow} (S : FiniteCoverTheory.Stage L Z)

def onto : Onto Z (Flow.prod GalQ) :=
  ⟨((Flow.prodEquiv GalQ).symm : _ →ₜ* _).comp (ContinuousMonoidHom.prod ⟨Z.posHom, Z.continuous_pos⟩ S.T.galois), fun y => by
    obtain ⟨z, hz⟩ := S.T.toFrobenius.5 (Flow.snd _ y)
    refine ⟨Z.real (Flow.pos _ y - Z.pos z) * z, Flow.prod_ext ?_ ?_⟩
    · show Z.pos _ = _
      rw [Z.pos_mul, Z.pos_real, sub_add_cancel]
    · show S.T.galois _ = _
      rw [map_mul, SlidingFunctions.Packets.galois_real, one_mul, hz], fun _ => rfl⟩

theorem isNumbers {M : Cover S.Θ (Flow.prod GalQ)} (r : Motives.GaloisCurveConstruction.Restricts S.E.toCover M (onto S)) {K : Type} [CField K] {α : Translations K Flow.line}
    {X : α.Extension (Flow.prod GalQ)} {ψ : OpsIn X.L L} (hψ : ψ.PresentsCover M X.β) (ov : ∀ p, ∃ o : X.β.Place, o.IsOver (some p)) : X.IsNumbers := by
  intro U _ hU
  have := QuotientGroup.discreteTopology hU
  obtain ⟨_, _, R, κ, cr, A⟩ := FiniteCoverTheory.Infinity.exists_arithmetic hψ
  let f := ContinuousMonoidHom.comp ⟨QuotientGroup.mk' U, QuotientGroup.continuous_mk⟩ (Flow.snd GalQ)
  have nM : Galois.NoSmallSubgroups (GalQ ⧸ U) := Motives.Local.noSmall_discrete
  have h := ((FiniteCoverTheory.Infinity.ae_slice R cr f nM).and (eventually_conj M f nM)).and (FiniteCoverTheory.Join.eventually_galois (.id S.E.toCover) (hU.mem_nhds U.one_mem))
  rw [Extension.Frobenius, ← Nat.cofinite_eq_atTop]
  refine (Set.Finite.image Subtype.val h).subset fun p hp => ?_
  obtain ⟨pp, hp⟩ := Classical.not_imp.1 hp
  refine ⟨⟨p, pp⟩, fun ⟨⟨h1, h2⟩, h3⟩ => hp ?_, rfl⟩
  obtain ⟨o, ho⟩ := ov ⟨p, pp⟩
  obtain ⟨k, θ, θD, θp, c⟩ := A.stabiliser f h1 ho
  obtain ⟨σ, hσ, e⟩ := h3 _ (isFrobenius_frob _ _)
  obtain ⟨x, hx⟩ := h2 _ _ ((isFrobenius_frob _ _).restrict ⟨r.le, (onto S).2, (onto S).3, fun u _ m => r.act m u⟩) (isFrobenius_frob _ _)
  obtain ⟨c, hc⟩ := isConj_iff.1 c
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (c * f x)
  refine ⟨o, ho, k, θ, θD, θp, _, hσ.conj y, Eq.trans ?_ hc⟩
  rw [hx, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hy, QuotientGroup.eq.2 e, map_mul, map_mul, map_inv]
  simp only [mul_assoc, mul_inv_rev]; rfl
end Usual

end GeneralLinearForms.Local
