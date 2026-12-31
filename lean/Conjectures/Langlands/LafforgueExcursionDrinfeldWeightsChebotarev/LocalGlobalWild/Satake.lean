
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.BaseChange
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Powers

/-!
# A Frobenius class after base change and semilinear transport
-/



noncomputable section
namespace LFInfra.LocalGlobalWild

open FunctionFieldWeilProjection AbsoluteInertia ValuationOrbit WeilGroupDegree FunctionFieldOpenWeil
open SemidirectProduct FrobeniusClassTransport
open scoped Pointwise

variable {k l F E : Type} [Field k] [Field l] [Field F] [Field E]
  [Algebra k F] [Algebra l E] [Algebra F E] [Finite k] [Finite l]
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP l p]
  {v : GlobalFunctionFieldPlace k F} {w : GlobalFunctionFieldPlace l E}
  [Algebra (RatFunc k) F] (hf : IsGlobalFunctionField k F)
  (c : Closures F E) (h : Lies v w) (A : Above v) (B : Above w)


open scoped LFInfra.LocalGlobalWild.Coefficients

include hf in
/-- The same change of prolongation compares the open Frobenius and the
twisted semisimple class after a semilinear change of coordinates. -/
theorem finite_place {n : ℕ} (deg : Nat.card w.residueField = Nat.card v.residueField ^ n)
    (a : (weilSubgroup (projection k F p))) (ha : Lifts v A p a)
    {G Δ K L V W : Type*} [Group G] [Group Δ] [Field K] [CharZero K] [Field L]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module L W]
    (φ : Δ →* MulAut G) (ρ : (weilSubgroup (projection k F p)) →* G ⋊[φ] Δ)
    (un : ∀ i, i.val ∈ inertia A.val → ρ i = 1)
    (R : (G ⋊[φ] Δ) →* Module.End K V) (j : HasJordan R)
    (faithful : Function.Injective (R.comp inl)) (e : K ≃+* L) (P : V ≃ₛₗ[e.toRingHom] W) :
    ∃ u : (weilSubgroup (projection k F p)), u.val • A.val = (c.below h B).val ∧
      ∀ b : (weilSubgroup (projection l E p)), Lifts w B p b → ∃ t : (weilSubgroup (projection k F p)), t.val = c.res b.val ∧
        (∀ (U : Set (GlobalFunctionFieldPlace k F)) (hv : v ∈ U),
          restrictW p U t = restrictW p U u * (frobenius v p U hv hf A) ^ n *
            (restrictW p U u)⁻¹) ∧
        ∃ move : (ρ t).right = (ρ u).right * (ρ a).right ^ n * (ρ u).right⁻¹,
          transport φ (ρ u).right move
              (classPower φ n (Quot.mk (TwistedConj φ (ρ a).right) (ssPart R j (ρ a)).left)) =
            Quot.mk _ (ssPart (Coefficients.transport e P R)
              ((Coefficients.hasJordan_transport_iff e P R).mpr j) (ρ t)).left := by
  obtain ⟨u,hu,matchLift⟩ := uniform p A a ha c h B hf deg
  refine ⟨u,hu, fun b hb => ?_⟩
  obtain ⟨t,ht,read,opens⟩ := matchLift b hb
  have eq := read ρ un
  have move := congrArg (rightHom : G ⋊[φ] Δ →* Δ) eq
  rw [map_mul, map_mul, map_pow, map_inv] at move
  refine ⟨t,ht,opens,move,?_⟩
  rw [Coefficients.ssPart_transport e P R j _ faithful]
  exact transport_power φ R j faithful (ρ a) (ρ t) (ρ u) n rfl rfl move eq

end LFInfra.LocalGlobalWild
end
