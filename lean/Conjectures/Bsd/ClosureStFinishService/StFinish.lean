import Conjectures.Bsd.ClosureStFinishService.StCosetFrame

/-!
Conditional assembly of `Conjectures.Bsd.RadcomSt.FinishService` from
`TapeLaws`, cheap enlargement, and coset splitting hypotheses.

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/ST/Finish.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.StFinishAssembly

open Filter Set
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomSt
open Conjectures.Bsd.StFinishCore Conjectures.Bsd.StFinishPnt
open Conjectures.Bsd.StFinishHaar Conjectures.Bsd.StFinishPropagate

/-- `FinishService` follows immediately once `TapeLaws`, cheap enlargement,
and `CosetService` are supplied. -/
theorem finishService_of_providers [EvalTheory]
    (tapeLaws : ∀ {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G},
      F.Seeded R → ∀ {w : ℝ}, 0 < w →
        TapeLaws w F.fam.ρ F.intensity (F.ker w))
    (cheap : ∀ {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G},
      F.Seeded R → ∀ {U : Ultrafilter ℝ}, U.toFilter ≤ atTop →
      ∀ {w : ℝ}, 0 < w →
        ∀ P : Profile G, Continuous P → ∀ b : Profile G, (∀ z, b z ≤ 1) →
          tsupport b ⊆ rotExcess R U w P → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ h in nhdsWithin 0 (Ioi 0), ∀ᶠ n in U.toFilter,
            len (F.ker w P) / F.fam.ρ -
              len (F.ker w (P ⊔ (b.rt (Z.tau n)).scale h)) / F.fam.ρ ≤ ε * h)
    (cosetService : CosetService) :
    FinishService where
  haar {_} _ _ {_ _ _ R} h full {_} trace minimal :=
    (rot_haar_iff R logDensity_pWeight).mpr fun U hU =>
      let gen := generates R trace minimal (cosetService.coset h full)
      (haar_interpolation (rot_sigma_time R logDensity_pWeight hU)
        (fun _ hw => (tapeLaws h hw).r_zero)
        (fun _ hw => (tapeLaws h hw).r_nonneg)
        (fun _ hw => (tapeLaws h hw).r_lip)
        (fun _ hw => propagate R gen hU hw
          (tapeLaws h hw).r_nonneg
          (tapeLaws h hw).r_subadd
          (cheap h hU hw)
          (bandKill_of_cheap (tapeLaws h hw) hU (cheap h hU hw)))).2.1

end Conjectures.Bsd.StFinishAssembly
