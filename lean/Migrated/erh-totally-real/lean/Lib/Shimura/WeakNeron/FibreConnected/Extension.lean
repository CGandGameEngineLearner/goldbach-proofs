import Lib.Shimura.WeakNeron.FibreConnected.ClosedPoints

/-! # Extending closed-fibre locally constant functions by proper base change -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing CommRingCat Abelian.Ext
namespace New.WeakNeron.FibreConnected
open Variety
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [CommRing V] [IsAbsIntegrallyClosedLocal V] [PreValuationRing V]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of V))

abbrev Sections (T : PointFunctor) (Λ : Ab.{0}) := freeAb.obj (testIncl ⋙ T) ⟶ locConstCoeff Λ

/-- Evaluate a section of the degree-zero coefficient functor on a test-ring point. -/
def eval {T : PointFunctor} {Λ : Ab.{0}} (h : Sections T Λ) (B : TestRing) (y : T.obj B.obj) :
    LocallyConstant (PrimeSpectrum B.obj) Λ := (h.app B (.of y)).down

theorem eval_naturality {T : PointFunctor} {Λ : Ab.{0}} (h : Sections T Λ)
    {B C : TestRing} (g : B ⟶ C) (y : T.obj B.obj) (c : PrimeSpectrum C.obj) :
    eval h C (T.map g.hom y) c = eval h B y (PrimeSpectrum.comap g.hom.hom c) := by
  have e := NatTrans.naturality_apply h g (FreeAbelianGroup.of y)
  exact congrArg (fun z : ULift.{1} (LocallyConstant (PrimeSpectrum C.obj) Λ) => z.down c) e

/-- A locally constant function on the scheme-theoretic closed fibre is a
section on its test-ring points. -/
def closedSection {Λ : Ab.{0}} (l : LocallyConstant (closedSet f) Λ) : Sections (zero f).toFunctor Λ :=
  freeAb.desc (fun B y => ULift.up (l.comap (toClosed f y))) (by intros; rfl)

/-- Proper base change in degree zero extends every such function to a natural
family of locally constant functions on the test rings of the total space. -/
theorem exists_extension [IsProper f] {ℓ : ℕ} [NeZero ℓ] (hℓ : IsUnit (ℓ : V))
    (l : LocallyConstant (closedSet f) (ZMod ℓ)) :
    ∃ h : Sections (tests X) (.of (ZMod ℓ)),
      ∀ (B : TestRing) (y : (zero f).toFunctor.obj B.obj) (b : PrimeSpectrum B.obj),
        eval h B y.val b = l (toClosed f y b) := by
  have hbc := (isProperOver_pointsToBase (s := f)).proper_base_change hℓ
  obtain ⟨u, hu⟩ := (hbc 0).surjective (mk₀ (closedSection f l))
  obtain ⟨v, rfl⟩ := (mk₀_bijective ..).surjective u
  have e : freeAb.map (mapOnTests (zero f).ι) ≫ v = closedSection f l :=
    (mk₀_bijective ..).injective ((mk₀_comp_mk₀ ..).symm.trans hu)
  refine ⟨v, fun B y b => ?_⟩
  have ev := congrArg (fun m : Sections (zero f).toFunctor (.of (ZMod ℓ)) =>
    eval m B y b) e
  simp only [eval, closedSection, freeAb.desc_of, CategoryTheory.NatTrans.comp_app,
    AddCommGrpCat.comp_apply, freeAb.map_of] at ev
  exact ev

end New.WeakNeron.FibreConnected
