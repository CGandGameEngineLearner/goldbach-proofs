import New.Derivatives.Vacuum.ParallelogramFrame
import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# The frame of a pulled-back line bundle

Let `f : A ⟶ B` be a morphism of complex group objects with uniformisations `uA`, `uB` and a
complex linear lift `T` (`uB (T a) = uA a ≫ f`). A frame of a line bundle `N` on `B` along `uB`
with Appell–Humbert form `B₀` and multiplier `χ` gives the frame `z ↦ F (T z)` of the pull-back
`f^* N` along `uA`, with Appell–Humbert form `B₀ ∘ (T × T)` and multiplier `χ ∘ T`
(`exists_frame_pull_hom`). In particular the Riemann form of this frame of `f^* N` is
`E(T a, T b)` (`riemannForm_pullForm`).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New Complex

namespace ERH.VacuumDescent.CubicalFibreModel

variable {A B : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [AddObj B] {I V W : Type}
  [FinComplexSpace V] [FinComplexSpace W]

/-- A lift of a morphism carries periods to periods. -/
theorem lift_mem_lattice (f : A ⟶ B) (uA : Uniformisation A V) (uB : Uniformisation B W)
    (T : V →L[ℂ] W) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f) {l : V}
    (hl : l ∈ uA.lattice) : T l ∈ uB.lattice := by
  rw [uB.eq_zero_iff, hT, (uA.eq_zero_iff l).mp hl, ← map_zero uA.expMap, ← hT, map_zero,
    map_zero]

/-- **The frame of a pulled-back line bundle.** -/
theorem exists_frame_pull_hom (f : A ⟶ B) (uA : Uniformisation A V) (uB : Uniformisation B W)
    (T : V →L[ℂ] W) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f) {N : LineBundle B.left I}
    (F : AnalyticPowerFrame N (atGeneric (O := ℂ) uB.expMap) 1) {B₀ : RealComplexForm W}
    {χ : W → ℂ} (data : IsAppellHumbert (L := uB.lattice) B₀ χ)
    (shift : ∀ l ∈ uB.lattice, ∀ z i,
      F.value (z + l) i = χ l * exp (B₀ l z + B₀ l l / 2) * F.value z i) :
    ∃ F' : AnalyticPowerFrame (N.pull f.left) (atGeneric (O := ℂ) uA.expMap) 1,
      IsAppellHumbert (L := uA.lattice) (B₀.pullForm T) (χ ∘ T) ∧
      ∀ l ∈ uA.lattice, ∀ z i, F'.value (z + l) i =
        (χ ∘ T) l * exp ((B₀.pullForm T) l z + (B₀.pullForm T) l l / 2) * F'.value z i := by
  have hg (z : V) : atGeneric (O := ℂ) uB.expMap (T z) = atGeneric (O := ℂ) uA.expMap z ≫ f.left := by
    change (uB.expMap (T z)).left = (uA.expMap z).left ≫ f.left
    rw [hT]
    rfl
  have hper {l : V} (hl : l ∈ uA.lattice) : T l ∈ uB.lattice := lift_mem_lattice f uA uB T hT hl
  let F' : AnalyticPowerFrame (N.pull f.left) (atGeneric (O := ℂ) uA.expMap) 1 :=
    { value := fun z i ↦ F.value (T z) i
      unit := fun z i hi ↦ F.unit _ _ ((hg z).symm ▸ landsIn_preimage.mp hi)
      analytic := fun z i hi ↦
        (F.analytic _ _ ((hg z).symm ▸ landsIn_preimage.mp hi)).comp (T.analyticAt z)
      changeChart := fun z i j hi hj ↦ by
        simpa only [LineBundle.pull_transition, PointFn.pull, ← hg] using
          F.changeChart (T z) i j ((hg z).symm ▸ landsIn_preimage.mp hi)
            ((hg z).symm ▸ landsIn_preimage.mp hj) }
  refine ⟨F', ⟨fun v w ↦ ?_, fun l hl ↦ data.norm_eq_one (T l) (hper hl), fun l hl m hm ↦ ?_⟩,
    fun l hl z i ↦ ?_⟩
  · simpa using data.re_symm (T v) (T w)
  · simpa [riemannForm_def] using data.semicharacter _ (hper hl) _ (hper hm)
  · change F.value (T (z + l)) i = _
    rw [map_add, shift (T l) (hper hl)]
    rfl

end ERH.VacuumDescent.CubicalFibreModel
