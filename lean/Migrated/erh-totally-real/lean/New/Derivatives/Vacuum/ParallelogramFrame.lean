import Lib.Shimura.Uniformisation.AppellHumbert
import New.Derivatives.Vacuum.CubicalFrameRoot

/-! # Local frames of a parallelogram line on the marked universal cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry New Complex

namespace ERH.VacuumDescent.CubicalFibreModel

variable {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] {I V : Type} [FinComplexSpace V]

/-- A parallelogram line has a nowhere vanishing holomorphic frame on its
universal cover. Its multiplier on every occupied chart is the same
Appell–Humbert factor, even when the line has no global sections. -/
theorem exists_frame_of_parallelogram (u : Uniformisation A V) (L : LineBundle A.left I)
    (par : L.picClass.ParallelogramLaw) :
    ∃ (B : RealComplexForm V) (χ : V → ℂ) (F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1),
      IsAppellHumbert (L := u.lattice) B χ ∧ ∀ l ∈ u.lattice, ∀ z i,
        F.value (z + l) i = χ l * exp (B l z + B l l / 2) * F.value z i := by
  obtain ⟨J, σ, B, χ, hJ, hσ, an, shift, hB⟩ := u.exists_appellHumbert_chart L par
  let v z i := σ z * L.transition (J (u.expMap z)) i (.of ℂ) (u.expMap z).left
  have changeVal z i j (hi : LandsIn (u.expMap z).left (L.opens i))
      (hj : LandsIn (u.expMap z).left (L.opens j)) :
      v z i * L.transition i j (.of ℂ) (u.expMap z).left = v z j := by
    simp only [v, mul_assoc, L.transition_trans _ _ _ _ _ (hJ _) hi hj]
  refine ⟨B, χ, ⟨v, fun z i hi ↦ mul_ne_zero (hσ z) (L.isUnit_transition (hJ _) hi).ne_zero,
    ?_, fun z i j hi hj ↦ by simpa only [atGeneric_eq, pow_one] using changeVal z i j hi hj⟩, hB, ?_⟩
  · intro z i hi
    let j := J (u.expMap z)
    have h := u.holomorphicAt z (L.regular j i) (landsIn_inf.mpr ⟨hJ _, hi⟩)
    apply ((an z).mul h.2).congr
    exact h.1.mono fun w hw ↦ changeVal w j i (landsIn_inf.mp hw).1 (landsIn_inf.mp hw).2
  · intro l hl z i
    simp only [v, shift l hl, map_add, (u.eq_zero_iff l).mp hl, add_zero, mul_assoc]

end ERH.VacuumDescent.CubicalFibreModel
