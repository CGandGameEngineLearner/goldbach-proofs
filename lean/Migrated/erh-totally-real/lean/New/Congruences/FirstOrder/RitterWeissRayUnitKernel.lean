import New.Congruences.FirstOrder.RitterWeissArithmetic
import New.Congruences.BrumerStark.SelmerUnitsPresentation
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-! # Principal idèles in the degree-zero ray coefficient group

For a finite exceptional set and all archimedean places, the coefficient
idèles have unrestricted exceptional components and ray units elsewhere.
Their principal kernel is the same group of smoothed S-units used by the
Selmer transpose.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped NumberField.AdeleRing

variable {K : Type} [Field K] [NumberField K] (B : Finset (FinPlace K)) (T : Set (FinPlace K))

/-- The full coefficient idèles before taking idèle classes. -/
abbrev rayCoefficientIdeles := (rayIdeleSubgroup K B T).comap (finitePart K)

/-- Projection of coefficient idèles to the global coefficient group. -/
abbrev rayCoefficientClass := (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
  (rayCoefficientIdeles B T).subtype

/-- The ray condition on a principal idèle is smoothing together with the S-unit condition. -/
theorem principal_mem_finiteRayConditions_iff (x : Kˣ) :
    principalIdele x ∈ rayIdeleSubgroup K B T ↔
      x ∈ (B : Set (FinPlace K)).unit K ∧ x ∈ New.BrumerStark.smoothUnits K T := by
  rw [← finiteRayConditions_eq]
  constructor
  · rintro ⟨hoff, hcong⟩
    refine ⟨principalIdele_mem_idelesUnitOff.mp hoff, fun w hw ↦ ?_⟩
    have h := Subgroup.mem_iInf.mp hcong (⟨w, hw⟩ : T)
    have h' : Valued.v ((principalIdele x).val w - 1) < 1 :=
      (Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring _).symm).mp h
    change Valued.v (algebraMap K (LocField w) x.val - 1) < 1 at h'
    rwa [← map_one (algebraMap K (LocField w)), ← map_sub, v_algebraMap_eq_valuation] at h'
  · rintro ⟨hoff, hcong⟩
    refine ⟨principalIdele_mem_idelesUnitOff.mpr hoff, Subgroup.mem_iInf.mpr fun w ↦ ?_⟩
    apply (Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring _)).mp
    change Valued.v (algebraMap K (LocField w.val) x.val - 1) < 1
    rw [← map_one (algebraMap K (LocField w.val)), ← map_sub, v_algebraMap_eq_valuation]
    exact hcong w.val w.property

private theorem diagonal_injective : Function.Injective (IdeleGroup.unitEmbedding (𝓞 K) K) := by
  intro x y h
  apply Units.ext
  let w : InfinitePlace K := Classical.arbitrary _
  exact (algebraMap K w.Completion).injective
    (congrArg (fun z : IdeleGroup (𝓞 K) K ↦ z.val.1 w) h)

/-- The actual diagonal on smoothed S-units, with codomain the kernel of
the full idèle-class map. -/
def sUnitDiagonal : New.BrumerStark.sUnits K B T →+
    Additive (rayCoefficientClass B T).ker :=
  AddMonoidHom.mk' (fun x ↦
    let a : Kˣ := x.val.toMul.val
    have ha : a ∈ (B : Set (FinPlace K)).unit K :=
      fun w hw ↦ (New.BrumerStark.ordAt_eq_zero_iff w a).mp (x.property w hw)
    let y : rayCoefficientIdeles B T :=
      ⟨IdeleGroup.unitEmbedding (𝓞 K) K a, (principal_mem_finiteRayConditions_iff B T a).mpr ⟨ha, x.val.toMul.property⟩⟩
    Additive.ofMul (⟨y, (QuotientGroup.eq_one_iff y.val).mpr ⟨a, rfl⟩⟩ : (rayCoefficientClass B T).ker))
    (fun x y ↦ congrArg Additive.ofMul (Subtype.ext (Subtype.ext
      (map_mul (IdeleGroup.unitEmbedding (𝓞 K) K) x.val.toMul.val y.val.toMul.val))))

/-- Reading the unique generator of a principal coefficient idèle identifies
the kernel with the receiver's S-units. -/
def sUnitDiagonalEquiv : New.BrumerStark.sUnits K B T ≃ₗ[ℤ]
    Additive (rayCoefficientClass B T).ker :=
  LinearEquiv.ofBijective (sUnitDiagonal B T).toIntLinearMap <| by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact diagonal_injective (congrArg (fun t : Additive (rayCoefficientClass B T).ker ↦ t.toMul.val.val) h)
    · intro y
      obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff y.toMul.val.val).mp y.toMul.property
      have hm : principalIdele a ∈ rayIdeleSubgroup K B T := by
        change finitePart K (IdeleGroup.unitEmbedding (𝓞 K) K a) ∈ _
        rw [ha]
        exact y.toMul.val.property
      obtain ⟨hB, hT⟩ := (principal_mem_finiteRayConditions_iff B T a).mp hm
      let x : New.BrumerStark.sUnits K B T :=
        ⟨Additive.ofMul ⟨a,hT⟩, fun w hw ↦ (New.BrumerStark.ordAt_eq_zero_iff w a).mpr (hB w hw)⟩
      exact ⟨x, congrArg Additive.ofMul (Subtype.ext (Subtype.ext ha))⟩

/-- In particular the principal kernel is a finitely generated abelian group,
including when some exceptional primes also carry a smoothing condition. -/
theorem finite_rayCoefficient_kernel : Module.Finite ℤ (Additive (rayCoefficientClass B T).ker) := by
  let f : New.BrumerStark.sUnits K B T →+ Additive ((B : Set (FinPlace K)).unit K) :=
    AddMonoidHom.mk' (fun x ↦ Additive.ofMul ⟨x.val.toMul.val,
      fun w hw ↦ (New.BrumerStark.ordAt_eq_zero_iff w _).mp (x.property w hw)⟩) (fun _ _ ↦ rfl)
  have hf : Function.Injective f := fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.toMul.val) h))
  have := (New.SUnit.dirichlet_unit_theorem B.finite_toSet).1
  have := Module.Finite.of_injective f.toIntLinearMap hf
  exact Module.Finite.of_surjective (sUnitDiagonalEquiv B T).toLinearMap (sUnitDiagonalEquiv B T).surjective

/-- Finite generation on the very S-unit group used in the transpose. -/
theorem finite_smoothed_sUnits : Module.Finite ℤ (New.BrumerStark.sUnits K B T) := by
  have := finite_rayCoefficient_kernel B T
  exact Module.Finite.of_surjective (sUnitDiagonalEquiv B T).symm.toLinearMap (sUnitDiagonalEquiv B T).symm.surjective

/-- A torsion-free smoothing group gives a free integral S-unit lattice. -/
theorem free_smoothed_sUnits
    (ht : ∀ x : New.BrumerStark.smoothUnits K T, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) :
    Module.Free ℤ (New.BrumerStark.sUnits K B T) := by
  have := finite_smoothed_sUnits B T
  have : Module.IsTorsionFree ℤ (New.BrumerStark.sUnits K B T) := Module.IsTorsionFree.of_smul_eq_zero <| by
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    have hnat : n.natAbs • x = 0 := natAbs_nsmul_eq_zero.mpr hx
    exact Subtype.ext (congrArg Additive.ofMul (ht x.val.toMul n.natAbs (Int.natAbs_pos.mpr hn)
      (congrArg (fun a : New.BrumerStark.sUnits K B T ↦ a.val.toMul) hnat)))
  infer_instance

end New.OddPart.RitterWeiss.Tate
