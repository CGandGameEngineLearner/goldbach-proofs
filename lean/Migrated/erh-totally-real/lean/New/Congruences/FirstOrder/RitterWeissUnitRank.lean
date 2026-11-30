import New.Congruences.FirstOrder.RitterWeissRayUnitKernel

/-! # The rank of the degree-zero ray-unit lattice

Reduction of an S-unit at the disjoint smoothing places records the exact
finite-index obstruction to the ray condition. Thus smoothing preserves
the integral rank in Dirichlet's S-unit theorem.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped NumberField.AdeleRing

variable {K : Type} [Field K] [NumberField K] (B : Finset (FinPlace K)) (T : Set (FinPlace K))
    (hBT : Disjoint (B : Set (FinPlace K)) T)
private abbrev ordinaryUnits := (B : Set (FinPlace K)).unit K
local notation "U" => ordinaryUnits B
private abbrev residueUnits := (w : T) → (ResField w.val)ˣ
local notation "target" => residueUnits T

include hBT in
private def atUnit (w : T) : U →* (LocInt w.val).unitGroup :=
  (((ideleAt w.val).comp principalIdele).comp (U).subtype).codRestrict _ fun x ↦ by
    apply (Valued.v.mem_unitGroup_iff _ _).mpr
    change Valued.v (algebraMap K (LocField w.val) x.val.val) = 1
    rw [v_algebraMap_eq_valuation]
    exact x.property w.val (fun h ↦ Set.disjoint_left.mp hBT h w.property)

/-- Reduction on all smoothing places on the receiver's field. -/
def sUnitResidues : Additive U →ₗ[ℤ] Additive (target) :=
  (MonoidHom.pi fun w : T ↦ (LocInt w.val).unitGroupToResidueFieldUnits.comp
    (atUnit B T hBT w)).toAdditive.toIntLinearMap

private theorem atUnit_one_iff (w : T) (x : U) :
    (LocInt w.val).unitGroupToResidueFieldUnits (atUnit B T hBT w x) = 1 ↔
    ideleAt w.val (principalIdele x.val) ∈ (LocInt w.val).principalUnitGroup := by
  change atUnit B T hBT w x ∈ (LocInt w.val).unitGroupToResidueFieldUnits.ker ↔ _
  rw [ValuationSubring.ker_unitGroupToResidueFieldUnits]
  rfl

private theorem residueKernel_iff (x : Additive U) :
    sUnitResidues B T hBT x = 0 ↔ x.toMul.val ∈ New.BrumerStark.smoothUnits K T := by
  have hd := principal_mem_finiteRayConditions_iff B T x.toMul.val
  rw [← finiteRayConditions_eq] at hd
  constructor
  · intro hx
    apply (hd.mp _).2
    refine ⟨principalIdele_mem_idelesUnitOff.mpr x.toMul.property, Subgroup.mem_iInf.mpr fun w ↦ ?_⟩
    exact (atUnit_one_iff B T hBT w _).mp (congrFun (congrArg Additive.toMul hx) w)
  · intro hx
    have h := (hd.mpr ⟨x.toMul.property,hx⟩).2
    apply congrArg Additive.ofMul
    funext w
    exact (atUnit_one_iff B T hBT w _).mpr (Subgroup.mem_iInf.mp h w)

/-- The Selmer caller's smoothed group is exactly the kernel of reduction
from ordinary S-units. -/
def sUnitResidueKernelEquiv : New.BrumerStark.sUnits K B T ≃ₗ[ℤ] ker (sUnitResidues B T hBT) where
  toFun x :=
    let y : Additive U := Additive.ofMul ⟨x.val.toMul.val,
      fun w hw ↦ (New.BrumerStark.ordAt_eq_zero_iff w _).mp (x.property w hw)⟩
    ⟨y, (residueKernel_iff B T hBT y).mpr x.val.toMul.property⟩
  invFun y :=
    ⟨Additive.ofMul ⟨y.val.toMul.val,(residueKernel_iff B T hBT y.val).mp y.property⟩,
      fun w hw ↦ (New.BrumerStark.ordAt_eq_zero_iff w _).mpr (y.val.toMul.property w hw)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hBT in
/-- A single positive power sends every ordinary S-unit into the ray
subgroup. Its exponent is the order of the finite product of residue units. -/
theorem exists_smoothed_power (hT : T.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : (B : Set (FinPlace K)).unit K,
      ∃ y : New.BrumerStark.sUnits K B T, y.val.toMul.val = x.val ^ n := by
  have := hT.fintype
  let n := Nat.card (Additive (target))
  refine ⟨n, Nat.card_pos, fun x ↦ ?_⟩
  let r := sUnitResidues B T hBT
  have hx : n • Additive.ofMul x ∈ ker r := by
    change r (n • Additive.ofMul x) = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  exact ⟨(sUnitResidueKernelEquiv B T hBT).symm ⟨_, hx⟩, rfl⟩

include hBT in
/-- Exact rank of the diagonal S-unit kernel of the arithmetic presentation. -/
theorem finrank_smoothed_sUnits (hT : T.Finite) :
    Module.finrank ℤ (New.BrumerStark.sUnits K B T) + 1 = B.card + Fintype.card (InfinitePlace K) := by
  let r := sUnitResidues B T hBT
  have := hT.fintype
  have h0 : Module.finrank ℤ r.range = 0 :=
    (isAddTorsion_iff_isTorsion_int.mp (isAddTorsion_of_finite (G := r.range))).finrank_eq_zero
  obtain ⟨hU,hRank⟩ := New.SUnit.dirichlet_unit_theorem B.finite_toSet
  have h := (ker r).finrank_quotient_add_finrank
  rw [r.quotKerEquivRange.finrank_eq, h0, zero_add] at h
  rw [(sUnitResidueKernelEquiv B T hBT).finrank_eq, h]
  simpa using hRank

end New.OddPart.RitterWeiss.Tate
