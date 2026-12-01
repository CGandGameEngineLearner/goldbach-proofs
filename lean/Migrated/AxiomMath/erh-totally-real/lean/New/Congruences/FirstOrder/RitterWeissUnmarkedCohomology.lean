import New.Congruences.FirstOrder.RitterWeissUnmarkedUnits
import Lib.ClassField.Local.LocalFundamentalClass

/-! # Cohomology of the unmarked local idèle coordinates

On restriction to a subgroup of a decomposition group, take its fixed
field. The same local group is the full decomposition group over that
field. An unramified prime stays unramified there, so local class
formation computes both cohomology groups of the actual residual action. -/

noncomputable section
set_option maxHeartbeats 150000
namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped NumberField.AdeleRing DiscreteCoefficients Classical
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
variable (w : FinPlace K)
local notation "G" => K ≃ₐ[F] K
local notation "D" => MulAction.stabilizer G (Sum.inl w : RWPlace K)
variable (P : Subgroup (MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl w : RWPlace K)))
local notation "L" => IntermediateField.fixedField (Subgroup.map (Subgroup.subtype D) P)
private local instance : NumberField L :=
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  ⟨⟩

private abbrev fixedGroupEquiv : (K ≃ₐ[L] K) ≃* P :=
  ((L).fixingSubgroupEquiv.symm.trans
    (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField (P.map (D).subtype)))).trans
    (Subgroup.equivMapOfInjective P (D).subtype Subtype.val_injective).symm

omit [IsGalois F K] in
private theorem fixedGroupEquiv_val (g : K ≃ₐ[L] K) :
    ((fixedGroupEquiv w P g).val : G) = g.restrictScalars F := by
  let e := Subgroup.equivMapOfInjective P (D).subtype Subtype.val_injective
  exact congrArg Subtype.val (e.apply_symm_apply
    ((MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField (P.map (D).subtype)))
      ((L).fixingSubgroupEquiv.symm g)))

private def fixedLocalEquiv : New.finDecompGal L w ≃* P where
  toFun g := fixedGroupEquiv w P g.val
  invFun g := ⟨(fixedGroupEquiv w P).symm g, by
    have hg := (toFormationStabilizer (F := F) (.inl w) g.val).property
    change w.comap ((g.val : G).toRingHom) = w at hg
    have he := fixedGroupEquiv_val w P ((fixedGroupEquiv w P).symm g)
    rw [MulEquiv.apply_symm_apply] at he
    rw [he] at hg
    exact hg⟩
  left_inv _ := Subtype.ext (MulEquiv.symm_apply_apply ..)
  right_inv _ := MulEquiv.apply_symm_apply ..
  map_mul' g h := map_mul (fixedGroupEquiv w P) g.val h.val

omit [IsGalois F K] in
private theorem fixedLocal_unramified (hu : w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    w.asIdeal.ramificationIdx (𝓞 L) = 1 := by
  let : w.asIdeal.LiesOver (w.below L).asIdeal := ⟨rfl⟩
  rw [Ideal.ramificationIdx_tower (R := 𝓞 F) (w.below L).asIdeal w.asIdeal] at hu
  exact (mul_eq_one.mp hu).2

variable (B : Finset (FinPlace K)) (T : Set (FinPlace K))
  (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
  (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
variable (hwB : w ∉ B) (hwT : w ∉ T)
local notation "W" => residualUnits B (rayIdeleSubgroup K B T)
local notation "U" => Additive (auxiliaryUnitsAt w W)
local notation "ρ" => auxiliaryUnitRep (F := F) w W (nativeResidual_stable B T hB hT)
local notation "coords" => MulEquiv.toAdditive (unmarkedUnitEquiv w B T hwB hwT)
local notation "e" => fixedLocalEquiv w P
local notation "V" => New.finCompletionIntUnitsModule L w

private abbrev fixedUnitAct (g : New.finDecompGal L w) (x : Additive (LocInt w)ˣ) : Additive (LocInt w)ˣ :=
  (V).ρ g x

private theorem fixedUnit_action (g : New.finDecompGal L w) (x : U) :
    coords (ρ ((e) g).val x) = fixedUnitAct w P g (coords x) := by
  rw [unmarkedUnitEquiv_action w B T hB hT hwB hwT]
  have he : toFormationStabilizer (F := F) (.inl w) ((e) g).val = New.finDecompGalTowerIncl F L w g :=
    Subtype.ext (fixedGroupEquiv_val w P g.val)
  rw [he]
  rfl

include hwB hwT in
/-- Every one-cocycle for a subgroup acting on the physical unmarked units
is the coboundary of an element of those same units. -/
theorem unmarkedUnits_h1 (hu : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (z : P → U) (hz : ∀ g h, z (g*h) = z g + ρ g.val (z h)) :
    ∃ m : U, ∀ g : P, z g = ρ g.val m - m := by
  let f : New.Z1 (V).ρ := ⟨fun g ↦ coords (z ((e) g)), continuous_of_discreteTopology, fun g h ↦ by
    change coords (z ((e) (g*h))) = coords (z ((e) g)) + fixedUnitAct w P g (coords (z ((e) h)))
    rw [map_mul, hz, map_add, fixedUnit_action w P B T hB hT hwB hwT]⟩
  obtain ⟨m, hm⟩ := New.isTrivialH1_finCompletionIntUnitsModule L (fixedLocal_unramified w P hu) f
  let m₀ : Additive (LocInt w)ˣ := m
  refine ⟨(coords).symm m₀, fun g ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (e).surjective g
  apply (coords).injective
  rw [map_sub, fixedUnit_action w P B T hB hT hwB hwT, (coords).apply_symm_apply m₀]
  exact hm s

private theorem eq_of_cocycle_zero {A : Type*} [AddCommGroup A] {a b c d : A}
    (h : d - a + b - c = 0) : a = b - c + d := by
  calc a = b - c + d - (d - a + b - c) := by abel
       _ = _ := by rw [h, sub_zero]

include hwB hwT in
/-- Every two-cocycle on the same restricted unmarked coordinate has an
integral-unit primitive. -/
theorem unmarkedUnits_h2 (hu : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (u : P × P → U) (hu' : ∀ g h k : P, ρ g.val (u (h,k)) - u (g*h,k) + u (g,h*k) - u (g,h) = 0) :
    ∃ c : P → U, ∀ g h : P, u (g,h) = ρ g.val (c h) - c (g*h) + c g := by
  let f : New.Z2 (V).ρ := ⟨fun t ↦ coords (u ((e) t.1,(e) t.2)), continuous_of_discreteTopology, fun g h k ↦ by
    change coords (u ((e) (g*h),(e) k)) = coords (u ((e) g,(e) (h*k))) - coords (u ((e) g,(e) h)) +
      fixedUnitAct w P g (coords (u ((e) h,(e) k)))
    rw [map_mul, map_mul, ← fixedUnit_action w P B T hB hT hwB hwT, ← map_sub, ← map_add]
    apply congrArg coords
    exact eq_of_cocycle_zero (hu' ((e) g) ((e) h) ((e) k))⟩
  let := New.subsingleton_H2_finCompletionIntUnitsModule L (fixedLocal_unramified w P hu)
  have hzero : (Submodule.Quotient.mk f : (V).H2) = 0 := Subsingleton.elim _ _
  obtain ⟨a, -, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hzero
  let a₀ (s : New.finDecompGal L w) : Additive (LocInt w)ˣ := a s
  refine ⟨fun g ↦ (coords).symm (a₀ ((e).symm g)), fun g h ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (e).surjective g
  obtain ⟨t, rfl⟩ := (e).surjective h
  apply (coords).injective
  simp only [← map_mul, MulEquiv.symm_apply_apply]
  rw [
    map_add, map_sub, fixedUnit_action w P B T hB hT hwB hwT, (coords).apply_symm_apply (a₀ t),
    (coords).apply_symm_apply (a₀ (s*t)), (coords).apply_symm_apply (a₀ s)]
  exact ha s t

end New.OddPart.RitterWeiss.Tate
