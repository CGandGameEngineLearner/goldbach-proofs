
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.FunctionFieldOpenWeil
import Mathlib.FieldTheory.SeparableDegree


open scoped LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace



noncomputable section
namespace LFInfra.LocalGlobalWild

open FunctionFieldWeilProjection AbsoluteInertia ValuationOrbit IsLocalRing
open WeilGroupDegree FunctionFieldOpenWeil
open scoped Pointwise

variable {k l F E : Type} [Field k] [Field l] [Field F] [Field E]
  [Algebra k F] [Algebra l E] [Algebra F E]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- The identification is a choice. All comparisons below allow every such choice. -/
structure Closures (F E : Type) [Field F] [Field E] [Algebra F E] where
  e : SeparableClosure E ≃+* SeparableClosure F
  fixes : ∀ x, e (algebraMap E _ (algebraMap F E x)) = algebraMap F _ x

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def chooseClosures (F E : Type) [Field F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] : Closures F E := by
  letI : Algebra F (SeparableClosure E) :=
    ((algebraMap E (SeparableClosure E)).comp (algebraMap F E)).toAlgebra
  letI : IsScalarTower F E (SeparableClosure E) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsSepClosure F (SeparableClosure E) :=
    ⟨inferInstance,Algebra.IsSeparable.trans F E _⟩
  let a := IsSepClosure.equiv F (SeparableClosure E) (SeparableClosure F)
  exact ⟨a.toRingEquiv, a.commutes⟩

variable (v : GlobalFunctionFieldPlace k F) (w : GlobalFunctionFieldPlace l E)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def Lies := ∀ x : F, algebraMap F E x ∈ w.valSubring ↔ x ∈ v.valSubring

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def residualMap (h : Lies v w) : v.residueField →+* w.residueField := by
  let i : v.valSubring →+* w.valSubring :=
    ((algebraMap F E).comp v.valSubring.subtype).codRestrict w.valSubring.toSubring
      fun x => (h _).mpr x.property
  haveI : IsLocalHom i := by
    constructor
    intro x hx
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
    have hxy : algebraMap F E x.val * y.val = 1 := congrArg Subtype.val hy
    have ne := left_ne_zero_of_mul_eq_one hxy
    have xi : x.val⁻¹ ∈ v.valSubring := by
      apply (h _).mp
      rw [map_inv₀, inv_eq_of_mul_eq_one_right hxy]
      exact y.property
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,xi⟩,Subtype.ext
      (mul_inv_cancel₀ (fun hz => ne (by rw [hz,map_zero])))⟩
  exact ResidueField.map i

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- Relative residue degree for the map induced by the place extension. -/
def residueIndex (h : Lies v w) : ℕ :=
  let _ := (residualMap v w h).toAlgebra
  Module.finrank v.residueField w.residueField

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem residueIndex_spec (h : Lies v w) [Finite w.residueField] :
    0 < residueIndex v w h ∧
      Nat.card w.residueField = Nat.card v.residueField ^ residueIndex v w h := by
  let := (residualMap v w h).toAlgebra
  exact ⟨Module.finrank_pos, Module.natCard_eq_pow_finrank⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem residueDegree [Algebra (RatFunc l) E] (h : Lies v w) (he : IsGlobalFunctionField l E) :
    ∃ n : ℕ, 0 < n ∧ Nat.card w.residueField = Nat.card v.residueField ^ n := by
  have := he.1
  have := finiteDimensional_residueField w he
  have : Finite w.residueField := Module.finite_of_finite l
  exact ⟨_, residueIndex_spec v w h⟩

namespace Closures
variable (c : Closures F E)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def res : Absolute E →* Absolute F where
  toFun g := {
    (c.e.symm.trans g.toRingEquiv).trans c.e with
    commutes' := fun x => by
      change c.e (g (c.e.symm (algebraMap F _ x))) = _
      rw [← c.fixes,c.e.symm_apply_apply,g.commutes] }
  map_one' := by apply AlgEquiv.ext; intro x; exact c.e.apply_symm_apply x
  map_mul' g a := by
    apply AlgEquiv.ext; intro x
    change c.e (g (a _)) = c.e (g (c.e.symm (c.e (a _))))
    rw [c.e.symm_apply_apply]

variable {v w} (h : Lies v w) (B : Above w)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def below (c : Closures F E) (h : Lies v w) (B : Above w) : Above v :=
  ⟨B.val.comap c.e.symm.toRingHom,fun x => by
    change c.e.symm (algebraMap F _ x) ∈ B.val ↔ _
    rw [← c.fixes, c.e.symm_apply_apply, B.property,h x]⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def localEquiv (c : Closures F E) (h : Lies v w) (B : Above w) :
    B.val ≃+* (c.below h B).val where
  toFun x := ⟨c.e x.val,by
    change c.e.symm (c.e _) ∈ B.val
    rw [c.e.symm_apply_apply]
    exact x.property⟩
  invFun y := ⟨c.e.symm y.val,y.property⟩
  left_inv x := Subtype.ext (c.e.symm_apply_apply _)
  right_inv y := Subtype.ext (c.e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul c.e x.val y.val)
  map_add' x y := Subtype.ext (map_add c.e x.val y.val)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def decomp (c : Closures F E) (h : Lies v w) (B : Above w)
    (s : B.val.decompositionSubgroup E) : (c.below h B).val.decompositionSubgroup F :=
  ⟨c.res s.val, by
    apply MulAction.mem_stabilizer_iff.mpr
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
    change c.e.symm (c.e (s.val⁻¹ (c.e.symm x))) ∈ B.val ↔ c.e.symm x ∈ B.val
    rw [c.e.symm_apply_apply]
    change s.val⁻¹ • (c.e.symm x) ∈ B.val ↔ _
    rw [← ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      show s.val • B.val = B.val from s.property]⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem residue_action (s : B.val.decompositionSubgroup E) (z : ResidueField B.val) :
    c.decomp h B s • ResidueField.mapEquiv (c.localEquiv h B) z =
      ResidueField.mapEquiv (c.localEquiv h B) (s • z) := by
  obtain ⟨x,rfl⟩ := residue_surjective z
  let i := c.localEquiv h B
  have : IsLocalHom i.toRingHom := IsLocalHom.of_surjective i.toRingHom i.surjective
  have he (y : B.val) : ResidueField.mapEquiv i (residue _ y) = residue _ (i y) :=
    ResidueField.map_residue i.toRingHom y
  rw [← ResidueField.residue_smul, he, he, ← ResidueField.residue_smul]
  apply congrArg (IsLocalRing.residue _)
  apply Subtype.ext
  change c.e (s.val (c.e.symm (c.e x.val))) = c.e (s.val x.val)
  rw [c.e.symm_apply_apply]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem restrict_inert {g : Absolute E} (hg : g ∈ inertia B.val) :
    c.res g ∈ inertia (c.below h B).val := by
  obtain ⟨s,hs,rfl⟩ := hg
  refine ⟨c.decomp h B s,MonoidHom.mem_ker.mpr ?_,rfl⟩
  apply RingEquiv.ext
  intro z
  obtain ⟨y,rfl⟩ := (ResidueField.mapEquiv (c.localEquiv h B)).surjective z
  have hy : s • y = y := DFunLike.congr_fun (MonoidHom.mem_ker.mp hs) y
  exact (c.residue_action h B s y).trans (congrArg _ hy)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem restrict_frob (s : B.val.decompositionSubgroup E) (hs : IsGeometricFrob w B s)
    (z : ResidueField (c.below h B).val) :
    (c.decomp h B s)⁻¹ • z = z ^ Nat.card w.residueField := by
  obtain ⟨y,rfl⟩ := (ResidueField.mapEquiv (c.localEquiv h B)).surjective z
  have hi : (c.decomp h B s)⁻¹ = c.decomp h B s⁻¹ :=
    Subtype.ext (map_inv c.res s.val).symm
  rw [hi,c.residue_action,hs,map_pow]

end Closures

end LFInfra.LocalGlobalWild
end
