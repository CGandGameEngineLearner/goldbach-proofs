
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Gallery
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.PanelFactor
import Mathlib.LinearAlgebra.Isomorphisms

namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
namespace Building
open IsLocalRing Submodule Module
open scoped Pointwise
variable [IsFractionRing R F]
theorem uniform_smul (hp : Irreducible π) (x : Fin n → F) : uniform F hp • x = π • x := by
  ext i
  simp [uniform,Units.smul_def,Algebra.smul_def]

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The frame is only used to choose coordinates on the residue vector space. -/
def localFrame (L : Full n R F) : L.val ≃ₗ[R] (Fin n → R) := by
  have := L.property
  have := IsLattice.free F L.val
  have := IsLattice.finite F L.val
  exact (finBasisOfFinrankEq R L.val (rank_lattice L)).equivFun

def reduceLattice (L : Full n R F) : L.val →ₛₗ[residue R] (Fin n → (ResidueField R)) where
  toFun x i := residue R (localFrame L x i)
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

theorem reduction_surjective (L : Full n R F) : Function.Surjective (reduceLattice L) := by
  intro x
  choose f hf using fun i => residue_surjective (x i)
  refine ⟨(localFrame L).symm f,?_⟩
  funext i
  change residue R (localFrame L ((localFrame L).symm f) i) = _
  rw [LinearEquiv.apply_symm_apply, hf]

variable (hp : Irreducible π) (L : Full n R F)

include hp in
theorem reduction_zero (x : L.val) :
    reduceLattice L x = 0 ↔ ∃ y : L.val, π • y = x := by
  constructor
  · intro h
    have h' (i : Fin n) : π ∣ localFrame L x i := by
      rw [← Ideal.mem_span_singleton, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hp,
        ← residue_eq_zero_iff]
      exact congrFun h i
    choose f hf using h'
    refine ⟨(localFrame L).symm f,(localFrame L).injective ?_⟩
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact funext fun i => (hf i).symm
  · rintro ⟨y,rfl⟩
    have hπ : residue R π = 0 := by
      rw [residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hp,
        Ideal.mem_span_singleton]
    rw [map_smulₛₗ,hπ,zero_smul]

theorem reduction_ker :
    (reduceLattice L).ker = (uniform F hp • L.val).comap L.val.subtype := by
  ext x
  rw [LinearMap.mem_ker,reduction_zero hp,mem_comap]
  change _ ↔ ∃ y ∈ L.val, uniform F hp • y = x.val
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,y.prop,uniform_smul hp y.val⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨⟨y,hy⟩,Subtype.ext ((uniform_smul hp y).symm.trans h)⟩

/-- The first isomorphism theorem, with the scalar action on the target via residue. -/
def quotientCoordinates :
    (L.val ⧸ (uniform F hp • L.val).comap L.val.subtype) ≃ₗ[R] (Fin n → (ResidueField R)) := by
  let f : L.val →ₗ[R] (Fin n → (ResidueField R)) :=
    { toFun := reduceLattice L
      map_add' := map_add _
      map_smul' := fun a x => (reduceLattice L).map_smulₛₗ a x }
  have h : f.ker = (uniform F hp • L.val).comap L.val.subtype := reduction_ker hp L
  rw [← h]
  exact f.quotKerEquivOfSurjective (reduction_surjective L)

/-- Reduction identifies the entire interval of intermediate lattices
with the subspaces of the residue vector space, preserving strict inclusions. -/
def residueInterval :
    Set.Icc (uniform F hp • L.val) L.val ≃o Submodule (ResidueField R) (Fin n → (ResidueField R)) where
  toFun A := (A.val.comap L.val.subtype).map (reduceLattice L)
  invFun W := ⟨(W.comap (reduceLattice L)).map L.val.subtype,by
    refine ⟨?_,map_subtype_le _ _⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (show ∃ y ∈ L.val, uniform F hp • y = x from hx)
    refine ⟨π • (⟨y,hy⟩ : L.val),?_,(uniform_smul hp y).symm⟩
    change reduceLattice L (π • (⟨y,hy⟩ : L.val)) ∈ W
    rw [(reduction_zero hp L _).mpr ⟨⟨y,hy⟩,rfl⟩]
    exact W.zero_mem⟩
  left_inv A := by
    apply Subtype.ext
    dsimp only
    rw [comap_map_eq_self (show (reduceLattice L).ker ≤ A.val.comap L.val.subtype by
      rw [reduction_ker hp]; exact comap_mono A.prop.1),map_comap_subtype,inf_eq_right.mpr A.prop.2]
  right_inv W := by
    dsimp only
    rw [comap_map_eq_of_injective L.val.subtype_injective,
      map_comap_eq_of_surjective (reduction_surjective L)]
  map_rel_iff' := by
    intro A B
    change (A.val.comap L.val.subtype).map (reduceLattice L) ≤
      (B.val.comap L.val.subtype).map (reduceLattice L) ↔ A.val ≤ B.val
    rw [map_le_iff_le_comap, comap_map_eq_self (show (reduceLattice L).ker ≤
      B.val.comap L.val.subtype by rw [reduction_ker hp]; exact comap_mono B.prop.1),
      ← map_le_iff_le_comap, map_comap_subtype, inf_eq_right.mpr A.prop.2]

end Building
end
end LanglandsGroups.HigherRankBT
