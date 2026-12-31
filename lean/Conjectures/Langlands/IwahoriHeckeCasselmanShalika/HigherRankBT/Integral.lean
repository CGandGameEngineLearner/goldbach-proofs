
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Faces
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.PanelFactor
import Mathlib.LinearAlgebra.Matrix.Block



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

open IsLocalRing
variable [IsDomain R] [IsDiscreteValuationRing R]

/-- Entrywise reduction of an integral change of basis. -/
def reduction (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) :
    G n R →* G n (ResidueField R) :=
  GeneralLinearGroup.map (residue R)

theorem reduction_inv {α : Type*} [LinearOrder α] (g : G n R) (b : Fin n → α)
    (h : (reduction R n g).val.BlockTriangular b) :
    (reduction R n g⁻¹).val.BlockTriangular b := by
  let := (reduction R n g).invertible
  rw [map_inv, GeneralLinearGroup.coe_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular h

/-- The standard Iwahori as an integral subgroup, defined entirely over the
valuation ring by pulling back the upper triangular matrices. -/
def integralIwahori (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (n : ℕ) : Subgroup (G n R) where
  carrier := {g | (reduction R n g).val.IsUpperTriangular}
  one_mem' := by
    change (reduction R n 1).val.IsUpperTriangular
    rw [map_one,Units.val_one]
    exact Matrix.blockTriangular_one
  mul_mem' := by
    intro g h hg hh
    change (reduction R n (g * h)).val.IsUpperTriangular
    rw [map_mul,Units.val_mul]
    exact Matrix.BlockTriangular.mul hg hh
  inv_mem' := by
    intro g hg
    exact reduction_inv g id hg

theorem mem_integralIwahori (g : G n R) :
    g ∈ integralIwahori R n ↔ ∀ i j, j < i → residue R (g.val i j) = 0 := by
  exact ⟨fun h i j hij => @h i j hij,fun h _ _ hij => h _ _ hij⟩

include hp in
theorem cut_level_iff (k i j : Fin n) (r : R) :
    Level π (cut k.val i - cut k.val j) ((algebraMap R F) r) ↔
    (cut k.val j < cut k.val i → residue R r = 0) := by
  by_cases h : cut k.val j < cut k.val i
  · have e : cut k.val i - cut k.val j = 1 := by
      unfold cut at *
      split_ifs at * <;> omega
    rw [e,imp_iff_right h]
    simpa using deeper_iff (F := F) hp 0 r
  · have hi : Level π 0 ((algebraMap R F) r) := ⟨r,by simp⟩
    exact iff_of_true (hi.mono hp (sub_nonpos.mpr (le_of_not_gt h)))
      (fun h' => (h h').elim)

/-- Exact residue block conditions for all standard integral parahorics.
Each retained index remembers the corresponding prefx subspace. -/
theorem parahoric_iff (J : Set (Fin n)) (g : G n R) :
    g ∈ parahoric F hp J ↔
      ∀ k ∈ J, (reduction R n g).val.BlockTriangular (cut k.val) := by
  change embed F g ∈ faceFix hp F J ↔ _
  rw [faceFix_criterion]
  constructor
  · intro h k hk i j hij
    exact (cut_level_iff (F := F) hp k i j _).mp
      (h k hk (embed F g) (Set.mem_insert _ _) i j) hij
  · intro h k hk b hb i j
    rcases hb with rfl|hb
    · apply (cut_level_iff (F := F) hp k i j (g.val i j)).mpr
      exact fun hij => h k hk hij
    · rw [Set.mem_singleton_iff] at hb
      rw [hb,← map_inv]
      apply (cut_level_iff (F := F) hp k i j ((g⁻¹).val i j)).mpr
      exact fun hij => reduction_inv g _ (h k hk) hij

theorem integralIwahori_eq :
    integralIwahori R n = parahoric F hp (Set.univ : Set (Fin n)) := by
  ext g
  rw [mem_integralIwahori,parahoric_iff]
  constructor
  · intro h k _ i j hij
    exact h i j (by unfold cut at hij; split_ifs at hij <;> omega)
  · intro h i j hij
    let k : Fin n := ⟨n-1-j.val,by omega⟩
    exact h k (Set.mem_univ _) (show cut k.val j < cut k.val i by
      simp only [cut,k]; split_ifs <;> omega)

theorem iw_embed (g : G n R) :
    embed F g ∈ iw π F n hp ↔ g ∈ integralIwahori R n := by
  rw [iw_eq_faceFix,integralIwahori_eq (F := F) hp]
  rfl

theorem iw_image :
    (integralIwahori R n).map (embed F) = iw π F n hp := by
  ext a
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (iw_embed hp g).mpr hg
  · intro ha
    obtain ⟨g,hg⟩ := lattice_eq.mp (iw_lattice hp ha)
    rw [one_mul] at hg
    subst a
    exact ⟨g,(iw_embed hp g).mp ha,rfl⟩

end
end LanglandsGroups.HigherRankBT.Building

