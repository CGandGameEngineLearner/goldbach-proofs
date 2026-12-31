
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.GroupTheory.QuotientGroup.Defs


/-! Finite systems of representatives for compact sets modulo open additive subgroups. -/

namespace LFInfra.TateFourier

variable {F : Type*} [AddCommGroup F]

/-- A section of the image of `U` in the additive quotient by `B c`. -/
structure Residues (B : ℤ → AddSubgroup F) (U : Set F) (c : ℤ) (R : Finset F) : Prop where
  unit : ∀ a ∈ R, a ∈ U
  cover : ∀ x ∈ U, ∃ a ∈ R, x - a ∈ B c
  uniq : ∀ a ∈ R, ∀ b ∈ R, a - b ∈ B c → a = b

variable {B : ℤ → AddSubgroup F} {U : Set F} {c : ℤ}

/-- Compactness gives a finite subcover, then taking a section removes duplicates. -/
theorem exists_residues [TopologicalSpace F] [IsTopologicalAddGroup F]
    (hc : IsCompact U) (ho : IsOpen (B c : Set F)) : ∃ R, Residues B U c R := by
  let V := fun a : F => {x | x - a ∈ B c}
  have hv : ∀ a ∈ U, IsOpen (V a) := fun a _ =>
    ho.preimage (continuous_id.sub continuous_const)
  have hu : U ⊆ ⋃ a ∈ U, V a := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, show x - x ∈ B c by simp⟩
  obtain ⟨s, hs, hfin, hcover⟩ := hc.elim_finite_subcover_image hv hu
  let q := QuotientAddGroup.mk' (B c)
  have hsur : Set.SurjOn q s (q '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨a, ha, (QuotientAddGroup.eq_iff_sub_mem.mpr hxa).symm⟩
  obtain ⟨t, ht, hi, he⟩ := hsur.exists_subset_injOn_image_eq
  obtain ⟨R, rfl⟩ := (hfin.subset ht).exists_finset_coe
  refine ⟨R, fun _ ha => hs (ht ha), ?_, fun _ ha _ hb h => hi ha hb ?_⟩
  · intro x hx
    have hmem : q x ∈ q '' (R : Set F) := he.symm ▸ Set.mem_image_of_mem q hx
    obtain ⟨a, ha, hxa⟩ := hmem
    exact ⟨a, ha, QuotientAddGroup.eq_iff_sub_mem.mp hxa.symm⟩
  · exact QuotientAddGroup.eq_iff_sub_mem.mpr h

end LFInfra.TateFourier
