import RawBound124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Field Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {v : Place F} {ℓ : ℕ} [Fact ℓ.Prime]
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

theorem inertia_cover (H : Subgroup p.frame.degree.ker)
    (ho : IsOpen (H : Set p.frame.degree.ker)) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧ Normal F E ∧
      ∀ a : p.frame.degree.ker, p.toGlobal a.val ∈ E.fixingSubgroup → a ∈ H := by
  let i : p.A.inertiaSubgroup F → p.frame.degree.ker := fun a => ⟨p.inertiaMap a,rfl⟩
  have hi : Continuous i := by
    apply Continuous.subtype_mk
    change Continuous (fun a : p.A.inertiaSubgroup F => p.inertiaMap a)
    exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  obtain ⟨U,hu,he⟩ := isOpen_induced_iff.mp (ho.preimage hi)
  obtain ⟨S,hs,hs'⟩ := isOpen_induced_iff.mp hu
  have hm : (1 : absoluteGaloisGroup F) ∈ S := by
    change (1 : p.A.decompositionSubgroup F) ∈ Subtype.val ⁻¹' S
    rw [hs']
    change (1 : p.A.inertiaSubgroup F) ∈ Subtype.val ⁻¹' U
    rw [he]
    exact H.one_mem
  obtain ⟨E,hE,hn,h⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) S).mp
    (hs.mem_nhds hm)
  refine ⟨E,hE,hn,?_⟩
  intro a ha
  obtain ⟨b,hb⟩ := (Set.ext_iff.mp p.inertiaRange a.val).mpr a.property
  have e : i b = a := Subtype.ext hb
  rw [← e]
  change b ∈ i ⁻¹' (H : Set p.frame.degree.ker)
  rw [← he,← hs']
  rw [← hb] at ha
  exact h ha

#print axioms inertia_cover
