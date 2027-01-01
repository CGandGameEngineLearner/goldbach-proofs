import OpenExtension125
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable [FiniteDimensional ℂ V]
theorem unit_image {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {T : End ℂ V} (h : UnitRoots T) (f : End ℂ V →ₐ[ℂ] End ℂ W) : UnitRoots (f T) := by
  intro x hx z he
  have e : (f T).HasEigenvalue z := End.hasEigenvalue_of_hasEigenvector
    (show (f T).HasEigenvector z x from ⟨End.mem_eigenspace_iff.mpr he,hx⟩)
  have u : T.HasEigenvalue z := End.HasEigenvalue.of_mem_spectrum
    (AlgHom.spectrum_apply_subset f T (End.hasEigenvalue_iff_mem_spectrum.mp e))
  obtain ⟨y,hy,hn⟩ := u.exists_hasEigenvector
  exact h y hn z (End.mem_eigenspace_iff.mp hy)

theorem unit_product {S T : End ℂ V} (h : Commute S T)
    (hs : UnitRoots S) (ht : UnitRoots T) : UnitRoots (S*T) := by
  intro x hx z he
  let E := (S*T).eigenspace z
  have hm : ∀ y ∈ E, T y ∈ E := by
    intro y hy
    have hc : Commute (S*T) T := h.mul_left (Commute.refl T)
    rw [End.mem_eigenspace_iff,← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,
      End.mem_eigenspace_iff.mp hy,map_smul]
  let _ : Nontrivial E := ⟨⟨⟨x,End.mem_eigenspace_iff.mpr he⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (T.restrict hm)
  obtain ⟨y,hy,hn⟩ := ha.exists_hasEigenvector
  have hy' : T y.val = a • y.val := congrArg Subtype.val (End.mem_eigenspace_iff.mp hy)
  have ne : y.val ≠ 0 := fun e => hn (Subtype.ext e)
  have hu := ht _ ne _ hy'
  have na : a ≠ 0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have e : (S*T) y.val = z • y.val := End.mem_eigenspace_iff.mp y.property
  rw [mul_apply_eq_comp,hy',map_smul] at e
  have r := hs _ ne (a⁻¹*z) (by rw [mul_smul,← e,inv_smul_smul₀ na])
  simpa [norm_mul,hu] using r

theorem tensor_roots {T : End ℂ V} (h : UnitRoots T) : UnitRoots (TensorProduct.map T T) := by
  rw [← side_mul]
  exact unit_product (sides_commute T T) (unit_image h sideL) (unit_image h sideR)

#print axioms tensor_roots
