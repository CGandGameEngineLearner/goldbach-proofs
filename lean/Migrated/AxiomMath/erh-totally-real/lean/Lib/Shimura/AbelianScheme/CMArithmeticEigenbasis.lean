import Lib.Shimura.AbelianScheme.CMTypeSpecialization

/-! # Specializing a full family of CM tangent matrices to one number field -/

noncomputable section
open Matrix Algebra
namespace ERH.CMReduction

/-- If the matrices of a representation over a finite-type ring are
simultaneously conjugate to algebraic complex matrices, one number-field
point has the same conjugacy. The specialized change of basis lies in that
field, also when the family of endomorphisms is infinite. -/
theorem exists_numberField_matrix_specialization {D O J : Type} [CommRing D] [FiniteType ℤ D]
    [Fintype J] [DecidableEq J] (f : D →+* ℂ) (M : O → Matrix J J D) (N : O → Matrix J J ℂ)
    (halg : ∀ a i j, IsAlgebraic ℚ (N a i j)) (U : Matrix J J ℂ) (hu : IsUnit U)
    (commutes : ∀ a, (M a).map f * U = U * N a) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (s : D →+* K) (V : Matrix J J K),
      IsUnit V ∧ ∀ a, ((M a).map (K.val.toRingHom.comp s)) * V.map K.val.toRingHom =
        V.map K.val.toRingHom * N a := by
  classical
  obtain ⟨t, ht⟩ := FiniteType.out (R := ℤ) (A := D)
  let entries (A : Matrix J J ℂ) (ij : J × J) := A ij.1 ij.2
  let g := t.image f ∪ Finset.univ.image (entries U) ∪ Finset.univ.image (entries U⁻¹)
  let R := Algebra.adjoin ℚ (g : Set ℂ)
  have : FiniteType ℚ R := (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  have hR (x : D) : f x ∈ R := by
    have hx : x ∈ Algebra.adjoin ℤ (t : Set D) := ht ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)))
    | algebraMap z => simp
    | add x y _ _ hx hy => exact map_add f x y ▸ R.add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul f x y ▸ R.mul_mem hx hy
  let α := f.codRestrict R hR
  let X : Matrix J J R := of fun i j ↦ ⟨U i j, Algebra.subset_adjoin (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (entries U) (Finset.mem_univ (i,j)))))⟩
  let Y : Matrix J J R := of fun i j ↦ ⟨U⁻¹ i j, Algebra.subset_adjoin
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (entries U⁻¹) (Finset.mem_univ (i,j))))⟩
  let ι := R.val.toRingHom
  have inj : Function.Injective (ι.mapMatrix : Matrix J J R →+* Matrix J J ℂ) := fun A B h ↦
    Matrix.ext fun i j ↦ Subtype.ext (congrFun (congrFun h i) j)
  have hX : ι.mapMatrix X = U := rfl
  have hY : ι.mapMatrix Y = U⁻¹ := rfl
  have unit : IsUnit X := by
    refine ⟨⟨X,Y,inj ?_,inj ?_⟩,rfl⟩
    · rw [map_mul,hX,hY,map_one,U.mul_nonsing_inv (U.isUnit_iff_isUnit_det.mp hu)]
    · rw [map_mul,hX,hY,map_one,U.nonsing_inv_mul (U.isUnit_iff_isUnit_det.mp hu)]
  let diag (a : O) := Y * (α.mapMatrix (M a) * X)
  have diag_eq (a : O) : ι.mapMatrix (diag a) = N a := by
    simp only [diag,map_mul,hY,hX]
    change U⁻¹ * ((M a).map f * U) = N a
    rw [commutes, ← Matrix.mul_assoc, U.nonsing_inv_mul (U.isUnit_iff_isUnit_det.mp hu), one_mul]
  have overR (a : O) : α.mapMatrix (M a) * X = X * diag a := by
    apply inj
    simp only [map_mul, hX, diag_eq]
    exact commutes a
  obtain ⟨K,fin,s,fixed⟩ := exists_specialization_fixing_algebraic_values R.val
  let _ : NumberField K := ⟨⟩
  let b := K.val.toRingHom.comp s
  have fixed_diag (a : O) : b.mapMatrix (diag a) = N a := by
    ext i j
    have hij := congrFun (congrFun (diag_eq a) i) j
    change R.val ((diag a) i j) = N a i j at hij
    exact (fixed _ (hij.symm ▸ halg a i j)).trans hij
  refine ⟨K,inferInstance,s.comp α,s.mapMatrix X,unit.map _,fun a ↦ ?_⟩
  have h := congrArg b.mapMatrix (overR a)
  rw [map_mul, map_mul, fixed_diag] at h
  exact h

end ERH.CMReduction
