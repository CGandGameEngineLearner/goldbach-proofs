import InertiaCover124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Field Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {v : Place F} {ℓ : ℕ} [Fact ℓ.Prime]
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

open IntermediateField
theorem galois_cover (H : Subgroup p.frame.degree.ker)
    (ho : IsOpen (H : Set p.frame.degree.ker)) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ a : p.frame.degree.ker, p.toGlobal a.val ∈ E.fixingSubgroup → a ∈ H := by
  obtain ⟨M,hm,_,he⟩ := inertia_cover p H ho
  obtain ⟨hf,hs⟩ := OrbitField.sep_finite M
  let E := normalClosure F (OrbitField.sepPart M) (AlgebraicClosure F)
  have le : OrbitField.sepPart M ≤ E := le_normalClosure _
  refine ⟨E,inferInstance,inferInstance,?_⟩
  intro a ha
  apply he
  rw [← OrbitField.sep_fixes M]
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  exact fun x hx => ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ha) x (le hx)

theorem frob_cover_power (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsGalois F E] :
    ∃ d : ℕ, 0 < d ∧ (p.toGlobal p.geometricFrob)^d ∈ E.fixingSubgroup := by
  let f := AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F) E
  let a := p.toGlobal p.geometricFrob
  let d := orderOf (f a)
  refine ⟨d,orderOf_pos _,?_⟩
  have h : f (a^d) = 1 := (map_pow f a d).trans (pow_orderOf_eq_one _)
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  have t := (a^d).restrictNormal_commutes E (⟨x,hx⟩ : E)
  exact t.symm.trans (congrArg (algebraMap E (AlgebraicClosure F)) (DFunLike.congr_fun h _))

#print axioms galois_cover
#print axioms frob_cover_power
