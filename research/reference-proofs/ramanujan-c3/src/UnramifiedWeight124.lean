import CoverWeight124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Field Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {v : Place F} {ℓ : ℕ} [Fact ℓ.Prime]
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

theorem unramified_weight (hu : UnramifiedAt s.σ v) (hb : RawTensorBound s p)
    (z : ℂ) (hz : (rawLocal s p p.geometricFrob).HasEigenvalue z) : ‖z‖ ≤ 1 := by
  obtain ⟨x,he,hx⟩ := hz.exists_hasEigenvector
  have e := End.mem_eigenspace_iff.mp he
  have hn : x ⊗ₜ[ℂ] x ≠ 0 := by
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
    intro h
    have t := congrArg ((TensorProduct.lid ℂ V).toLinearMap.comp (TensorProduct.map l (1 : End ℂ V))) h
    exact hx (by simpa [hl] using t)
  have hi (a : p.frame.degree.ker) : rawLocal s p a.val = 1 := by
    change (s.σ (p.toGlobal a.val)).val.val = 1
    rw [p.unramifiedRestriction s.σ hu a]
    rfl
  have h := hb _ hn ⟨⊤,isOpen_univ,fun a _ => by rw [hi,map_tmul];rfl⟩
    (z*z) (by rw [map_tmul,e,smul_tmul_smul])
  rw [norm_mul] at h
  nlinarith [norm_nonneg z]

theorem anchor_weight [Module.Finite ℂ V] (hu : UnramifiedAt s.σ v) (hb : CoverWeight s p)
    (hd : ‖LinearMap.det (rawLocal s p p.geometricFrob)‖ = 1) :
    UnitRoots (rawLocal s p p.geometricFrob) :=
  bounded_det_unit _ (unramified_weight s p hu (cover_bound s p hb)) hd

#print axioms anchor_weight
