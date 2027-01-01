import TransportAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {W : Type} [AddCommGroup W] [Module K W]

def band (A : End K V) (s : Finset K) := ⨆ z ∈ s, A.eigenspace z

theorem drop_mode (A : End K V) (s : Finset K) (z : K) (hz : z ∉ s) :
    (band A s).map (A - z • 1) = band A s := by
  unfold band
  simp only [Submodule.map_iSup]
  refine iSup_congr fun w => iSup_congr fun hw => ?_
  have h : w - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have eq (x : V) (hx : x ∈ A.eigenspace w) :
      (A - z • 1 : End K V) x = (w - z) • x := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,End.mem_eigenspace_iff.mp hx,sub_smul]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [eq x hx]
    exact Submodule.smul_mem _ _ hx
  · intro x hx
    refine ⟨(w-z)⁻¹ • x,Submodule.smul_mem _ _ hx,?_⟩
    rw [map_smul,eq x hx,inv_smul_smul₀ h]

theorem band_insert (A : End K V) (s : Finset K) (z : K) [DecidableEq K] :
    band A (insert z s) = A.eigenspace z ⊔ band A s := by
  simp [band,Finset.mem_insert,iSup_or,iSup_sup_eq]

theorem reflect_band (A : End K V) (B : End K W) (f : V →ₗ[K] W) (hin : Function.Injective f)
    (hf : ∀ x, f (A x) = B (f x)) (s : Finset K) (x : V) (hx : f x ∈ band B s) :
    x ∈ band A s := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp [band] at hx ⊢
    exact hin (hx.trans (map_zero f).symm)
  | @insert z s hz ih =>
    rw [band_insert] at hx ⊢
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hx
    let D : End K V := A - z • 1
    have he : f (D x) = (B - z • 1 : End K W) v := by
      simp only [D,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,
        map_smul,hf,← e,map_add,smul_add,End.mem_eigenspace_iff.mp hu,add_sub_add_left_eq_sub]
    have hd := ih (D x) (by
      rw [he,← drop_mode B s z hz]
      exact ⟨_,hv,rfl⟩)
    rw [← drop_mode A s z hz] at hd
    obtain ⟨a,ha,eq⟩ := hd
    refine Submodule.mem_sup.mpr ⟨x-a,?_,a,ha,sub_add_cancel _ _⟩
    have h : D (x-a) = 0 := by rw [map_sub,eq,sub_self]
    exact End.mem_eigenspace_iff.mpr (sub_eq_zero.mp h)
