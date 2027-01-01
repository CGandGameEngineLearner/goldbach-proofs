import Conjectures.LanglandsBridges.V3LeviNormDegreeMultiple
import Conjectures.LanglandsBridges.Assembly.TwoSidedSlope

namespace LiuCentralCorrection
open Conjectures.LanglandsBridges
variable {W J H A : Type} [Group W] [Group J] [Group H] [Group A]

/-- The fixed centre F lies in the ambient group. Its intersection with the
projection kernel can be finite even when F has positive dimension. -/
theorem centralKernelFinite (ρ : W →* J) (q : J →* H) (F : Subgroup J)
    (modCentre : ∃ s : Set J, s.Finite ∧ ∀ x ∈ Subgroup.centralizer (Set.range ρ),
      ∃ y ∈ s, y⁻¹ * x ∈ F)
    (cross : Finite (F ⊓ q.ker : Subgroup J)) :
    Finite (Subgroup.centralizer (Set.range ρ) ⊓ q.ker : Subgroup J) := by
  classical
  let Z := (Subgroup.centralizer (Set.range ρ) ⊓ q.ker : Subgroup J)
  obtain ⟨s,hs,cover⟩ := modCentre
  haveI : Finite s := hs
  choose rep hrep using (fun x : Z => show ∃ y : s, y.val⁻¹ * x.val ∈ F from by
    obtain ⟨y,hy,h⟩ := cover x.val x.property.1
    exact ⟨⟨y,hy⟩,h⟩)
  let base : Set.range rep → Z := fun t => t.property.choose
  let b := fun x : Z => base ⟨rep x,x,rfl⟩
  have same (x : Z) : rep (b x) = rep x := (show rep (base ⟨rep x,x,rfl⟩) = rep x from
    (show rep x ∈ Set.range rep from ⟨x,rfl⟩).choose_spec)
  have delta (x : Z) : (b x).val⁻¹ * x.val ∈ (F ⊓ q.ker : Subgroup J) := by
    have h := hrep (b x)
    rw [same] at h
    exact ⟨by simpa [mul_assoc] using F.mul_mem (F.inv_mem h) (hrep x),
      q.ker.mul_mem (q.ker.inv_mem (b x).property.2) x.property.2⟩
  let code : Z → s × ↥(F ⊓ q.ker : Subgroup J) := fun x => ⟨rep x,⟨_,delta x⟩⟩
  refine Finite.of_injective code ?_
  intro x y h
  have eq : rep x = rep y := congrArg Prod.fst h
  have hb : b x = b y := congrArg base (Subtype.ext eq)
  have hd : (b x).val⁻¹ * x.val = (b y).val⁻¹ * y.val := congrArg (fun a => a.2.val) h
  rw [hb] at hd
  exact Subtype.ext (mul_left_cancel hd)

/-- Pass to the actual arithmetic closure after twisting, not to the whole
ambient Levi. Its centre in the projection kernel injects into the finite group. -/
theorem closureKernelFinite (ρ : W →* J) (q : J →* H) (F : Subgroup J)
    (modCentre : ∃ s : Set J, s.Finite ∧ ∀ x ∈ Subgroup.centralizer (Set.range ρ),
      ∃ y ∈ s, y⁻¹ * x ∈ F)
    (cross : Finite (F ⊓ q.ker : Subgroup J))
    (σ : W →* A) (j : A →* J) (inj : Function.Injective j)
    (same : Subgroup.centralizer (Set.range (j.comp σ)) = Subgroup.centralizer (Set.range ρ)) :
    Finite (Subgroup.center A ⊓ (q.comp j).ker : Subgroup A) := by
  haveI := centralKernelFinite ρ q F modCentre cross
  let P := (Subgroup.center A ⊓ (q.comp j).ker : Subgroup A)
  have mem (x : P) : j x.val ∈ (Subgroup.centralizer (Set.range ρ) ⊓ q.ker : Subgroup J) := by
    refine ⟨?_,x.property.2⟩
    rw [← same]
    rintro _ ⟨w,rfl⟩
    simp only [MonoidHom.comp_apply,← map_mul]
    exact congrArg j (Subgroup.mem_center_iff.mp x.property.1 (σ w))
  exact Finite.of_injective (fun x : P => (⟨j x.val,mem x⟩ : ↥(Subgroup.centralizer (Set.range ρ) ⊓ q.ker : Subgroup J)))
    (fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)))

#print axioms centralKernelFinite
#print axioms closureKernelFinite
end LiuCentralCorrection
