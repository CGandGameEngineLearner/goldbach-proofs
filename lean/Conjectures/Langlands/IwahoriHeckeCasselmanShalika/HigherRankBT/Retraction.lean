
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Gallery


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}

namespace Building
variable [IsFractionRing R F] (hp : Irreducible π)

theorem apartment_smul (a b : G n F) :
    apartment hp (a*b) = (fun v => a • v) '' apartment hp b := by
  rw [apartment,apartment,← Set.range_comp]
  congr 1
  funext x
  simp only [Function.comp_def,coordinates,point_smul,mul_assoc]

theorem smul_apartment_mem (a b : G n F) {v : (Vertex n R F)} (h : v ∈ apartment hp b) :
    a • v ∈ apartment hp (a*b) := by
  rw [apartment_smul]
  exact Set.mem_image_of_mem _ h

theorem Gallery.move {hp : Irreducible π} {b : G n F} {S T : Set (Vertex n R F)} {r : ℕ}
    (h : Gallery hp (apartment hp b) S T r) (a : G n F) :
    Gallery hp (apartment hp (a*b)) ((fun v => a • v) '' S) ((fun v => a • v) '' T) r := by
  apply h.image
  rintro _ ⟨hC,g,rfl⟩
  exact ⟨by rw [apartment_smul]; exact Set.image_mono hC,a*g,(chamber_smul hp a g).symm⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [NeZero n]

/-- A marked apartment has a frame representing its specified center. -/
theorem align_frame (g c : G n F) (hc : chamber hp c ⊆ apartment hp g) :
    ∃ f : G n F, apartment hp f = apartment hp g ∧ chamber hp f = chamber hp c := by
  have h : chamber hp (g⁻¹*c) ⊆ apartment hp (1 : G n F) := by
    rw [chamber_smul,← inv_mul_cancel g,apartment_smul]
    exact Set.image_mono hc
  have e : retract hp '' chamber hp (g⁻¹*c) = chamber hp (g⁻¹*c) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [retract_fixed hp (h hy)]
    · intro hx
      exact ⟨x,hx,retract_fixed hp (h hx)⟩
  obtain ⟨_,_,w,hw,_⟩ := retract_chamber hp (g⁻¹*c)
  rw [e] at hw
  refine ⟨g * mono F hp w,mono_apartment hp w g,?_⟩
  rw [chamber_smul,← hw,← chamber_smul,mul_inv_cancel_left]

def foldAt (hp : Irreducible π) (f : G n F) (v : (Vertex n R F)) : (Vertex n R F) :=
  f • retract hp (f⁻¹ • v)

theorem foldAt_mem (f : G n F) (v : (Vertex n R F)) : foldAt hp f v ∈ apartment hp f := by
  simpa only [mul_one,foldAt] using smul_apartment_mem hp f 1 (retract_mem hp (f⁻¹ • v))

theorem foldAt_fixed (f : G n F) {v : (Vertex n R F)} (h : v ∈ apartment hp f) :
    foldAt hp f v = v := by
  have hh := smul_apartment_mem hp f⁻¹ f h
  rw [inv_mul_cancel] at hh
  rw [foldAt,retract_fixed hp hh,smul_inv_smul]

theorem foldAt_image (f : G n F) (S : Set (Vertex n R F)) :
    foldAt hp f '' S = (fun v => f • v) '' (retract hp '' ((fun v => f⁻¹ • v) '' S)) := by
  rw [Set.image_image,Set.image_image]
  rfl

theorem foldAt_simplicial (f : G n F) {S : Set (Vertex n R F)} (h : Simplex hp S) :
    Simplex hp (foldAt hp f '' S) := by
  rw [foldAt_image]
  exact simplex_smul hp (retract_simplicial hp (simplex_smul hp h f⁻¹)).1 f

theorem foldAt_radius (f g : G n F) (r : ℕ) :
    Gallery hp Set.univ (chamber hp f) (chamber hp g) r ↔
    Gallery hp (apartment hp f) (chamber hp f) (foldAt hp f '' chamber hp g) r := by
  rw [foldAt_image,← chamber_smul]
  constructor
  · intro h
    have hg := h.translate f⁻¹
    rw [← chamber_smul,← chamber_smul,inv_mul_cancel] at hg
    have h' := ((gallery_iff_retract hp _ _).mp hg).move f
    rw [← chamber_smul,mul_one] at h'
    exact h'
  · intro h
    have hg := h.move f⁻¹
    rw [inv_mul_cancel,← chamber_smul,inv_mul_cancel,Set.image_image] at hg
    simp only [inv_smul_smul, Set.image_id'] at hg
    have h' := ((gallery_iff_retract hp _ _).mpr hg).translate f
    rw [← chamber_smul,← chamber_smul,mul_one,mul_inv_cancel_left] at h'
    exact h'

/-- Retraction for any apartment and any chamber in it. The two distances
are measured in the entire building and the target apartment respectively. -/
theorem apartment_retraction (g c : G n F) (hc : chamber hp c ⊆ apartment hp g) :
    ∃ ρ : (Vertex n R F) → (Vertex n R F), (∀ v, ρ v ∈ apartment hp g) ∧
      (∀ v ∈ apartment hp g, ρ v = v) ∧
      (∀ S, Simplex hp S → Simplex hp (ρ '' S)) ∧
      ∀ b : G n F, galleryDist hp Set.univ (chamber hp c) (chamber hp b) =
        galleryDist hp (apartment hp g) (chamber hp c) (ρ '' chamber hp b) := by
  obtain ⟨f,hA,hC⟩ := align_frame hp g c hc
  rw [← hA,← hC]
  refine ⟨foldAt hp f,foldAt_mem hp f,fun _ => foldAt_fixed hp f,
    fun _ => foldAt_simplicial hp f,fun b => ?_⟩
  unfold galleryDist
  simp_rw [foldAt_radius hp f b]

end Building
end
end LanglandsGroups.HigherRankBT
