
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Complex
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Elimination



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

variable [IsDomain R] [IsDiscreteValuationRing R]
open Weyl

theorem adapted_single (g a : G n F) :
    ∃ u ∈ iw π F n hp, ∃ x : Fin n → ℤ,
      lattice R (g * u * diagFrame F hp x) = lattice R a := by
  obtain ⟨w,u,v,hu,hv,h⟩ := bruhat_exists hp (g⁻¹ * a)
  refine ⟨u,hu,transform w 0,?_⟩
  have h0 := mono_lattice hp w 0 (g * u)
  rw [diag_zero,mul_one] at h0
  have he : a = g * u * mono F hp w * v := by
    rw [mul_assoc g, mul_assoc g,← h,mul_inv_cancel_left]
  rw [← h0,he]
  have hh := (lattice_left_eq (R := R) (g * u * mono F hp w) 1 v).mpr (iw_lattice hp hv)
  rw [mul_one] at hh
  exact hh.symm

/-- Every chain of lattice classes in one period is a face of a complete chain.
The selected representative of the top remains the first lattice. -/
theorem complete_chain {S : Set (Vertex n R F)} (h : Periodic hp S) :
    ∃ g : G n F, point R g ∈ S ∧ S ⊆ chamber hp g := by
  obtain ⟨_,hf,t,A,ht,hA,hc,hr⟩ := h
  let := hf.fintype
  obtain ⟨g,hg,hk⟩ := adapt_family hp t A hc hr (fun g i => adapted_single hp g (A i)) .univ
  have he : point R t = point R g :=
    (point_eq_iff_homothetic _ _).mpr ⟨1,by rw [one_smul,hg]⟩
  refine ⟨g,he ▸ ht,?_⟩
  intro v hv
  let i : S := ⟨v,hv⟩
  obtain ⟨k,hk'⟩ := hk i (Finset.mem_univ _)
  refine ⟨k,Eq.trans ?_ (hA i)⟩
  exact (point_eq_iff_homothetic _ _).mpr ⟨1,by rw [one_smul]; exact hk'.symm⟩

theorem simplex_iff_periodic (S : Set (Vertex n R F)) : Simplex hp S ↔ Periodic hp S := by
  refine ⟨simplex_periodic hp,fun h => ?_⟩
  obtain ⟨g,_,hg⟩ := complete_chain hp h
  exact ⟨h.1,g,hg⟩

/-- Two full chains share a common frame, including their actual lattices
before passing to homothety. -/
theorem simultaneous_chains (g h : G n F) :
    ∃ (b : G n F) (w : Extended n), ∀ k : Fin n,
      chain hp g k.val = chain hp b k.val ∧
      chain hp h k.val = lattice R (b * diagFrame F hp (transform w (cut k.val))) := by
  obtain ⟨w,u,v,hu,hv,e⟩ := bruhat_exists hp (g⁻¹ * h)
  have aux (a b : G n F) (hb : b ∈ iw π F n hp) (k : Fin n) :
      chain hp (a * b) k.val = chain hp a k.val := by
    have hk := iw_chain hp hb k
    rw [chain,chain,one_mul] at hk
    rw [chain,chain,mul_assoc,lattice_left_eq]
    exact hk
  have he : h = g * u * mono F hp w * v := by
    rw [mul_assoc g,mul_assoc g,← e,mul_inv_cancel_left]
  exact ⟨g*u,w,fun k => ⟨(aux g u hu k).symm,by rw [he,aux _ v hv k,chain,mono_lattice]⟩⟩

theorem common_chambers (g h : G n F) :
    ∃ b : G n F, chamber hp g ⊆ apartment hp b ∧ chamber hp h ⊆ apartment hp b := by
  obtain ⟨w,u,v,hu,hv,e⟩ := bruhat_exists hp (g⁻¹ * h)
  have he : h = g * u * mono F hp w * v := by
    rw [mul_assoc g,mul_assoc g,← e,mul_inv_cancel_left]
  refine ⟨g*u,?_,?_⟩
  · exact iw_chamber hp hu g ▸ chamber_subset hp (g*u)
  · rw [he,iw_chamber hp hv,← mono_apartment hp w (g*u)]
    exact chamber_subset _ _

theorem common_simplices {S T : Set (Vertex n R F)} (hS : Periodic hp S) (hT : Periodic hp T) :
    ∃ b : G n F, S ⊆ apartment hp b ∧ T ⊆ apartment hp b := by
  obtain ⟨g,_,hg⟩ := complete_chain hp hS
  obtain ⟨h,_,hh⟩ := complete_chain hp hT
  obtain ⟨b,hb,hb'⟩ := common_chambers hp g h
  exact ⟨b,hg.trans hb,hh.trans hb'⟩

theorem common_vertices [NeZero n] (v w : Vertex n R F) :
    ∃ b : G n F, v ∈ apartment hp b ∧ w ∈ apartment hp b := by
  obtain ⟨g,rfl⟩ := point_surj v
  obtain ⟨h,rfl⟩ := point_surj w
  obtain ⟨b,hb,hb'⟩ := common_chambers hp g h
  exact ⟨b,hb (chamber_base hp g),hb' (chamber_base hp h)⟩

theorem chamber_reduction (g : G n F) :
    ∃ u ∈ iw π F n hp, ∃ w : Extended n,
      chamber hp g = (fun v => u • v) '' chamber hp (mono F hp w) := by
  obtain ⟨w,u,v,hu,hv,h⟩ := bruhat_exists hp g
  exact ⟨u,hu,w,by rw [h,iw_chamber hp hv,chamber_smul]⟩

theorem orbit_meets [NeZero n] (v : Vertex n R F) :
    ∃ x ∈ apartment hp (1 : G n F), ∃ u ∈ iw π F n hp, u • x = v := by
  obtain ⟨g,rfl⟩ := point_surj v
  obtain ⟨u,hu,w,h⟩ := chamber_reduction hp g
  have hg := chamber_base hp g
  rw [h] at hg
  obtain ⟨x,hx,he⟩ := hg
  have hw := mono_apartment hp w (1 : G n F)
  rw [one_mul] at hw
  exact ⟨x,hw ▸ chamber_subset hp _ hx,u,hu,he⟩

variable [NeZero n]

/-- Vertex retraction onto the standard apartment centered at the standard chamber. -/
def retract (hp : Irreducible π) (v : Vertex n R F) : Vertex n R F :=
  Classical.choose (orbit_meets hp v)

theorem retract_mem (v : Vertex n R F) : retract hp v ∈ apartment hp (1 : G n F) :=
  (Classical.choose_spec (orbit_meets hp v)).1

theorem retract_orbit {x : Vertex n R F} (hx : x ∈ apartment hp (1 : G n F))
    {u : G n F} (hu : u ∈ iw π F n hp) : retract hp (u • x) = x := by
  obtain ⟨a,ha,he⟩ := (Classical.choose_spec (orbit_meets hp (u • x))).2
  change a • retract hp (u • x) = u • x at he
  have h : (a⁻¹ * u) • x = retract hp (u • x) := by
    rw [mul_smul,inv_smul_eq_iff]
    exact he.symm
  exact h.symm.trans (apartment_unique hp ((iw π F n hp).mul_mem
    ((iw π F n hp).inv_mem ha) hu) hx (by rw [h]; exact retract_mem hp _))

theorem retract_fixed {v : Vertex n R F} (hv : v ∈ apartment hp (1 : G n F)) :
    retract hp v = v := by
  simpa using retract_orbit hp hv (iw π F n hp).one_mem

theorem retract_idempotent (v : Vertex n R F) : retract hp (retract hp v) = retract hp v :=
  retract_fixed hp (retract_mem hp _)

theorem retract_chamber (g : G n F) :
    ∃ u ∈ iw π F n hp, ∃ w : Extended n, retract hp '' chamber hp g = chamber hp (mono F hp w) ∧
      chamber hp g = (fun v => u • v) '' chamber hp (mono F hp w) := by
  obtain ⟨u,hu,w,h⟩ := chamber_reduction hp g
  refine ⟨u,hu,w,?_,h⟩
  rw [h,Set.image_image]
  have hw := mono_apartment hp w (1 : G n F)
  rw [one_mul] at hw
  have hfix (x) (hx : x ∈ chamber hp (mono F hp w)) : retract hp (u • x) = x :=
    retract_orbit hp (hw ▸ chamber_subset hp _ hx) hu
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    dsimp only
    rw [hfix y hy]
    exact hy
  · intro hx
    exact ⟨x,hx,hfix x hx⟩

theorem retract_simplicial {S : Set (Vertex n R F)} (h : Simplex hp S) :
    Simplex hp (retract hp '' S) ∧ retract hp '' S ⊆ apartment hp (1 : G n F) := by
  obtain ⟨hS,g,hg⟩ := h
  obtain ⟨_,_,w,hw,_⟩ := retract_chamber hp g
  refine ⟨⟨hS.image _,mono F hp w,by rw [← hw]; exact Set.image_mono hg⟩,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact retract_mem hp x

end
end LanglandsGroups.HigherRankBT.Building
