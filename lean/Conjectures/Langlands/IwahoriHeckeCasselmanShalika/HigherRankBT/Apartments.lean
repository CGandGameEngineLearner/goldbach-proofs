
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Faces
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Mono



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

open Weyl

def transform (w : Extended n) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i => x (back w i) - weight w i

theorem transform_inv (w : Extended n) (x : Fin n → ℤ) :
    transform w⁻¹ (transform w x) = x := by
  funext i
  simp only [transform,back_inv,weight_inv]
  simp [back]

theorem mono_le (w : Extended n) (x : Fin n → ℤ) :
    lattice R (mono F hp w * diagFrame F hp x) ≤ lattice R (diagFrame F hp (transform w x)) := by
  apply (diag_inclusion hp _ _ _).mpr
  intro i j
  rw [mono_apply]
  split
  · rename_i h
    subst j
    exact ⟨1,by simp [transform]⟩
  · exact Level.zero _ _

theorem mono_lattice (w : Extended n) (x : Fin n → ℤ) (g : G n F) :
    lattice R (g * mono F hp w * diagFrame F hp x) =
    lattice R (g * diagFrame F hp (transform w x)) := by
  rw [mul_assoc,lattice_left_eq]
  refine le_antisymm (mono_le hp w x) ?_
  rw [← lattice_left (mono F hp w)⁻¹,inv_mul_cancel_left,← map_inv]
  simpa only [transform_inv] using mono_le (F := F) hp w⁻¹ (transform w x)

theorem mono_coordinates (w : Extended n) (x : Fin n → ℤ) (g : G n F) :
    coordinates F hp (g * mono F hp w) x = coordinates F hp g (transform w x) :=
  (point_eq_iff_homothetic _ _).mpr ⟨1, by rw [one_smul,mono_lattice]⟩

theorem mono_apartment (w : Extended n) (g : G n F) :
    apartment hp (g * mono F hp w) = apartment hp g := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(mono_coordinates hp w x g).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨transform w⁻¹ x,?_⟩
    rw [mono_coordinates]
    have e := transform_inv w⁻¹ x
    rw [inv_inv] at e
    rw [e]

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem diag_iw_le {a : G n F} (ha : a ∈ iw π F n hp) (x y : Fin n → ℤ)
    (h : lattice R (a * diagFrame F hp y) ≤ lattice R (diagFrame F hp x)) : x ≤ y := by
  intro i
  have h0 : Level π (x i - y i) (a.val i i) := (diag_inclusion hp x y a).mp h i i
  obtain ⟨u,hu⟩ := diag_unit ha i
  rw [hu] at h0
  have := (level_unit (F := F) hp (x i - y i) 0 u).mp (by simpa using h0)
  exact sub_nonpos.mp this

theorem diag_iw_eq {a : G n F} (ha : a ∈ iw π F n hp) (x y : Fin n → ℤ)
    (h : lattice R (a * diagFrame F hp y) = lattice R (diagFrame F hp x)) : x = y := by
  refine le_antisymm (diag_iw_le hp ha _ _ h.le)
    (diag_iw_le hp ((iw π F n hp).inv_mem ha) _ _ ?_)
  rw [← lattice_left a, mul_inv_cancel_left,h]

/-- Every Iwahori orbit meets the standard apartment in at most one vertex. -/
theorem apartment_unique {a : G n F} (ha : a ∈ iw π F n hp)
    {v : Vertex n R F} (hv : v ∈ apartment hp (1 : G n F))
    (hav : a • v ∈ apartment hp (1 : G n F)) : a • v = v := by
  obtain ⟨y,rfl⟩ := hv
  obtain ⟨x,hx⟩ := hav
  rw [coordinates,coordinates,one_mul,one_mul,point_smul,point_eq_period hp] at hx
  obtain ⟨k,hk⟩ := hx
  have h := lattice_shift hp (1 : G n F) x k
  rw [one_mul,one_mul] at h
  have hl := hk.trans h.symm
  have e := diag_iw_eq hp ha _ _ hl
  rw [e] at hl
  rw [coordinates,one_mul,point_smul,point_eq_iff_homothetic]
  exact ⟨1, by rw [one_smul,hl]⟩

end
end LanglandsGroups.HigherRankBT.Building
