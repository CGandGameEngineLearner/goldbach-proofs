
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Restriction
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Products
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Panels
import Mathlib.GroupTheory.QuotientGroup.Basic



namespace LanglandsGroups.HigherRankBT.BN
noncomputable section
open Matrix Weyl Hecke
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] {π : R} {n : ℕ}

variable [IsFractionRing R F] (hp : Irreducible π)

variable {A : Type*} [Group A] (f : A →* GL (Fin n) F)
variable (hs : ∀ x : GL (Fin n) F, Matrix.GeneralLinearGroup.det x = 1 → x ∈ f.range)
variable {i j : Fin n}

include hs in
theorem crossing_root (s : Simple i j) :
    ∃ a ∈ B hp f, (mono F hp (n := n)) (refl i j) * f a * ((mono F hp (n := n)) (refl i j))⁻¹ ∉ (iw π F n hp) := by
  let x : F := (algebraMap R F) π ^ d i j
  let u : (GL (Fin n) F) := HigherRankBT.root s.ne x
  have hu : (Matrix.GeneralLinearGroup.det) u = 1 := Units.ext (det_transvection_of_ne _ _ s.ne x)
  obtain ⟨a,ha⟩ := hs u hu
  refine ⟨a,show f a ∈ (iw π F n hp) by
    rw [ha]
    exact root_mem hp s.ne ⟨1, by simp [x]⟩,?_⟩
  rw [ha,← map_inv,s.inv]
  have he : ((mono F hp (n := n)) (refl i j))⁻¹ = (mono F hp (n := n)) (refl i j) := by rw [← map_inv,s.inv]
  intro h
  have hh : Good π (((mono F hp (n := n)) (refl i j))⁻¹ * u * (mono F hp (n := n)) (refl i j)) := by rw [he]; exact h.1
  have hlevel := (good_conj hp _ _).mp hh i j
  rw [s.offset] at hlevel
  have hval : u.val i j = (algebraMap R F) π ^ d i j * (algebraMap R F) (1 : Rˣ).val := by
    simp [u,root_entry,s.ne,x]
  rw [hval,level_unit hp] at hlevel
  simp [s.ne] at hlevel

variable [IsDomain R] [IsDiscreteValuationRing R]

include hs in
/-- No representative of a simple reflection normalizes B. The witness can
always be chosen of determinant one. -/
theorem moving (s : M hp f) (h : pr hp f s ∈ simples n) :
    ∃ a ∈ B hp f, s.val * a * s.val⁻¹ ∉ B hp f := by
  obtain ⟨i,j,hij,he⟩ := h
  obtain ⟨u,hu⟩ := label_spec hp (liftM hp f s)
  change f s.val = torus F u * (mono F hp (n := n)) (pr hp f s) at hu
  rw [he] at hu
  obtain ⟨a,ha,hb⟩ := crossing_root hp f hs hij
  refine ⟨a,ha,fun h => hb ?_⟩
  change f _ ∈ (iw π F n hp) at h
  rw [map_mul,map_mul,map_inv,hu] at h
  have ht := torus_mem (F := F) hp u
  convert ((iw π F n hp)).mul_mem (((iw π F n hp)).mul_mem (((iw π F n hp)).inv_mem ht) h) ht using 1
  group

theorem normalize (x : M hp f) (hx : length (pr hp f x) = 0) :
    ∀ a ∈ B hp f, x.val * a * x.val⁻¹ ∈ B hp f := by
  intro a ha
  obtain ⟨u,hu⟩ := label_spec hp (liftM hp f x)
  change f x.val = torus F u * (mono F hp (n := n)) (pr hp f x) at hu
  change f _ ∈ (iw π F n hp)
  rw [map_mul,map_mul,map_inv,hu]
  have ht := torus_mem (F := F) hp u
  have hn := normal_zero hp _ hx (f a) ha
  convert ((iw π F n hp)).mul_mem (((iw π F n hp)).mul_mem ht hn) (((iw π F n hp)).inv_mem ht) using 1
  group

open scoped Pointwise
variable [NeZero n]

include hs in
theorem generate : B hp f ⊔ M hp f = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨x,hx⟩ := cover hp f hs g
  obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  have hB : B hp f ≤ B hp f ⊔ M hp f := le_sup_left
  have hM : M hp f ≤ B hp f ⊔ M hp f := le_sup_right
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hB ha) (hM x.property)) (hB hb)

include hs in
theorem tits (x s : M hp f) (h : pr hp f s ∈ simples n) :
    (fun (x : A) => DoubleCoset.doubleCoset x (B hp f) (B hp f)) x.val * (fun (x : A) => DoubleCoset.doubleCoset x (B hp f) (B hp f)) s.val ⊆ (fun (x : A) => DoubleCoset.doubleCoset x (B hp f) (B hp f)) (x*s).val ∪ (fun (x : A) => DoubleCoset.doubleCoset x (B hp f) (B hp f)) x.val := by
  obtain ⟨i,j,hij,he⟩ := h
  rintro _ ⟨g,hg,t,ht,rfl⟩
  rw [Set.mem_union,← restrict_cell hp f hs,← restrict_cell hp f hs,map_mul,map_mul,he]
  have ht' := (restrict_cell hp f hs t s).mpr ht
  rw [he] at ht'
  exact (rules F hp n).cell_tits hij ((restrict_cell hp f hs g x).mpr hg) ht'

include hs in
theorem equal_cells (x y : M hp f) :
    (fun (x : A) => DoubleCoset.doubleCoset x (B hp f) (B hp f)) x.val = (fun (x : A) => DoubleCoset.doubleCoset x (B hp f) (B hp f)) y.val ↔ pr hp f x = pr hp f y := by
  constructor
  · intro h
    have hy : x.val ∈ (fun (x : A) => DoubleCoset.doubleCoset x (B hp f) (B hp f)) y.val := by
      rw [← h,← restrict_cell hp f hs]
      exact pr_cell hp f x
    exact cell_unique hp (pr_cell hp f x) ((restrict_cell hp f hs _ _).mpr hy)
  · intro h
    ext g
    rw [← restrict_cell hp f hs,← restrict_cell hp f hs,h]

end
end LanglandsGroups.HigherRankBT.BN
