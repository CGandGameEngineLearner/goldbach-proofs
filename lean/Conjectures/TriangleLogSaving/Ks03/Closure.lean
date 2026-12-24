import Mathlib
import Conjectures.TriangleLogSaving.Kb01
import Conjectures.TriangleLogSaving.Ks03.Base
import Conjectures.TriangleLogSaving.Ks03.Fan
namespace LiftFrame
open Finset Extra
open OnePoint (moving mv bounded val add_moving flag ucol eye_read read)
open JRSeven (D)
open PrefixRank (supp N)
noncomputable section
open scoped Classical
variable {e : ℕ} {m d : ℕ → ℝ}
lemma erase_eq (e : ℕ) (d : ℕ → ℝ) : moving e d = (supp d).erase e := by
  ext i
  constructor
  · intro a
    obtain ⟨hi,ne,hk,nz⟩ := mv a
    have h : i < 176 := mem_range.mp hi
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_range.mpr (show i < 175 by omega),nz⟩⟩
  intro hi
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  obtain ⟨hi,nz⟩ := mem_filter.mp hi
  have z : i < 175 := mem_range.mp hi
  exact add_moving (mem_range.mpr (by omega)) ne z.ne nz

set_option maxRecDepth 8192 in
lemma original (h : Data e m d) : PrefixRank.Collision e m d := by
  refine ⟨h.mass.nn, fun x hx nz => (mem_filter.mp (h.liveD (mem_filter.mpr ⟨hx,nz⟩))).2,
    mass_pos h.mass,?_⟩
  rw [← erase_eq]
  exact h.halves

lemma nonempty (hn : Distinct d) : (supp d).Nonempty := by
  by_contra empty
  apply hn
  apply OnePoint.unique
  intro i hi
  by_cases a : i = 175
  · simp [OnePoint.val,a]
  have u : i < 176 := mem_range.mp hi
  rw [OnePoint.val,ite_eq_right a]
  exact of_not_not fun nz => empty ⟨i,mem_filter.mpr
    ⟨mem_range.mpr (show i < 175 by omega),nz⟩⟩

lemma first (h : Data e m d) (hn : Distinct d) (small : (moving e d).card ≤ 3) :
    moving e d = {60,121,143} := by
  rw [erase_eq] at small ⊢
  obtain ⟨he,hs⟩ := PrefixRank.winner PrefixRank.certified (original h) (nonempty hn) small
  rw [he,hs]
  decide

lemma exists_row {x : ℕ} (hx : x ∈ D) : ∃ p < 38, x ∈ R (block p) := by
  have n : 3 ≤ (parents x).card := three_labels ⟨x,mem_range.mp hx⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (parents x).card by omega)
  obtain ⟨i,hi,_⟩ := mem_image.mp hy
  rw [← point_eq hx] at hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨z,r⟩ := grouped a
  exact ⟨_,z,r (mem.mpr ⟨hx,b⟩)⟩

lemma representative (h : Data e m d) (hn : Distinct d)
    (untied : ∀ i, flag e d i ≠ true) : Family (moving e d) := by
  have eq : reps (moving e d) = moving e d := by
    refine Subset.antisymm (filter_subset ..) fun i hi => mem_filter.mpr ⟨hi,?_⟩
    by_cases low : 28 ≤ i
    · exact .inl low
    right
    rintro ⟨j,hj,lo,eq⟩
    apply untied j
    rw [base_eq (by omega : i < 28)] at eq
    exact decide_eq_true ⟨hj,lo,by omega,eq.symm ▸ hi⟩
  rw [← eq]
  exact rep_fam (bounded ..) (clique h hn)

def pointVal (x : ℕ) (d : ℕ → ℝ) := (∑ y ∈ D,d y) - 2*d x
lemma radial (h : Data e m d) (hn : Distinct d)
    (cert : LiftFan.test (moving e d) = true)
    {x : ℕ} (hx : x ∈ D) (ha : Half m {x}) : False := by
  have ne : (moving e d).Nonempty := by
    by_contra emp
    have eq := not_nonempty_iff_eq_empty.mp emp
    have size : (moving e d).card ≤ 3 := by simp [eq]
    rw [first h hn size] at eq
    simp at eq
  refine LiftFan.not_constant h.valid cert ne (b := pointVal x d) ?_
  intro i hi
  have all : x ∈ R i := by
    by_contra out
    have sub := full h.mass (inside i) (singleton_subset_iff.mpr hx)
      (h.halves i hi) ha (by simpa using out)
    obtain ⟨pi,si⟩ := grouped (mv hi).1
    obtain ⟨p,hp,withx⟩ := exists_row hx
    exact hn (bucket OnePoint.safe_ready OnePoint.pairs_ready h pi hp
      (sub.trans (union_subset_union si (singleton_subset_iff.mpr withx))))
  have sub : ({x} : Finset ℕ) ⊆ R i := singleton_subset_iff.mpr all
  have half := h.halves i hi
  unfold Half at ha half
  have mass : (∑ y ∈ ({x} : Finset ℕ),m y) = ∑ y ∈ R i,m y := by
    linarith only [ha,half]
  have eq : ∑ y ∈ ({x} : Finset ℕ),d y = ∑ y ∈ R i,d y := by
    refine sum_subset sub fun y hy no => ?_
    by_contra nz
    exact no (vanish h.mass sub (inside _) mass
      (h.liveD (mem_filter.mpr ⟨inside _ hy,nz⟩)) hy)
  rw [OnePoint.val,ite_eq_right (mv hi).2.2.1,score,← eq,sum_singleton,pointVal]

end
end LiftFrame
