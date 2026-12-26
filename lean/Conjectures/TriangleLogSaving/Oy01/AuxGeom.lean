import Conjectures.TriangleLogSaving.Ov01.Exclude
import Conjectures.TriangleLogSaving.Ov01.Suff
import Conjectures.TriangleLogSaving.Ov03.Pairing
import Conjectures.TriangleLogSaving.Oy01.AuxBase
import Conjectures.TriangleLogSaving.Ov03.ExactLists
namespace OWaux
open Finset PairErasure
open scoped Classical

abbrev cross := OV01.edge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma pairOK {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i < j) :
    exactSet M {row i,row j} ↔ i ∈ fam ∧ j ∈ fam ∧ cross i j = true := by
  constructor
  · rintro ⟨w,v,hw,hv,hn,hs,hd⟩
    have hx : OV01.Exact (OV01.two (i,j)) := by
      refine ⟨w,v,hw,hv,hn,hs,?_⟩
      intro C
      change C ∈ ({row i,row j} : Cuts) ↔ _
      rw [← hd]
      exact mem_filter
    obtain ⟨fi,fj,_,hc⟩ := OV01.mem2.mp (OV01.only2 hi hj ij hx)
    exact ⟨fi,fj,hc⟩
  · rintro ⟨fi,fj,hc⟩
    obtain ⟨w,v,hw,hv,hn,hs,hd⟩ :=
      (OV01.gives2 (i := i) (j := j) (OV01.mem2.mpr ⟨fi,fj,ij,hc⟩)).2.2
    refine ⟨w,v,hw,hv,hn,hs,?_⟩
    ext C
    rw [diff,mem_filter]
    exact (hd C).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma triBalFixed : balanced {row 31,row 124,row 164} := by
  obtain ⟨m,h,a,b,c⟩ := OV01.center_three (OV01.center3_bits (i := 31) (j := 124)
    (k := 164) (by decide) (by decide) (by decide) (by decide +kernel)) (fun _ => 0)
  refine ⟨m,fun x hx => lt_of_le_of_lt (abs_nonneg _) (h x hx),?_⟩
  intro C hc
  simp only [mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

def weightA (a : ℕ) : ℤ := ↑(a - 170)
def weightB (a : ℕ) : ℤ := weightA a ^ 2
def col (w : ℕ → ℤ) (i : ℕ) : ℤ := ∑ a ∈ checks, w a * z a i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma combine {x y w : ℝ} {i j k : ℕ}
    (h : ∀ a ∈ checks, (z a i : ℝ) * x + (z a j : ℝ) * y + (z a k : ℝ) * w = 0)
    (f : ℕ → ℤ) : (col f i : ℝ) * x + (col f j : ℝ) * y + (col f k : ℝ) * w = 0 := by
  unfold col
  push_cast
  rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro a ha
  linear_combination (f a : ℝ) * h a ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma memV {i j k t : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (ht : t ∈ I) :
    row t ∈ ({row i,row j,row k} : Cuts) ↔ t ∈ ({i,j,k} : Finset ℕ) := by
  simp only [mem_insert,mem_singleton]
  exact or_congr ⟨fun e => PairErasure.inj ht hi e,congrArg row⟩
    (or_congr ⟨fun e => PairErasure.inj ht hj e,congrArg row⟩ ⟨fun e => PairErasure.inj ht hk e,congrArg row⟩)

end OWaux
