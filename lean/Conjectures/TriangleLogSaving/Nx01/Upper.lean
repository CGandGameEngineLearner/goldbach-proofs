import Conjectures.TriangleLogSaving.Nx01.Classify
import Conjectures.TriangleLogSaving.Nx01.Positive
import Conjectures.TriangleLogSaving.Nx01.Graph

namespace XFour
open Finset

lemma difference (a b : ℕ → ℝ) (i : ℕ) :
    sc (a-b) (r i) = sc a (r i) - sc b (r i) := by
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply]
  split <;> ring

lemma insideTable (a b : ℕ → ℝ)
    (ha : ∀ x ∈ D, 0 < a x) (hb : ∀ x ∈ D, 0 < b x)
    (eq : ∀ i ∈ I, sc a (r i)^2 = sc b (r i)^2)
    (hn : ¬ ∀ x ∈ D, a x = b x) :
    (I.filter fun i => sc a (r i) ≠ sc b (r i)) ∈ catalog := by
  classical
  let s := fun t => sc (a-b) (r t)
  let T := I.filter fun i => s i ≠ 0
  have same : (I.filter fun i => sc a (r i) ≠ sc b (r i)) = T := by
    simp only [T,s,difference,ne_eq,sub_eq_zero]
  rw [same]
  have ti : T ⊆ I := filter_subset ..
  have te : T.Nonempty := by
    by_contra empty
    have hd : ∀ i ∈ I, sc (a-b) (r i) = 0 :=
      fun i hi => by_contra fun p => empty ⟨i,mem_filter.mpr ⟨hi,p⟩⟩
    exact hn fun x hx => sub_eq_zero.mp (inject _ hd x hx)
  have pos : ∀ x ∈ D, 0 < (a+b) x := fun x hx => add_pos (ha x hx) (hb x hx)
  have active (i : ℕ) (hi : i ∈ T) :=
    middle a b (ti hi) (eq i (ti hi)) (mem_filter.mp hi).2
  obtain ⟨i,hi,j,hij,k,hjk,ij,jk,hj,hk,sub⟩ :=
    extend ti te (fun i a j b lt => closeRows _ pos (ti a) (ti b) lt (active i a) (active j b))
  have nz : s i ≠ 0 ∨ s j ≠ 0 ∨ s k ≠ 0 := by
    obtain ⟨l,hl⟩ := te
    have r := sub hl
    simp only [mem_insert,mem_singleton] at r
    have ns : s l ≠ 0 := (mem_filter.mp hl).2
    rcases r with rfl|rfl|rfl <;> simp [ns]
  have restr : T = ({i,j,k} : Finset ℕ).filter (fun t => s t ≠ 0) := by
    refine Subset.antisymm (fun x hx => mem_filter.mpr ⟨sub hx,(mem_filter.mp hx).2⟩) ?_
    have incl : ({i,j,k} : Finset ℕ) ⊆ I :=
      insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    exact fun x hx => mem_filter.mpr ⟨incl (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  rw [restr]
  have f := triple s hi hj hk ij jk (fun t ht n => sub (mem_filter.mpr ⟨ht,n⟩))
  have z (l : ℕ) (li : l ∈ I) (ld : l ∉ D) :
      (∑ t ∈ I, (adj l t : ℝ) * s t) = 0 := by
    unfold s
    rw [expand_sum adj ptsOK mat _ l li,ite_eq_right ld]
  refine classify s i j k hi hj hk hij hjk (f u ?_) (f v ?_) (f w ?_) nz
  all_goals
    simp only [u,v,w,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
      z 171 (by decide) (by decide), z 172 (by decide) (by decide),
      z 173 (by decide) (by decide), z 174 (by decide) (by decide),mul_zero,add_zero]

end XFour
