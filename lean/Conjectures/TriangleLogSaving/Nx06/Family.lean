import Conjectures.TriangleLogSaving.Nx06.Trio

namespace XFour
open Finset
open scoped Classical

def good (a b : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 < b x) ∧ ∀ i ∈ I, sc a (r i)^2 = sc b (r i)^2

def sameD (a b : ℕ → ℝ) : Prop := ∀ x ∈ D, a x = b x

noncomputable def changes (a : ℕ → ℝ) :=
  I.filter fun i => ∃ b, good a b ∧ sc a (r i) ≠ sc b (r i)

lemma difference (a b : ℕ → ℝ) (i : ℕ) :
    sc (a-b) (r i) = sc a (r i) - sc b (r i) := by
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply]
  split <;> ring

variable {a b c d : ℕ → ℝ}

lemma sameD.symm (h : sameD a b) : sameD b a := fun x hx => (h x hx).symm

lemma sameD.atSet (h : sameD a b) (C : Finset ℕ) : sc a C = sc b C := by
  unfold sc
  exact sum_congr rfl fun x hx => by rw [h x hx]

lemma good.join (h : good a b) (g : good a c) (ne : ¬ sameD b c) : duo b c :=
  ⟨h.1,g.1,fun i hi => (h.2 i hi).symm.trans (g.2 i hi),ne⟩
lemma duo.symm (h : duo a b) : duo b a :=
  ⟨h.2.1,h.1,fun i hi => (h.2.2.1 i hi).symm,fun e => h.2.2.2 (sameD.symm e)⟩
lemma duo.right (h : duo a b) : good a b := ⟨h.2.1,h.2.2.1⟩
lemma duo.left (h : duo a b) : good a a := ⟨h.1,fun _ _ => rfl⟩
lemma duo.ne (h : duo a b) : ¬ sameD a b := h.2.2.2
lemma deltaSub (a b : ℕ → ℝ) : delta a b ⊆ I := filter_subset ..
lemma deltaNonempty (h : duo a b) : (delta a b).Nonempty := by
  by_contra none
  have hf (i : ℕ) (hi : i ∈ I) : sc (a-b) (r i) = 0 := by
    rw [difference,sub_eq_zero]
    exact by_contra fun p => none ⟨i,mem_filter.mpr ⟨hi,p⟩⟩
  exact h.ne fun x hx => sub_eq_zero.mp (inject _ hf x hx)

lemma subsetChanges (p : good a b) (q : good a c) : delta b c ⊆ changes a := by
  intro i hi
  obtain ⟨ii,ne⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨ii,?_⟩
  by_cases h : sc a (r i) = sc b (r i)
  · exact ⟨c,q,fun z => ne (h.symm.trans z)⟩
  · exact ⟨b,p,h⟩

/-- Every two varying rows already vary together on some pair of solutions. -/
lemma coverChanges (h : duo a b) : Extension.Covered (changes a) := by
  apply extend (filter_subset ..) ((deltaNonempty h).mono (subsetChanges h.left h.right))
  intro i hi j hj ij
  obtain ⟨ii,x,hx,ix⟩ := mem_filter.mp hi
  obtain ⟨ji,y,hy,jy⟩ := mem_filter.mp hj
  have both (p q : ℕ → ℝ) (hp : good a p) (hq : good a q)
      (ip : sc p (r i) ≠ sc q (r i)) (jp : sc p (r j) ≠ sc q (r j)) :
      ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i :=
    closeRows (p+q) (fun t ht => add_pos (hp.1 t ht) (hq.1 t ht)) ii ji ij
      (middle p q ii ((hp.2 i ii).symm.trans (hq.2 i ii))
        (by rw [difference]; exact sub_ne_zero.mpr ip))
      (middle p q ji ((hp.2 j ji).symm.trans (hq.2 j ji))
        (by rw [difference]; exact sub_ne_zero.mpr jp))
  by_cases jx : sc a (r j) = sc x (r j)
  · by_cases iy : sc a (r i) = sc y (r i)
    · exact both x y hx hy (fun r => ix (iy.trans r.symm)) (fun r => jy (jx.trans r))
    · exact both a y h.left hy iy jy
  · exact both a x h.left hx ix jx

lemma triCard {i j k : ℕ} (ij : i < j) (jk : j < k) :
    ({i,j,k} : Finset ℕ).card = 3 := by
  simp [ij.ne,jk.ne,(ij.trans jk).ne]

lemma bound (h : duo a b) : (changes a).card ≤ 3 := by
  obtain ⟨i,_,j,_,k,_,ij,jk,_,_,s⟩ := coverChanges h
  exact (card_le_card s).trans (triCard ij jk).le

end XFour
