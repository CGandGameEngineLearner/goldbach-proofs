import Conjectures.TriangleLogSaving.Nx06.Light
import Conjectures.TriangleLogSaving.Nx06.Family

namespace XFour
open Finset

variable {a b c : ℕ → ℝ}

lemma avgZero (a : ℕ → ℝ) :
    (∑ i ∈ I, (u i : ℝ) * sc a (r i)) = 0 ∧
    (∑ i ∈ I, (v i : ℝ) * sc a (r i)) = 0 := by
  have z (l : ℕ) (li : l ∈ I) (ld : l ∉ D) :
      (∑ t ∈ I, (adj l t : ℝ) * sc a (r t)) = 0 := by
    rw [expand_sum adj ptsOK mat _ l li,ite_eq_right ld]
  simp only [u,v,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
    z 171 (by decide) (by decide), z 172 (by decide) (by decide),
    z 173 (by decide) (by decide), z 174 (by decide) (by decide),mul_zero,add_zero,and_self]

lemma reverseRow (h : duo a b) {i : ℕ} (hi : i ∈ delta a b) :
    sc a (r i) = -sc b (r i) :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp (h.2.2.1 i (deltaSub a b hi))).resolve_left (mem_filter.mp hi).2

lemma nonzeroRow (h : duo a b) {i : ℕ} (hi : i ∈ delta a b) : sc a (r i) ≠ 0 := by
  have ne : sc a (r i) ≠ sc b (r i) := (mem_filter.mp hi).2
  intro t
  exact ne (by linarith only [reverseRow h hi,t])

lemma cancellation (h : duo a b) (f : ℕ → ℤ)
    (hf : ∑ i ∈ I, (f i : ℝ) * sc (a-b) (r i) = 0) :
    (∑ i ∈ delta a b, (f i : ℝ) * sc a (r i)) = 0 := by
  rw [← sum_subset (deltaSub a b)] at hf
  · have z : 2 * ∑ i ∈ delta a b, (f i : ℝ) * sc a (r i) = 0 := by
      rw [mul_sum]
      refine Eq.trans (sum_congr rfl ?_) hf
      intro i hi
      rw [difference,reverseRow h hi]
      ring
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  · intro i hi out
    have e : sc a (r i) = sc b (r i) := by_contra fun ne => out (mem_filter.mpr ⟨hi,ne⟩)
    rw [difference,e,sub_self,mul_zero]

lemma duo.two (h : duo a b) : 2 ≤ (delta a b).card := by
  have pos := card_pos.mpr (deltaNonempty h)
  by_contra! lt
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (delta a b).card = 1 by omega)
  have hh : i ∈ delta a b := by rw [hi]; exact mem_singleton_self i
  have z := cancellation h u (avgZero (a-b)).1
  rw [hi,sum_singleton] at z
  exact nonzeroRow h hh ((mul_eq_zero.mp z).resolve_left (by exact_mod_cast full i (deltaSub a b hh)))

lemma triple.sizes (h : triple a b c) :
    (delta a b).card = 2 ∧ (delta a c).card = 2 ∧ (delta b c).card = 2 ∧
    (delta a b ∪ delta a c).card = 3 := by
  obtain ⟨p,q,t⟩ := h
  have less := (card_le_card (union_subset (subsetChanges p.left p.right)
    (subsetChanges q.left q.right))).trans (bound p)
  have step : delta b c ⊆ (delta a b ∪ delta a c) \ (delta a b ∩ delta a c) := by
    intro i hi
    have ii := deltaSub b c hi
    have neq : sc b (r i) ≠ sc c (r i) := (mem_filter.mp hi).2
    refine mem_sdiff.mpr ⟨mem_union.mpr ?_,?_⟩
    · by_cases e : sc a (r i) = sc b (r i)
      · exact Or.inr (mem_filter.mpr ⟨ii,fun z => neq (e.symm.trans z)⟩)
      · exact Or.inl (mem_filter.mpr ⟨ii,e⟩)
    · intro hh
      have ⟨r,s⟩ := mem_inter.mp hh
      exact neq (neg_injective ((reverseRow p r).symm.trans (reverseRow q s)))
  have step' := card_le_card step
  have sub : delta a b ∩ delta a c ⊆ delta a b ∪ delta a c :=
    fun _ hi => mem_union.mpr (Or.inl (mem_inter.mp hi).1)
  rw [card_sdiff_of_subset sub] at step'
  have := card_union_add_card_inter (delta a b) (delta a c)
  have := p.two
  have := q.two
  have := t.two
  omega

end XFour
