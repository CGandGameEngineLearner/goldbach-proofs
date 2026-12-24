import Conjectures.TriangleLogSaving.Nx02.X2triple
namespace X2
open XFour Finset

lemma cancelPair {w v : ℕ → ℝ} {a b : ℕ} (h : agree w v)
    (ha : a ∈ I) (hb : b ∈ I) (ab : a ≠ b) (f : flip w v = {a,b})
    (p : ℕ → ℤ) (hp : ∀ d : ℕ → ℝ, ∑ i ∈ I, (p i : ℝ) * sc d (r i) = 0) :
    (p a : ℝ) * sc w (r a) + (p b : ℝ) * sc w (r b) = 0 := by
  have e := hp (w-v)
  have sub : ({a,b} : Finset ℕ) ⊆ I := insert_subset ha (singleton_subset_iff.mpr hb)
  have neg (i : ℕ) (hi : i ∈ ({a,b} : Finset ℕ)) : sc v (r i) = -sc w (r i) := by
    rw [← f] at hi
    obtain ⟨hi,ne⟩ := mem_filter.mp hi
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (h i hi).symm).resolve_left (Ne.symm ne)
  rw [← sum_subset sub] at e
  · rw [sum_insert (by simp [ab]), sum_singleton, scsub, scsub,
        neg a (by simp), neg b (by simp)] at e
    linear_combination e / 2
  · intro i hi no
    have t : sc w (r i) = sc v (r i) := by
      by_contra ne
      exact no (f ▸ (show i ∈ flip w v from mem_filter.mpr ⟨hi,ne⟩))
    rw [scsub, t, sub_self, mul_zero]

lemma nonzero {w v : ℕ → ℝ} {a : ℕ} (h : agree w v) (ha : a ∈ flip w v) :
    sc w (r a) ≠ 0 := by
  obtain ⟨hi,ne⟩ := mem_filter.mp ha
  intro z
  have e := (sq_eq_sq_iff_eq_or_eq_neg.mp (h a hi)).resolve_left ne
  rw [z, eq_neg_iff_add_eq_zero, zero_add] at e
  exact ne (z.trans e.symm)

lemma common {w v : ℕ → ℝ} {a b : ℕ} (h : pair w v) (ha : a ∈ I) (hb : b ∈ I)
    (ab : a ≠ b) (f : flip w v = {a,b}) : propair a b ∧ (a < b → b ∈ nbr a) := by
  have ha' : a ∈ flip w v := by rw [f]; simp
  have hb' : b ∈ flip w v := by rw [f]; simp
  refine ⟨?_,fun lt => Extension.fromRows ha hb lt (flip_close h ha' hb' lt)⟩
  intro l hl
  obtain ⟨lo,lt⟩ := mem_Ico.mp hl
  have hi : l ∈ I := mem_range.mpr lt
  have nd : l ∉ D := fun e => not_lt_of_ge lo (mem_range.mp e)
  have e := cancelPair h.2.2.1 ha hb ab f rel nullrow
  have g := cancelPair h.2.2.1 ha hb ab f (adj l) (fun d => by
    rw [expand_sum adj ptsOK mat d l hi, ite_eq_right nd])
  have eq : (adj l a : ℝ) * rel b = (adj l b : ℝ) * rel a := by
    apply mul_right_cancel₀ (nonzero h.2.2.1 ha')
    linear_combination (rel b : ℝ) * g - (adj l b : ℝ) * e
  exact_mod_cast eq

lemma pp_symm {i j : ℕ} (h : propair i j) : propair j i :=
  fun l hl => (h l hl).symm

end X2
