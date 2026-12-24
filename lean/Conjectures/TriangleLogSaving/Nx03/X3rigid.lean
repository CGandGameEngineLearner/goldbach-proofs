import Mathlib
import Conjectures.TriangleLogSaving.Nx04.Positive
import Conjectures.TriangleLogSaving.Nx04.Graph

namespace X3
open XFour Finset

def J : Finset ℕ := {7, 13, 14, 15, 25, 63, 65, 66, 67, 68, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 148, 163, 164}

namespace Rigid

def a (i : ℕ) : ℤ := adj 171 i + adj 172 i + adj 173 i
def b (i : ℕ) : ℤ := adj 174 i
def c (i : ℕ) : ℤ := 2 * adj 171 i + 3 * adj 172 i + 5 * adj 173 i

def disc (i j k : ℕ) : ℤ :=
  a i * (b j * c k - b k * c j) - a j * (b i * c k - b k * c i) +
    a k * (b i * c j - b j * c i)

def test (i j k : ℕ) : Prop :=
  disc i j k ≠ 0 ∨
  ((i < 28 → a i ≠ 0 ∧ a j = (if j < 28 then a i else 0) ∧ a k = (if k < 28 then a i else 0)) ∧
   (i ∈ J → a i ≠ 0 ∧ a j = 0 ∧ a k = 0) ∧
   (j ∈ J → a j ≠ 0 ∧ a i = 0 ∧ a k = 0) ∧
   (k ∈ J → a k ≠ 0 ∧ a i = 0 ∧ a j = 0))

instance (i j k : ℕ) : Decidable (test i j k) := by unfold test; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 150000000 in
lemma allTest : ∀ i ∈ I, ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, test i j k := by decide +kernel


lemma solve3 {i j k : ℕ} (hi : i ∈ I) (hij : j ∈ nbr i) (hjk : k ∈ nbr i ∩ nbr j)
    (ij : i < j) (jk : j < k) (x y z : ℝ)
    (h : ∀ l ∈ I, l ∉ D → (adj l i : ℝ) * x + (adj l j : ℝ) * y + (adj l k : ℝ) * z = 0) :
    ((if i < 28 then x else 0) + (if j < 28 then y else 0) + (if k < 28 then z else 0) = 0) ∧
    (i ∈ J → x = 0) ∧ (j ∈ J → y = 0) ∧ (k ∈ J → z = 0) := by
  have ha := h 171 (by decide) (by decide)
  have hb := h 172 (by decide) (by decide)
  have hc := h 173 (by decide) (by decide)
  have p : (a i : ℝ) * x + (a j : ℝ) * y + (a k : ℝ) * z = 0 := by
    simp only [a, Int.cast_add]
    linear_combination ha + hb + hc
  rcases allTest i hi j hij k hjk with hd | ⟨ht, h₁, h₂, h₃⟩
  · have q : (b i : ℝ) * x + (b j : ℝ) * y + (b k : ℝ) * z = 0 :=
      h 174 (by decide) (by decide)
    have r' : (c i : ℝ) * x + (c j : ℝ) * y + (c k : ℝ) * z = 0 := by
      push_cast [c]
      linear_combination 2 * ha + 3 * hb + 5 * hc
    have ne : (disc i j k : ℝ) ≠ 0 := by exact_mod_cast hd
    simp only [disc, Int.cast_sub, Int.cast_mul, Int.cast_add] at ne
    obtain ⟨rfl, rfl, rfl⟩ := nonsingular _ _ _ _ _ _ _ _ _ _ _ _ ne p q r'
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hlt : i < 28
    · obtain ⟨h0,e,f⟩ := ht hlt
      have ne : (a i : ℝ) ≠ 0 := by exact_mod_cast h0
      apply (mul_eq_zero.mp ?_).resolve_left ne
      rw [e,f] at p
      simpa only [if_pos hlt, mul_add, Int.cast_ite, Int.cast_zero, ite_mul, mul_ite,
        zero_mul, mul_zero] using p
    · simp [hlt, show ¬j < 28 by omega, show ¬k < 28 by omega]
  · intro hJ
    obtain ⟨h0,e,f⟩ := h₁ hJ
    simpa [e,f,h0] using p
  · intro hJ
    obtain ⟨h0,e,f⟩ := h₂ hJ
    simpa [e,f,h0] using p
  · intro hJ
    obtain ⟨h0,e,f⟩ := h₃ hJ
    simpa [e,f,h0] using p

end Rigid

set_option maxRecDepth 8192 in
theorem rigidScores (w v : ℕ → ℝ) (hw : ∀ x ∈ D, 0 < w x) (hv : ∀ x ∈ D, 0 < v x)
    (eq : ∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2) :
    (∑ i ∈ range 28, sc (w-v) (r i)) = 0 ∧ ∀ i ∈ J, sc (w-v) (r i) = 0 := by
  classical
  let s := fun t => sc (w-v) (r t)
  let T := I.filter fun t => s t ≠ 0
  have ti : T ⊆ I := filter_subset ..
  have ji : J ⊆ I := by decide +kernel
  have pi : range 28 ⊆ I := range_mono (by decide : 28 ≤ 175)
  by_cases te : T.Nonempty
  case neg =>
    have h0 (t : ℕ) (ht : t ∈ I) : s t = 0 :=
      by_contra fun h => te ⟨t, mem_filter.mpr ⟨ht,h⟩⟩
    exact ⟨sum_eq_zero (fun t ht => h0 t (pi ht)), fun t ht => h0 t (ji ht)⟩
  have pos : ∀ x ∈ D, 0 < (w+v) x := fun x hx => add_pos (hw x hx) (hv x hx)
  have active (i : ℕ) (hi : i ∈ T) :=
    middle w v (ti hi) (eq i (ti hi)) (mem_filter.mp hi).2
  obtain ⟨i,hi,j,hij,k,hjk,ij,jk,hj,hk,sub⟩ :=
    extend ti te (fun i u j v' lt => closeRows _ pos (ti u) (ti v') lt (active i u) (active j v'))
  have hs (t : ℕ) (ht : t ∈ I) (ne : s t ≠ 0) : t ∈ ({i,j,k} : Finset ℕ) :=
    sub (mem_filter.mpr ⟨ht,ne⟩)
  have hz (l : ℕ) (hl : l ∈ I) (out : l ∉ D) : ∑ t ∈ I, (adj l t : ℝ) * s t = 0 := by
    unfold s
    rw [expand_sum adj ptsOK mat (w-v) l hl,ite_eq_right out]
  obtain ⟨h,h₁,h₂,h₃⟩ := Rigid.solve3 hi hij hjk ij jk (s i) (s j) (s k)
    (fun l hl out => triple s hi hj hk ij jk hs (adj l) (hz l hl out))
  constructor
  · change ∑ t ∈ range 28, s t = 0
    have e : ∑ t ∈ I, (if t < 28 then s t else 0) = ∑ t ∈ range 28, s t := by
      simp only [← mem_range, sum_ite_mem, inter_eq_right.mpr pi]
    have ss : ({i,j,k} : Finset ℕ) ⊆ I :=
      insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    rw [← e, ← sum_subset ss]
    · rw [sum_insert (by simp [ij.ne,(ij.trans jk).ne]),sum_insert (by simp [jk.ne]),
        sum_singleton,← add_assoc]
      exact h
    · intro t ht out
      have z : s t = 0 := by_contra fun ne => out (hs t ht ne)
      simp [z]
  · intro t ht
    change s t = 0
    by_contra ne
    have mem := hs t (ji ht) ne
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact ne (h₁ ht)
    · exact ne (h₂ ht)
    · exact ne (h₃ ht)

end X3
