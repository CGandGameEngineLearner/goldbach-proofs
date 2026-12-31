import Conjectures.TriangleLogSaving.Gw08.Defs

open Finset
open scoped Classical
namespace ReflectP

theorem offsets (n q s : ℕ) (h : Params n q s)
    (hm : 0 < mD n) (hu : (n:ℝ) ≤ 20 * Real.sqrt (Real.log n) * mD n)
    (hl : 1 ≤ Real.sqrt (Real.log n)) :
    ∃ T : Finset ℤ, (T.card:ℝ) ≤ 50 * Real.sqrt (Real.log n) ∧
      (∀ d ∈ T, -(n:ℤ) ≤ 3*d ∧ 2*d ≤ n ∧ d ≠ (q:ℤ)) ∧
      ∀ x ∈ base n q s, x ∉ clean n q s →
        ∃ d ∈ T, ∃ a ∈ A n, (a:ℤ) = x + d := by
  let r := n / mD n
  let J := Icc (-(r:ℤ)) (r:ℤ)
  let D : Finset ℤ := {0, (q:ℤ)+s, 2*(q:ℤ)+s}
  let F := D ∪ J.image (fun j => (q:ℤ) + j*mD n)
  let T := F.filter fun d => -(n:ℤ) ≤ 3*d ∧ 2*d ≤ n ∧ d ≠ (q:ℤ)
  refine ⟨T, ?_, fun _ hd => (mem_filter.mp hd).2, ?_⟩
  · have cr : (r:ℝ) ≤ 20 * Real.sqrt (Real.log n) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < mD n by exact_mod_cast hm)
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self n (mD n)) hu
    have cj : J.card = 2*r+1 := by
      unfold J
      rw [Int.card_Icc]
      omega
    have cd : D.card ≤ 3 := by
      unfold D
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))
    have ct : T.card ≤ 3+(2*r+1) :=
      (card_filter_le _ _).trans ((card_union_le _ _).trans
        (Nat.add_le_add cd (card_image_le.trans cj.le)))
    have ct' : (T.card:ℝ) ≤ 3+(2*(r:ℝ)+1) := by exact_mod_cast ct
    linarith
  intro x hx hn
  obtain ⟨_,u,v,w,y⟩ := mem_filter.mp hx
  have ix := (mem_filter.mp (mem_filter.mp u).1).2
  have lo := h.lo
  have hi := h.hi
  have sl := h.sl
  have nn := h.hn
  have put (a : ℕ) (ha : a ∈ A n) (d : ℤ) (hd : d ∈ F) (ne : d ≠ q)
      (e : (a:ℤ) = x + d) : ∃ d ∈ T, ∃ a ∈ A n, (a:ℤ) = x + d := by
    have ia := (mem_filter.mp (mem_filter.mp ha).1).2
    exact ⟨d, mem_filter.mpr ⟨hd, by omega, by omega, ne⟩, a, ha, e⟩
  by_cases p : x.Prime
  · exact put x (mem_filter.mpr ⟨(mem_filter.mp u).1,p⟩) 0
      (mem_union_left _ (by simp [D])) (by omega) (by omega)
  by_cases b : (x+(q+s)).Prime
  · exact put _ (mem_filter.mpr ⟨(mem_filter.mp w).1,b⟩) ((q:ℤ)+s)
      (mem_union_left _ (by simp [D])) (by omega) (by omega)
  by_cases c : (x+(2*q+s)).Prime
  · exact put _ (mem_filter.mpr ⟨(mem_filter.mp y).1,c⟩) (2*(q:ℤ)+s)
      (mem_union_left _ (by simp [D])) (by omega) (by omega)
  by_contra bad
  apply hn
  refine mem_filter.mpr ⟨hx,p,b,c,?_⟩
  intro a ha he
  by_contra ne
  have ia := (mem_filter.mp (mem_filter.mp ha).1).2
  have iv := (mem_filter.mp (mem_filter.mp v).1).2
  have ca : a / mD n ≤ r := Nat.div_le_div_right (by omega)
  have cx : (x+q) / mD n ≤ r := Nat.div_le_div_right (by omega)
  let j : ℤ := ↑(a / mD n) - ↑((x+q) / mD n)
  have za : (0:ℤ) ≤ ↑(a / mD n) := Int.natCast_nonneg _
  have zx : (0:ℤ) ≤ ↑((x+q) / mD n) := Int.natCast_nonneg _
  have hj : j ∈ J := mem_Icc.mpr (by unfold j; omega)
  have eq : (a:ℤ) = x + ((q:ℤ) + j*mD n) := by
    have ea := Nat.div_add_mod a (mD n)
    have ex := Nat.div_add_mod (x+q) (mD n)
    unfold j
    rw [sub_mul, mul_comm _ (mD n:ℤ), mul_comm _ (mD n:ℤ), ← Nat.cast_mul, ← Nat.cast_mul]
    omega
  exact bad (put a ha _ (mem_union_right D (mem_image_of_mem _ hj)) (by omega) eq)

end ReflectP
