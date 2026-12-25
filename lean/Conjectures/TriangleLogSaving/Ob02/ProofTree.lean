import Conjectures.TriangleLogSaving.Ob02.Tree
import Conjectures.TriangleLogSaving.Ob02.Intersect
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def orth (T : Finset ℕ) (d : ℕ → ℝ) (p : ZV) :=
  ∑ j ∈ T, (p j : ℝ) * d j = 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma nextOrth {T : Finset ℕ} {d : ℕ → ℝ} {p q : ZV} (hp : orth T d p) (hq : orth T d q)
    (i : ℕ) (hi : i ∈ T) : orth (T.erase i) d (eliminate p i q) := by
  unfold orth at *
  have e : ∑ j ∈ T, (eliminate p i q j : ℝ)*d j = 0 := by
    have h : (p i : ℝ) * (∑ j ∈ T, (q j : ℝ) * d j) -
        (q i : ℝ) * (∑ j ∈ T, (p j : ℝ) * d j) = 0 := by rw [hp,hq];ring
    rw [mul_sum,mul_sum,← sum_sub_distrib] at h
    refine Eq.trans (sum_congr rfl ?_) h
    intro j _
    simp only [eliminate,Int.cast_sub,Int.cast_mul]
    ring
  rw [← add_sum_erase _ _ hi] at e
  simpa only [eliminate,mul_comm (p i) (q i),sub_self,Int.cast_zero,zero_mul,zero_add] using e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma pivot {T : Finset ℕ} {d : ℕ → ℝ} {p : ZV} (hp : orth T d p)
    (i : ℕ) (hi : i ∈ T) (hn : p i ≠ 0) (dn : d i ≠ 0) (empty : T.erase i = ∅) : False := by
  unfold orth at hp
  rw [← add_sum_erase _ _ hi,empty,sum_empty,add_zero] at hp
  exact (mul_ne_zero (by exact_mod_cast hn : (p i : ℝ) ≠ 0) dn) hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma upper {T : Finset ℕ} (h : link T) (ht : T.Nonempty) :
    ∀ j ∈ T.erase (T.min' ht), j ∈ neighbors (T.min' ht) := by
  intro j hj
  obtain ⟨ne,m⟩ := mem_erase.mp hj
  exact h _ (min'_mem T ht) j m (lt_of_le_of_ne (min'_le T j m) ne.symm)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma inheritLink {T : Finset ℕ} (h : link T) (i : ℕ) : link (T.erase i) :=
  fun j hj k hk => h j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma eliminateAll (n : ℕ) (N : List ℕ) (ps : List ZV)
    (ok : safe n N ps = true) (T : Finset ℕ) (d : ℕ → ℝ) (h : link T)
    (sub : ∀ i ∈ T, i ∈ N) (ne : ∀ i ∈ T, d i ≠ 0)
    (ort : ∀ p ∈ ps, orth T d p) : T = ∅ := by
  induction n generalizing N ps T with
  | zero =>
    rw [safe,List.isEmpty_iff] at ok
    subst N
    exact eq_empty_iff_forall_notMem.mpr (fun i hi => List.not_mem_nil (sub i hi))
  | succ n ih =>
    cases ps with
    | nil => simp only [safe,Bool.false_eq_true] at ok
    | cons p ps =>
      rw [safe,List.all_eq_true] at ok
      by_contra e
      have ht := nonempty_iff_ne_empty.mpr e
      let i := T.min' ht
      have hi : i ∈ T := min'_mem T ht
      obtain ⟨nz,o⟩ := Bool.and_eq_true _ _ |>.mp (ok i (sub i hi))
      have row := ort p List.mem_cons_self
      apply pivot row i hi (of_decide_eq_true nz) (ne i hi)
      apply ih _ _ o _ (inheritLink h i) _ (fun j hj => ne _ (mem_of_mem_erase hj))
      · intro z hz
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
        exact nextOrth row (ort q (List.mem_cons_of_mem p hq)) i hi
      · intro j hj
        exact List.mem_filter.mpr ⟨upper h ht j hj,decide_eq_true (sub j (mem_of_mem_erase hj))⟩
end OBTwo
