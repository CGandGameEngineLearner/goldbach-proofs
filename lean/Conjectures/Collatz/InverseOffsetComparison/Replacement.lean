import Conjectures.Collatz.InverseOffsetComparison.Difference

noncomputable section
namespace IOC
open Finset

variable {k y n w : ℕ} {f : ℕ → ℝ}

def first (k n : ℕ) : Finset (Fin k) := univ.filter (fun i => i.val < n)

def partialCost (n : ℕ) (v : Sample k) : ℕ := ∑ i ∈ first k n, step (v i)

@[simp] theorem mem_first {i : Fin k} : i ∈ first k n ↔ i.val < n := by simp [first]

theorem partial_zero (v : Sample k) : partialCost 0 v = 0 := by simp [partialCost,first]

theorem partial_all (v : Sample k) : partialCost k v = cost v := by
  have he : first k k = univ := by ext i; simp
  rw [partialCost,he]; rfl

theorem partial_next (hn : n < k) (v : Sample k) :
    partialCost (n+1) v = partialCost n v + step (v ⟨n,hn⟩) := by
  have he : first k (n+1) = insert ⟨n,hn⟩ (first k n) := by
    ext i
    rw [mem_insert,mem_first,mem_first,Fin.ext_iff]
    dsimp
    omega
  rw [partialCost,partialCost,he,sum_insert (by simp),add_comm]

private theorem agree (u v : Sample k) (h : ∀ j ∈ first k n, v j = u j) :
    partialCost n v = partialCost n u :=
  sum_congr rfl fun j hj => by rw [h j hj]

private theorem sparse_first (k n : ℕ) : Sparse n (first k n) :=
  ⟨fun _ h => mem_first.mpr h,fun _ h => Or.inl (mem_first.mp h)⟩

/-- Conditional uniformity applies after deleting either one or both of the
previous two coordinates. Each of the three correction terms sums to zero. -/
private theorem third {n : ℕ} (hn : n+2 < k) (h : Fin k → ℕ)
    (hy : y % 3 ≠ 0) (hf : Smooth w f) :
    |∑ v ∈ offsets y h, centered f (partialCost (n+2) v) (step (v ⟨n+2,hn⟩))| ≤
      ((offsets y h).card:ℝ) * (2 * (108 / (w:ℝ))^3) := by
  let i : Fin k := ⟨n+2,hn⟩
  let b : Fin k := ⟨n+1,by omega⟩
  let z := fun v : Sample k => partialCost n v + step (v b)
  have h1 := cancel h hy i (sparse_first k (n+1)) (by simp [i]) (by simp [i])
    (by simp [i]) f (partialCost (n+1)) agree
  have h2 : Sparse n (insert b (first k n)) := by
    refine ⟨fun j hj => mem_insert_of_mem (mem_first.mpr hj),?_⟩
    intro j hj
    rcases mem_insert.mp hj with he|he
    · right; rw [he]; simp [b]
    · exact Or.inl (mem_first.mp he)
  have hne : i ∉ insert b (first k n) := by simp [i,b,Fin.ext_iff]
  have h3 := cancel h hy i h2 (by simp [i]) (by simp [i]) hne f z (by
    intro u v he
    unfold z
    rw [agree u v (n:=n) (fun j hj => he j (mem_insert_of_mem hj)),he b (mem_insert_self _ _)])
  have h4 := cancel h hy i (sparse_first k n) (by simp [i]) (by simp [i])
    (by simp [i]) f (partialCost n) agree
  let r := fun v : Sample k =>
    centered f (partialCost (n+2) v) (step (v i)) -
    centered f (partialCost (n+1) v) (step (v i)) -
    centered f (z v) (step (v i)) + centered f (partialCost n v) (step (v i))
  have hr : (∑ v ∈ offsets y h, r v) =
      ∑ v ∈ offsets y h, centered f (partialCost (n+2) v) (step (v i)) := by
    unfold r
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,h1,h3,h4,sub_zero,sub_zero,add_zero]
  rw [← hr]
  calc
    _ ≤ ∑ v ∈ offsets y h, |r v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ offsets y h, 2 * (108 / (w:ℝ))^3 := by
      refine sum_le_sum (fun v _ => ?_)
      dsimp only [r,z]
      rw [partial_next (n:=n+1) (by omega : n+1 < k),partial_next (n:=n) (by omega : n < k)]
      exact price_three hf _ _ _ _ (step_le _) (step_le _) (step_le _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def test (A : Finset (Sample k)) (n : ℕ) (f : ℕ → ℝ) :=
  (∑ v ∈ A, f (partialCost n v)) / (A.card:ℝ)

def fee (n w : ℕ) : ℝ :=
  if n < 2 then 2 * (108 / (w:ℝ)) else 2 * (108 / (w:ℝ))^3

theorem replace (hn : n < k) (h : Fin k → ℕ) (hy : y % 3 ≠ 0) (hf : Smooth w f) :
    |test (offsets y h) (n+1) f - test (offsets y h) n (avg f)| ≤ fee n w := by
  have hp : (0:ℝ) < (offsets y h).card := by
    exact_mod_cast offsets_pos (by omega : 0 < k) hy h
  unfold test
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm (fee n w)]
  simp_rw [partial_next hn]
  change |∑ v ∈ offsets y h, centered f (partialCost n v) (step (v ⟨n,hn⟩))| ≤ _
  by_cases hs : n < 2
  · rw [fee,ite_eq_left hs,← nsmul_eq_mul,← sum_const]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun _ _ => price_one hf _ _ (step_le _)))
  · rw [fee,ite_eq_right hs]
    obtain ⟨m,hm⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    subst n
    exact third hn h hy hf

end IOC
end
