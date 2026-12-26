import Conjectures.TriangleLogSaving.Oj02.Algorithm

namespace OJ.Pack
open Finset

def weight (i : ℕ) : ℕ :=
  if i = 30 then 1 else if i = 37 then 2 else if i = 47 then 4
  else if i = 103 then 8 else if i = 121 then 16 else 32

def target (A : Finset ℕ) := ∑ i ∈ A, weight i

theorem target_all : target L = 63 := by decide +kernel

private def ones (n : ℕ) : ℕ :=
  n % 2 + n / 2 % 2 + n / 4 % 2 + n / 8 % 2 + n / 16 % 2 + n / 32

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem add_one : ∀ s ∈ range 64, ∀ j ∈ L,
    ones (weight j + s) ≤ ones s + 1 := by
  decide +kernel

private theorem ones_le_length {l : List ℕ} (hl : ∀ j ∈ l, j ∈ L)
    (hs : (l.map weight).sum < 64) : ones (l.map weight).sum ≤ l.length := by
  induction l with
  | nil => decide +kernel
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons] at hs ⊢
    have h : (is.map weight).sum < 64 := by omega
    apply (add_one _ (mem_range.mpr h) i (hl _ List.mem_cons_self)).trans
    exact Nat.succ_le_succ (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem subtract_one : ∀ A ∈ L.powerset, target A < 64 ∧
    ∀ i ∈ L, weight i ≤ target A → ones (target A - weight i) < A.card → i ∈ A := by
  decide +kernel

theorem must_use {A : Finset ℕ} (ha : A ⊆ L) {i : ℕ} (hi : i ∈ L)
    {l : List ℕ} (hl : ∀ j ∈ l, j ∈ L) (hn : l.length + 1 = A.card)
    (he : weight i + (l.map weight).sum = target A) : i ∈ A := by
  obtain ⟨hb,h⟩ := subtract_one A (mem_powerset.mpr ha)
  apply h i hi (by omega)
  rw [← he,Nat.add_sub_cancel_left,← hn]
  exact Nat.lt_succ_of_le (ones_le_length hl (by omega))

end OJ.Pack
