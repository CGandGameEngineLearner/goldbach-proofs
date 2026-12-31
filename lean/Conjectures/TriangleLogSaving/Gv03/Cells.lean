import Conjectures.TriangleLogSaving.Gv03.Grid

open Finset
namespace CellP

theorem cells (n : ℕ) (hn : 1024 ≤ n) (hh : 0 < step n) (w : ℕ → ℝ) :
   (∑ a ∈ range (freq n + 1), ∑ x ∈ block n a, w x) = ∑ x ∈ seg n, w x := by
  refine sum_fiberwise_of_maps_to (g := fun x => (x - start n) / step n) ?_ w
  intro x hx
  have hs : 0 < start n := by unfold start; omega
  have hx' := mem_Ico.mp hx
  rw [mem_range, Nat.lt_succ_iff, freq, Nat.le_div_iff_mul_le hh, seg, Nat.card_Ico]
  exact (Nat.div_mul_le_self _ _).trans (by omega)

private theorem memBlock (n a x : ℕ) (hh : 0 < step n) :
    x ∈ block n a ↔ n-x ∈ Ico (edge n (a+1)) (edge n a) := by
  rw [block, mem_filter, seg, mem_Ico, Nat.div_eq_iff hh, mem_Ico, edge, edge, Nat.succ_mul]
  unfold finish
  omega

theorem mirror (n a : ℕ) (hn : 1024 ≤ n) (hh : 0 < step n) (w : ℕ → ℝ) :
   (∑ x ∈ block n a, w (n-x)) = ∑ z ∈ Ico (edge n (a+1)) (edge n a), w z := by
  have hle (x : ℕ) (hx : x ∈ block n a) : x ≤ n := by
    have h := (mem_Ico.mp (mem_filter.mp hx).1).2
    unfold finish at h
    omega
  refine sum_bij (fun x _ => n-x) (fun x hx => (memBlock n a x hh).mp hx) ?_ ?_ (by intros; rfl)
  · intro x hx y hy h
    have := hle x hx
    have := hle y hy
    omega
  · intro z hz
    have h := (mem_Ico.mp hz).2
    unfold edge start finish at h
    have hz' : n - (n-z) = z := by omega
    exact ⟨n-z, (memBlock n a _ hh).mpr (by rwa [hz']), hz'⟩

theorem spanEdge (n a : ℕ) (hn : 1024 ≤ n) (hh : 0 < step n) :
   edge n (a+1) ≤ edge n a ∧ n < 2 * edge n (a+1) ∧ edge n a ≤ n ∧
    edge n a - edge n (a+1) = (block n a).card := by
  have h := mirror n a hn hh (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at h
  refine ⟨?_, ?_, ?_, by exact_mod_cast h.symm⟩
  all_goals
    simp only [edge, Nat.succ_mul, start, finish]
    omega

end CellP
