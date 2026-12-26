import Conjectures.Collatz.InverseSublinearBias.Finish

open FourthLift

theorem Conjectures.Collatz.InverseSublinearBias : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let F : ℕ → ℕ → ℕ → ℕ := fun n k z => ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => V n x = z ∧ ((Finset.range n).filter (fun j => V j x % 2 = 1)).card = k)).card; let g : ℕ → ℝ := fun z => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)); (7 - (A.sum (fun b => (b : ℝ)))) / 2; ∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 0 < C ∧ ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 → let x : ℝ := (k : ℝ) / (n : ℝ); |((2 * 3 ^ (k-1) * F n k z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - g z * x| ≤ C * x ^ 2)) := by
  classical
  dsimp only
  obtain ⟨M,C,hm,hc,h⟩ := SubBias.result
  refine ⟨M,C,hm,hc,?_⟩
  intro n k z hk hn hz
  have he := h n k z hk hn hz
  have eq : size (fun _ => True) k n z =
      ((Finset.Icc 1 (2^n*z)).filter (fun x => R n x = z ∧ K n x = k)).card := by
    unfold size fiber
    congr 1
    ext x
    simp only [Finset.mem_filter,true_and,and_comm]
  rw [eq] at he
  exact he
