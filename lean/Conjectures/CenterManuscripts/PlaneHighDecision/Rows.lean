import Conjectures.CenterManuscripts.PlaneHighDecision.Primitive
import Mathlib.Algebra.Polynomial.OfFn

namespace Conjectures.CenterManuscripts.PlaneHighAux.Code

open Polynomial Primrec

def row (n k : ℕ) : S :=
  (List.range (n+1)).map fun i => (i, sym (Nat.pair k i))

def block (n k : ℕ) : T := ((row n k, row n (k+1)), row n (k+2))

theorem rowP : Primrec₂ row :=
  (list_map (list_range.comp (succ.comp fst))
    (snd.pair (symP.comp (Primrec₂.natPair.comp (snd.comp fst) snd))).to₂).to₂

theorem blockP : Primrec₂ block :=
  (((rowP.comp fst snd).pair (rowP.comp fst (nat_add.comp snd (const 1)))).pair
    (rowP.comp fst (nat_add.comp snd (const 2)))).to₂

theorem read_row (ρ : Env) (n k : ℕ) :
    read ρ (row n k) = ∑ i ∈ Finset.range (n + 1), monomial i (ρ (Nat.pair k i)) := by
  simp only [read, row, List.map_map, Function.comp_def, val_sym]
  generalize n + 1 = m
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem row_small (ρ : Env) (n k : ℕ) : (read ρ (row n k)).natDegree ≤ n := by
  classical
  rw [read_row, Finset.sum_range]
  have h := ofFn_natDegree_lt (Nat.succ_pos n) (fun i : Fin (n + 1) => ρ (Nat.pair k i))
  rw [ofFn_eq_sum_monomial] at h
  exact Nat.le_of_lt_succ h

theorem block_small (ρ : Env) (n k : ℕ) : small n (decode ρ (block n k)) :=
  ⟨row_small ρ _ _, row_small ρ _ _, row_small ρ _ _⟩

theorem row_eq (ρ : Env) (n k : ℕ) (p : Ground[X]) (hp : p.natDegree ≤ n)
    (h : ∀ i, ρ (Nat.pair k i) = p.coeff i) : read ρ (row n k) = p := by
  rw [read_row]
  simp only [h]
  exact (p.as_sum_range' _ (Nat.lt_succ_of_le hp)).symm

theorem assign (n : ℕ) (r s : FracData Ground) (hr : small n r) (hs : small n s)
    (f : ℕ → Ground) :
    ∃ ρ : Env, param ρ = f ∧ decode ρ (block n 1) = r ∧ decode ρ (block n 4) = s := by
  let table : ℕ → ℕ → Ground
    | 0 => f
    | 1 => r.p.coeff
    | 2 => r.q.coeff
    | 3 => r.d.coeff
    | 4 => s.p.coeff
    | 5 => s.q.coeff
    | _ => s.d.coeff
  let ρ : Env := fun j => table j.unpair.1 j.unpair.2
  have h (k i : ℕ) : ρ (Nat.pair k i) = table k i := by simp [ρ]
  refine ⟨ρ, funext (h 0), ?_, ?_⟩
  · change FracData.mk (read ρ (row n 1)) (read ρ (row n 2)) (read ρ (row n 3)) = r
    rw [row_eq _ _ _ _ hr.1 (h 1), row_eq _ _ _ _ hr.2.1 (h 2), row_eq _ _ _ _ hr.2.2 (h 3)]
  · change FracData.mk (read ρ (row n 4)) (read ρ (row n 5)) (read ρ (row n 6)) = s
    rw [row_eq _ _ _ _ hs.1 (h 4), row_eq _ _ _ _ hs.2.1 (h 5), row_eq _ _ _ _ hs.2.2 (h 6)]

end Conjectures.CenterManuscripts.PlaneHighAux.Code
