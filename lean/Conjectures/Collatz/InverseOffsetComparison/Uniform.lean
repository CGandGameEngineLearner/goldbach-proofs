import Conjectures.Collatz.InverseOffsetComparison.Conditional

namespace IOC
open Finset

private theorem cost_cons {k : ℕ} (u : Fin 54) (v : Sample k) :
    cost ((Fin.consEquiv (n:=k) (fun _ => Fin 54)) (u,v)) = cost v + step u := by
  change cost (Fin.cons u v) = _
  rw [cost, Fin.sum_univ_succ]
  simp [cost,step,add_comm]

private theorem denom (k : ℕ) :
    ((univ : Finset (Sample k)).card:ℝ) = (54:ℝ)^k := by simp [Sample]

theorem uniform_avg (k : ℕ) (f : ℕ → ℝ) :
    (∑ v : Sample k, f (cost v)) / ((univ : Finset (Sample k)).card:ℝ) =
      (avg^[k]) f 0 := by
  rw [denom]
  induction k generalizing f with
  | zero => simp [Sample,cost]
  | succ k ih =>
    let e : Fin 54 × Sample k ≃ Sample (k+1) := Fin.consEquiv (fun _ => Fin 54)
    have eq : ∑ v : Sample (k+1), f (cost v) =
        ∑ v : Sample k, ∑ a : Fin 54, f (cost v + step a) := by
      rw [←Equiv.sum_comp e (fun v => f (cost v)), Fintype.sum_prod_type_right]
      simp only [e,cost_cons]
    rw [Function.iterate_succ_apply, ←ih,eq,pow_succ]
    simp only [avg, ←sum_div]
    ring
end IOC
