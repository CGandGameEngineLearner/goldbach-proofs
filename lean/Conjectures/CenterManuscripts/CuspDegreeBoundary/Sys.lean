import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.DprmCore.BrFinal

/-! The halting set as a list of quadratic integer equations whose first unknown is e + 1. -/

open MvPolynomial

namespace CDB

theorem halt_shift_re : REPred fun v : Fin 1 → ℕ => DprmCore.haltSet (v 0 - 1) := by
  have hc : Computable fun w : Fin 1 → ℕ => Nat.pred (w 0) :=
    Computable.pred.comp (Computable.fin_app.comp Computable.id (Computable.const 0))
  have h := DprmCore.haltSet_re.comp hc
  have e : (fun w : Fin 1 → ℕ => DprmCore.haltSet (Nat.pred (w 0))) =
      fun v : Fin 1 → ℕ => DprmCore.haltSet (v 0 - 1) := by
    funext w; rw [Nat.pred_eq_sub_one]
  rw [← e]; exact h

theorem cusp_sys : ∃ (m : ℕ) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)),
    (∀ f ∈ H, f.totalDegree ≤ 2) ∧ ∀ e : ℕ, DprmCore.haltSet e ↔
      ∃ n : Fin (m + 1) → ℤ, n 0 = (e : ℤ) + 1 ∧ ∀ f ∈ H, MvPolynomial.eval n f = 0 := by
  obtain ⟨m, Qs, hdeg, hQ⟩ := DprmCore.dprm_quad' 1 _ halt_shift_re
  let g : Fin 1 ⊕ Fin m → Fin (m + 1) := Sum.elim (fun _ => 0) Fin.succ
  have hz : ∀ z : Fin (m + 1) → ℤ, z ∘ g = Sum.elim (fun _ => z 0) (fun j => z j.succ) := by
    intro z; funext s; rcases s with a | b <;> rfl
  refine ⟨m, (Qs.map (rename g)).toFinset, ?_, ?_⟩
  · intro q hq
    rw [List.mem_toFinset] at hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    exact (totalDegree_rename_le _ _).trans (hdeg q0 hq0)
  · intro e
    have h1 := hQ ![e + 1]
    have he : (fun i : Fin 1 => (((![e + 1] : Fin 1 → ℕ) i : ℕ) : ℤ)) = fun _ => (e : ℤ) + 1 := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp
    have hv : (![e + 1] : Fin 1 → ℕ) 0 - 1 = e := by simp
    rw [hv, he] at h1
    rw [h1]
    simp only [List.mem_toFinset, List.forall_mem_map, eval_rename, hz]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨Fin.cons ((e : ℤ) + 1) t, by simp, ?_⟩
      simpa using ht
    · rintro ⟨z, hz0, hzq⟩
      refine ⟨fun j => z j.succ, ?_⟩
      rw [← hz0]
      exact hzq

end CDB
