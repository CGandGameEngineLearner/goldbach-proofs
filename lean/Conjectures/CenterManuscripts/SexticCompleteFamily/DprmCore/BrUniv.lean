import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrHalt
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrQuad

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Bridges B6 and B7: T1 implies T4 (universal pair) and T5 (complete set), and T3
implies the quadratic complete set statement (T5 sub 2).
-/

namespace DprmCore

open Encodable Nat.Partrec MvPolynomial

/-- T4 from T1. -/
theorem dprmUniversal_of_nat (h : DPRMNat) : DPRMUniversal := by
  obtain ⟨m, U, hU⟩ := h 2 _ rePred_halt2
  refine ⟨m, U, fun W hW => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := rePred_code hW
    refine ⟨encode c, fun e => ?_⟩
    rw [hc e, ← hU ![encode c, e]]
    simp
  · refine haltSet_re.of_eq fun p => ?_
    rw [← hU ![p.unpair.1, p.unpair.2]]
    simp [haltSet]

/-- T5 from T1. -/
theorem dprmComplete_of_nat (h : DPRMNat) : DPRMComplete := by
  obtain ⟨m, Q, hQ⟩ := h 1 _ (rePred_fin1 haltSet_re)
  refine ⟨m, Q, ?_⟩
  exact complete_of_iff fun e => (hQ ![e]).symm

/-- T5 sub 2 from T3. -/
theorem dprmQuadComplete_of_quad (h : DPRMQuadSystem) : DPRMQuadComplete := by
  obtain ⟨m, Qs, hdeg, hQ⟩ := h 1 _ (rePred_fin1 haltSet_re)
  let g : Fin 1 ⊕ Fin m → Fin (m + 1) := Sum.elim (fun _ => 0) Fin.succ
  have hz : ∀ z : Fin (m + 1) → ℤ, z ∘ g = Sum.elim (fun _ => z 0) (fun j => z j.succ) := by
    intro z; funext s; rcases s with a | b <;> rfl
  refine ⟨m, Qs.map (rename g), ?_, ?_⟩
  · intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    exact (totalDegree_rename_le _ _).trans (hdeg q0 hq0)
  · refine complete_of_iff fun e => ?_
    have he : (fun i : Fin 1 => ((![e] i : ℕ) : ℤ)) = fun _ => (e : ℤ) := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    rw [show haltSet e ↔ _ from hQ ![e], he]
    simp only [List.forall_mem_map, eval_rename, hz]
    constructor
    · rintro ⟨z, hz0, hzq⟩
      refine ⟨fun j => z j.succ, ?_⟩
      rw [← hz0]
      exact hzq
    · rintro ⟨t, ht⟩
      refine ⟨Fin.cons (e : ℤ) t, by simp, ?_⟩
      simpa using ht

end DprmCore
