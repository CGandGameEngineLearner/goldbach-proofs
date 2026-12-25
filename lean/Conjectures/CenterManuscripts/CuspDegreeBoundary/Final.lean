import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Main

/-! Final assembly of the statement. -/

namespace CDB

theorem final : (by
  classical
  exact let sol := fun (e : ℕ) (x y : RatFunc ℚ) => let X := 31 + 219*x; let Y := 166 + 219*y; Y^2 = X^2*Y + 2*3^(12*(e+1))*X^3; ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ (∀ f : MvPolynomial (Fin 2) ℤ, f.totalDegree ≤ 2 → ((∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ MvPolynomial.aeval ![x,y] f = 0) ↔ ∃ u v : ℤ, MvPolynomial.eval ![u,v] f = 0)) ∧ (let W := fun e => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ sol e x y; REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W))) := by
  intro sol
  obtain ⟨m, H, hdeg, hK⟩ := cusp_sys
  refine ⟨Am m H, (AA_fg m H).map _, ?_, fun f hf => deg2_clause m H f hf, ?_⟩
  · intro q
    constructor
    · intro hq
      obtain ⟨z, -, hz⟩ := Subalgebra.mem_map.mp hq
      exact const_int m z q hz
    · rintro ⟨z, rfl⟩
      refine Subalgebra.mem_map.mpr ⟨(z : BB m), (AA m H).intCast_mem z, ?_⟩
      simp
  · intro W
    exact DprmCore.complete_of_iff (fun e => (cubic_iff m H hdeg e).trans (hK e).symm)

end CDB
