import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrFinal
import Conjectures.CenterManuscripts.SexticCompleteFamily.Subring

/-! Assembly of Conjectures.CenterManuscripts.SexticCompleteFamily from DprmCore and Subring. -/

open Polynomial

namespace SCF
noncomputable section

theorem main :
    ∀ N : ℕ, Nat.Prime N → 5 ≤ N → N ≠ 11 → N ≠ 53 →
      let d : ℤ := 17 * (2 ^ N - 1)
      ∀ a b : ℤ, d ∣ 7 * a - 45000 → d ∣ 7 * b - 27000 →
        ∃ A : Subalgebra ℤ (RatFunc ℚ),
          A.FG ∧
          (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧
          (let W := fun e : ℕ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧
            (let U : Polynomial (RatFunc ℚ) := Polynomial.X
             let V := (U - 1) * (U - 2)
             Polynomial.resultant
               (V ^ 2 * (U ^ 2 + Polynomial.C ((d : RatFunc ℚ) * e) * U + 1) -
                 Polynomial.C (a + d * x) * U)
               (V ^ 3 - Polynomial.C (b + d * y) * U) = 0)
           REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) := by
  intro N hN h5 h11 h53 d a b ha hb
  let P : Cfg := ⟨N, hN, h5, h11, h53, a, b, ha, hb⟩
  obtain ⟨m, Qs, hQs, hRE, hComp⟩ := DprmCore.dprm_complete_quad
  let A : Subalgebra ℤ (RatFunc ℚ) := (Asub P (m + 1) Qs).map (iZ P (m + 1))
  have hmemA : ∀ x : RatFunc ℚ, x ∈ A ↔ ∃ b ∈ Asub P (m + 1) Qs, io P (m + 1) b = x :=
    fun _ => Subalgebra.mem_map
  refine ⟨A, (Asub_fg P (m + 1) Qs).map _, ?_, ?_⟩
  · intro r
    constructor
    · intro hr
      obtain ⟨b0, -, hb0⟩ := (hmemA _).mp hr
      exact const_int P (m + 1) b0 r hb0
    · rintro ⟨z, rfl⟩
      rw [map_intCast]
      have hz := A.algebraMap_mem z
      rwa [eq_intCast] at hz
  · have hW_eq : (fun e : ℕ => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧
          (let U : Polynomial (RatFunc ℚ) := Polynomial.X
           let V := (U - 1) * (U - 2)
           Polynomial.resultant
             (V ^ 2 * (U ^ 2 + Polynomial.C ((d : RatFunc ℚ) * e) * U + 1) -
               Polynomial.C (a + d * x) * U)
             (V ^ 3 - Polynomial.C (b + d * y) * U) = 0)) =
        (fun e : ℕ => ∃ n : Fin (m + 1) → ℤ, n 0 = (e : ℤ) ∧ ∀ g ∈ Qs, MvPolynomial.eval n g = 0) := by
      funext e
      apply propext
      constructor
      · rintro ⟨x, y, hx, hy, hq⟩
        obtain ⟨xb, hxb, rfl⟩ := (hmemA _).mp hx
        obtain ⟨yb, hyb, rfl⟩ := (hmemA _).mp hy
        exact backward_sol P m Qs hQs e xb yb hxb hyb hq
      · rintro ⟨n, hn0, hn⟩
        obtain ⟨hx, hy, hq⟩ := forward_sol P m Qs hQs e n hn0 hn
        exact ⟨io P (m + 1) (Xn P (m + 1) e n), io P (m + 1) (Yn P (m + 1) n),
          (hmemA _).mpr ⟨_, hx, rfl⟩, (hmemA _).mpr ⟨_, hy, rfl⟩, hq⟩
    dsimp only
    rw [hW_eq]
    exact ⟨hRE, hComp⟩

end
end SCF
