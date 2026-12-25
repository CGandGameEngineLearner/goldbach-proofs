import Mathlib
import Conjectures.CenterManuscripts.PunctureCubicEncoding.Grid
import Conjectures.CenterManuscripts.PunctureCubicEncoding.Jets
import Conjectures.CenterManuscripts.PunctureCubicEncoding.Core

theorem Conjectures.CenterManuscripts.PunctureCubicEncoding : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ (B : Finset ℕ) (c : Polynomial ℤ) (m k r : ℕ), B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ Odd p) ∧ 0 < m ∧ 0 < k ∧ 0 < r ∧ let T := (RatFunc.X : RatFunc ℚ); let L := Algebra.adjoin ℤ (({T} : Set (RatFunc ℚ)) ∪ (fun p : ℕ => (1-T^(2*p))⁻¹) '' (B : Set ℕ)); let sol := fun (e : ℕ) (x y z : RatFunc ℚ) => x*y*(Polynomial.aeval T c + e*T^m-T^k*x+T^(2*r)*z) = 1; ∀ e : ℕ, (W e ↔ ∃ x y z : RatFunc ℚ, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ sol e x y z)) := by
  intro W hW
  obtain ⟨G⟩ := Punc.build_primeGrid hW.1 3 (le_refl 3)
  let B : Finset ℕ := insert G.pStar G.Bsmall
  refine ⟨B, G.cPoly + Polynomial.X ^ G.k, G.m, G.k, G.r, Finset.insert_nonempty _ _, ?_,
    G.hm_pos, G.hk_pos, G.hr_pos, ?_⟩
  · intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · exact G.hpStar_prime
    · exact G.hB_prime p hpS
  · intro T L sol e
    have hsol_iff : ∀ x y z : RatFunc ℚ,
        sol e x y z ↔ Punc.solArity G 1 e (fun _ => x) y z := by
      intro x y z
      dsimp [sol, Punc.solArity, Punc.shiftK, T]
      rw [Fin.prod_univ_one, Fin.sum_univ_one, Fin.val_zero, zero_add,
        map_add, map_pow, Polynomial.aeval_X]
      simp only [↓reduceIte]
      have hring : x * y * (Polynomial.aeval (RatFunc.X : RatFunc ℚ) G.cPoly + RatFunc.X ^ G.k +
            (e : RatFunc ℚ) * RatFunc.X ^ G.m - RatFunc.X ^ G.k * x + RatFunc.X ^ (2 * G.r) * z) =
          y * x * (Polynomial.aeval (RatFunc.X : RatFunc ℚ) G.cPoly + (e : RatFunc ℚ) * RatFunc.X ^ G.m +
            RatFunc.X ^ G.k * (1 - x) + RatFunc.X ^ (2 * G.r) * z) := by ring
      rw [hring]
    have hL_sub_D : (L : Set (RatFunc ℚ)) ⊆ (Punc.Dring ℚ ((B : Set ℕ) ∪ ∅) : Set (RatFunc ℚ)) := by
      have h1 : L = Punc.Lring ℚ ((B : Set ℕ) ∪ ∅) := by
        dsimp [L, T, Punc.Lring, Punc.genSet]; simp
      rw [h1]
      exact Punc.Lring_le_Dring ℚ _
    constructor
    · intro hWe
      obtain ⟨Xbase, _, hback⟩ := Punc.core_backward G ℚ (t := 1) le_rfl (by omega) hWe
      obtain ⟨z, hxL, hyL, hzL, hsol1, _⟩ := hback (fun _ => 0)
      refine ⟨(Xbase 1) * (1 - T ^ G.pStar) ^ (0 : ℤ),
        (∏ j : Fin 2, Xbase j * (1 - T ^ G.pStar) ^ (0 : ℤ))⁻¹, z,
        hxL 0, hyL, hzL, ?_⟩
      rw [hsol_iff]
      exact hsol1
    · rintro ⟨x, y, z, hxL, hyL, hzL, hsol0⟩
      have hsol1 := (hsol_iff x y z).mp hsol0
      exact (Punc.core_forward_and_descent G G.hk_ge4 ∅ (by simp) le_rfl (by omega) e
        (fun _ => hL_sub_D hxL) (hL_sub_D hyL) (hL_sub_D hzL) hsol1).1
