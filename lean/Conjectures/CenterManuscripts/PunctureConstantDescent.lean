import Mathlib
import Conjectures.CenterManuscripts.PunctureConstantDescent.Grid
import Conjectures.CenterManuscripts.PunctureConstantDescent.Jets
import Conjectures.CenterManuscripts.PunctureConstantDescent.Core

theorem Conjectures.CenterManuscripts.PunctureConstantDescent : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ (B : Finset ℕ) (c : Polynomial ℤ) (m k r : ℕ), B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ Odd p) ∧ 0 < m ∧ 0 < k ∧ 0 < r ∧ ∀ (K : Type) [Field K] [CharZero K], let T := (RatFunc.X : RatFunc K); let L := Algebra.adjoin ℤ (({T} : Set (RatFunc K)) ∪ (fun p : ℕ => (1-T^(2*p))⁻¹) '' (B : Set ℕ)); let sol := fun (e : ℕ) (x y z : RatFunc K) => x*y*(Polynomial.aeval T c + e*T^m-T^k*x+T^(2*r)*z) = 1; let D := Algebra.adjoin K (({T} : Set (RatFunc K)) ∪ (fun p : ℕ => (1-T^(2*p))⁻¹) '' (B : Set ℕ)); ∀ e : ℕ, (W e ↔ ∃ x y z : RatFunc K, x ∈ D ∧ y ∈ D ∧ z ∈ D ∧ sol e x y z) ∧ ∀ x y z : RatFunc K, x ∈ D → y ∈ D → z ∈ D → sol e x y z → x ∈ L ∧ y ∈ L ∧ z ∈ L) := by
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
  · intro K _ _ T L sol D e
    have hsol_iff : ∀ x y z : RatFunc K,
        sol e x y z ↔ Punc.solArity G 1 e (fun _ => x) y z := by
      intro x y z
      dsimp [sol, Punc.solArity, Punc.shiftK, T]
      rw [Fin.prod_univ_one, Fin.sum_univ_one, Fin.val_zero, zero_add,
        map_add, map_pow, Polynomial.aeval_X]
      simp only [↓reduceIte]
      have hring : x * y * (Polynomial.aeval (RatFunc.X : RatFunc K) G.cPoly + RatFunc.X ^ G.k +
            (e : RatFunc K) * RatFunc.X ^ G.m - RatFunc.X ^ G.k * x + RatFunc.X ^ (2 * G.r) * z) =
          y * x * (Polynomial.aeval (RatFunc.X : RatFunc K) G.cPoly + (e : RatFunc K) * RatFunc.X ^ G.m +
            RatFunc.X ^ G.k * (1 - x) + RatFunc.X ^ (2 * G.r) * z) := by ring
      rw [hring]
    have hD_eq : D = Punc.Dring K ((B : Set ℕ) ∪ ∅) := by
      dsimp [D, T, Punc.Dring, Punc.genSet]; simp
    have hL_eq : L = Punc.Lring K ((B : Set ℕ) ∪ ∅) := by
      dsimp [L, T, Punc.Lring, Punc.genSet]; simp
    constructor
    · constructor
      · intro hWe
        obtain ⟨Xbase, _, hback⟩ := Punc.core_backward G K (t := 1) le_rfl (by omega) hWe
        obtain ⟨z, hxL, hyL, hzL, hsol1, _⟩ := hback (fun _ => 0)
        refine ⟨(Xbase 1) * (1 - T ^ G.pStar) ^ (0 : ℤ),
          (∏ j : Fin 2, Xbase j * (1 - T ^ G.pStar) ^ (0 : ℤ))⁻¹, z,
          Punc.Lring_le_Dring K _ (hxL 0), Punc.Lring_le_Dring K _ hyL,
          Punc.Lring_le_Dring K _ hzL, ?_⟩
        rw [hsol_iff]
        exact hsol1
      · rintro ⟨x, y, z, hxD, hyD, hzD, hsol0⟩
        rw [hD_eq] at hxD hyD hzD
        have hsol1 := (hsol_iff x y z).mp hsol0
        exact (Punc.core_forward_and_descent G G.hk_ge4 ∅ (by simp) le_rfl (by omega) e
          (fun _ => hxD) hyD hzD hsol1).1
    · intro x y z hxD hyD hzD hsol0
      rw [hD_eq] at hxD hyD hzD
      rw [hL_eq]
      have hsol1 := (hsol_iff x y z).mp hsol0
      have hres := Punc.core_forward_and_descent G G.hk_ge4 ∅ (by simp) le_rfl (by omega) e
        (fun _ => hxD) hyD hzD hsol1
      exact ⟨hres.2.1 0, hres.2.2.1, hres.2.2.2⟩
