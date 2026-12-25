import Mathlib
import Conjectures.CenterManuscripts.PunctureUniformArity.Grid
import Conjectures.CenterManuscripts.PunctureUniformArity.Jets
import Conjectures.CenterManuscripts.PunctureUniformArity.Core

theorem Conjectures.CenterManuscripts.PunctureUniformArity : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∀ n₀ : ℕ, 3 ≤ n₀ → ∃ (B : Finset ℕ) (c : Polynomial ℤ) (m k r : ℕ), B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ Odd p) ∧ 0 < m ∧ 0 < k ∧ 0 < r ∧ let T := (RatFunc.X : RatFunc ℚ); let L := Algebra.adjoin ℤ (({T} : Set (RatFunc ℚ)) ∪ (fun p : ℕ => (1-T^(2*p))⁻¹) '' (B : Set ℕ)); let d := fun i : ℕ => if i=0 then 0 else if i=1 then k else 4*(i-1)*k; ∀ t : ℕ, 1 ≤ t → t+2 ≤ n₀ → ∀ e : ℕ, (W e ↔ ∃ (x : Fin t → RatFunc ℚ) (y z : RatFunc ℚ), (∀ i, x i ∈ L) ∧ y ∈ L ∧ z ∈ L ∧ y*(∏ i, x i)*(Polynomial.aeval T c + e*T^m + (∑ i : Fin t, T^(d (i.val+1))*(1-x i)) + T^(2*r)*z) = 1)) := by
  intro W hW n₀ hn₀
  obtain ⟨G⟩ := Punc.build_primeGrid hW.1 n₀ hn₀
  let B : Finset ℕ := insert G.pStar G.Bsmall
  refine ⟨B, G.cPoly, G.m, G.k, G.r, Finset.insert_nonempty _ _, ?_,
    G.hm_pos, G.hk_pos, G.hr_pos, ?_⟩
  · intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · exact G.hpStar_prime
    · exact G.hB_prime p hpS
  · intro T L d t ht1 htn e
    have hL_sub_D : (L : Set (RatFunc ℚ)) ⊆ (Punc.Dring ℚ ((B : Set ℕ) ∪ ∅) : Set (RatFunc ℚ)) := by
      have h1 : L = Punc.Lring ℚ ((B : Set ℕ) ∪ ∅) := by
        dsimp [L, T, Punc.Lring, Punc.genSet]; simp
      rw [h1]
      exact Punc.Lring_le_Dring ℚ _
    constructor
    · intro hWe
      obtain ⟨Xbase, _, hback⟩ := Punc.core_backward G ℚ ht1 htn hWe
      obtain ⟨z, hxL, hyL, hzL, hsol1, _⟩ := hback (fun _ => 0)
      exact ⟨fun i => Xbase i.succ * (1 - T ^ G.pStar) ^ (0 : ℤ),
        (∏ j : Fin (t + 1), Xbase j * (1 - T ^ G.pStar) ^ (0 : ℤ))⁻¹, z,
        hxL, hyL, hzL, hsol1⟩
    · rintro ⟨x, y, z, hxL, hyL, hzL, hsol0⟩
      exact (Punc.core_forward_and_descent G G.hk_ge4 ∅ (by simp) ht1 htn e
        (fun i => hL_sub_D (hxL i)) (hL_sub_D hyL) (hL_sub_D hzL) hsol0).1
