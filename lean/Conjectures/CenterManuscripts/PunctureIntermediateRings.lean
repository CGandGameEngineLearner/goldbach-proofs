import Mathlib
import Conjectures.CenterManuscripts.PunctureIntermediateRings.Grid
import Conjectures.CenterManuscripts.PunctureIntermediateRings.Jets
import Conjectures.CenterManuscripts.PunctureIntermediateRings.Core

theorem Conjectures.CenterManuscripts.PunctureIntermediateRings : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∀ n₀ : ℕ, 3 ≤ n₀ → ∃ (B : Finset ℕ) (c : Polynomial ℤ) (m k r : ℕ), B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ Odd p) ∧ 0 < m ∧ 0 < k ∧ 0 < r ∧ ∀ (K : Type) [Field K] [CharZero K], let T := (RatFunc.X : RatFunc K); let G := fun A : Set ℕ => ({T} : Set (RatFunc K)) ∪ (fun p : ℕ => (1-T^(2*p))⁻¹) '' A; ∀ E : Set ℕ, (∀ p ∈ E, Nat.Prime p ∧ 2*r < p) → let D := Algebra.adjoin ℤ (G (↑B ∪ E)); ∀ L : Subalgebra ℤ (RatFunc K), Algebra.adjoin ℤ (G ↑B) ≤ L → (L : Set (RatFunc K)) ⊆ (Algebra.adjoin K (G (↑B ∪ E)) : Set (RatFunc K)) → let d := fun i : ℕ => if i=0 then 0 else if i=1 then k else 4*(i-1)*k; ∀ t : ℕ, 1 ≤ t → t+2 ≤ n₀ → ∀ e : ℕ, let sol := fun (x : Fin t → RatFunc K) (y z : RatFunc K) => y*(∏ i, x i)*(Polynomial.aeval T c + e*T^m + (∑ i : Fin t, T^(d (i.val+1))*(1-x i)) + T^(2*r)*z) = 1; (W e ↔ ∃ (x : Fin t → RatFunc K) (y z : RatFunc K), (∀ i, x i ∈ L) ∧ y ∈ L ∧ z ∈ L ∧ sol x y z) ∧ ∀ (x : Fin t → RatFunc K) (y z : RatFunc K), (∀ i, x i ∈ L) → y ∈ L → z ∈ L → sol x y z → (∀ i, x i ∈ D) ∧ y ∈ D ∧ z ∈ D) := by
  intro W hW n₀ hn₀
  obtain ⟨Pg⟩ := Punc.build_primeGrid hW.1 n₀ hn₀
  let B : Finset ℕ := insert Pg.pStar Pg.Bsmall
  refine ⟨B, Pg.cPoly, Pg.m, Pg.k, Pg.r, Finset.insert_nonempty _ _, ?_,
    Pg.hm_pos, Pg.hk_pos, Pg.hr_pos, ?_⟩
  · intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · exact Pg.hpStar_prime
    · exact Pg.hB_prime p hpS
  · intro K _ _ T Ggen E hE D L hBL hLD d t ht1 htn e sol
    have hD_eq : D = Punc.Lring K ((B : Set ℕ) ∪ E) := rfl
    have hL_sub_Dring : (L : Set (RatFunc K)) ⊆ (Punc.Dring K ((B : Set ℕ) ∪ E) : Set (RatFunc K)) := hLD
    constructor
    · constructor
      · intro hWe
        obtain ⟨Xbase, _, hback⟩ := Punc.core_backward Pg K ht1 htn hWe
        obtain ⟨z, hxL, hyL, hzL, hsol1, _⟩ := hback (fun _ => 0)
        exact ⟨fun i => Xbase i.succ * (1 - T ^ Pg.pStar) ^ (0 : ℤ),
          (∏ j : Fin (t + 1), Xbase j * (1 - T ^ Pg.pStar) ^ (0 : ℤ))⁻¹, z,
          fun i => hBL (hxL i), hBL hyL, hBL hzL, hsol1⟩
      · rintro ⟨x, y, z, hxL, hyL, hzL, hsol0⟩
        exact (Punc.core_forward_and_descent Pg Pg.hk_ge4 E hE ht1 htn e
          (fun i => hL_sub_Dring (hxL i)) (hL_sub_Dring hyL) (hL_sub_Dring hzL) hsol0).1
    · intro x y z hxL hyL hzL hsol0
      rw [hD_eq]
      exact (Punc.core_forward_and_descent Pg Pg.hk_ge4 E hE ht1 htn e
        (fun i => hL_sub_Dring (hxL i)) (hL_sub_Dring hyL) (hL_sub_Dring hzL) hsol0).2
