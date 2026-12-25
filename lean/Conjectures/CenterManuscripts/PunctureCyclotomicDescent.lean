import Mathlib
import Conjectures.CenterManuscripts.PunctureCyclotomicDescent.Grid
import Conjectures.CenterManuscripts.PunctureCyclotomicDescent.Jets
import Conjectures.CenterManuscripts.PunctureCyclotomicDescent.Core
import Conjectures.CenterManuscripts.PunctureCyclotomicDescent.Cyclotomic

theorem Conjectures.CenterManuscripts.PunctureCyclotomicDescent : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∀ n₀ : ℕ, 3 ≤ n₀ → ∃ (B : Finset ℕ) (c : Polynomial ℤ) (m k r : ℕ), B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ Odd p) ∧ 0 < m ∧ 0 < k ∧ 0 < r ∧ ∀ (K : Type) [Field K] [CharZero K], let T := (RatFunc.X : RatFunc K); let N := ∏ p ∈ B, p; Irreducible (Polynomial.cyclotomic (2*N) K) → let G : Set (RatFunc K) := {T,(1-T^(2*N))⁻¹}; let L := Algebra.adjoin K G; let D := Algebra.adjoin ℤ G; let d := fun i : ℕ => if i=0 then 0 else if i=1 then k else 4*(i-1)*k; ∀ t : ℕ, 1 ≤ t → t+2 ≤ n₀ → ∀ e : ℕ, let sol := fun (x : Fin t → RatFunc K) (y z : RatFunc K) => y*(∏ i, x i)*(Polynomial.aeval T c + e*T^m + (∑ i : Fin t, T^(d (i.val+1))*(1-x i)) + T^(2*r)*z) = 1; (W e ↔ ∃ (x : Fin t → RatFunc K) (y z : RatFunc K), (∀ i, x i ∈ L) ∧ y ∈ L ∧ z ∈ L ∧ sol x y z) ∧ ∀ (x : Fin t → RatFunc K) (y z : RatFunc K), (∀ i, x i ∈ L) → y ∈ L → z ∈ L → sol x y z → (∀ i, x i ∈ D) ∧ y ∈ D ∧ z ∈ D) := by
  intro W hW n₀ hn₀
  obtain ⟨G⟩ := Punc.build_primeGrid hW.1 n₀ hn₀
  let B : Finset ℕ := insert G.pStar G.Bsmall
  have hB_prime : ∀ p ∈ B, Nat.Prime p ∧ Odd p := by
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · exact G.hpStar_prime
    · exact G.hB_prime p hpS
  refine ⟨B, G.cPoly, G.m, G.k, G.r, Finset.insert_nonempty _ _, hB_prime,
    G.hm_pos, G.hk_pos, G.hr_pos, ?_⟩
  intro K _ _ T N hirr Gset L D d t ht1 htn e sol
  obtain ⟨hN_pos, hN_odd, hN_sqf⟩ := Punc.prod_primes_odd_squarefree hB_prime
  have hN_gt1 : 1 < N := by
    have hp0 : G.pStar ∈ B := Finset.mem_insert_self _ _
    have hdvd : G.pStar ∣ N := Finset.dvd_prod_of_mem _ hp0
    have hle : G.pStar ≤ N := Nat.le_of_dvd hN_pos hdvd
    have := G.hpStar_prime.1.two_le
    omega
  let A : Set ℕ := ((N.divisors.erase 1 : Finset ℕ) : Set ℕ)
  have hL_eq : Punc.Dring K A = L := Punc.Dring_divisors_eq hN_gt1
  have hD_eq : Punc.Lring K A = D := Punc.Lring_divisors_eq hN_gt1
  have hBA : (B : Set ℕ) ⊆ A := by
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨(hB_prime p hp).1.ne_one, Finset.dvd_prod_of_mem _ hp, hN_pos.ne'⟩
  have hBsA : (G.Bsmall : Set ℕ) ⊆ A :=
    Set.Subset.trans (fun p hp => Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp)) hBA
  have hA_pos : ∀ p ∈ A, 0 < p := fun p hp =>
    Nat.pos_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_coe.mp hp)).2
  have hA_split : ∀ p ∈ A, p ∉ G.Bsmall → 2 * G.r < p := fun p hp hpNot =>
    Punc.divisors_split_gt_2r G (by omega) p (Finset.mem_coe.mp hp) hpNot
  have hRig := Punc.cyclotomic_unit_rigidity hN_gt1 hN_odd hN_sqf hirr
  have hLB_le_L : (Punc.Lring K (B : Set ℕ) : Set (RatFunc K)) ⊆ (L : Set (RatFunc K)) := by
    intro x hx
    have h1 : x ∈ Punc.Lring K A := Punc.Lring_mono hBA hx
    exact hL_eq ▸ Punc.Lring_le_Dring K A h1
  constructor
  · constructor
    · intro hWe
      obtain ⟨Xbase, _, hback⟩ := Punc.core_backward G K ht1 htn hWe
      obtain ⟨z, hxL, hyL, hzL, hsol1, _⟩ := hback (fun _ => 0)
      exact ⟨fun i => Xbase i.succ * (1 - T ^ G.pStar) ^ (0 : ℤ),
        (∏ j : Fin (t + 1), Xbase j * (1 - T ^ G.pStar) ^ (0 : ℤ))⁻¹, z,
        fun i => hLB_le_L (hxL i), hLB_le_L hyL, hLB_le_L hzL, hsol1⟩
    · rintro ⟨x, y, z, hxL, hyL, hzL, hsol0⟩
      exact (Punc.core_forward_and_descent_of_rigidity G G.hk_ge4 A hA_pos hBsA hA_split hRig
        ht1 htn e (fun i => hL_eq.symm ▸ hxL i) (hL_eq.symm ▸ hyL) (hL_eq.symm ▸ hzL) hsol0).1
  · intro x y z hxL hyL hzL hsol0
    obtain ⟨_, hxD, hyD, hzD⟩ := Punc.core_forward_and_descent_of_rigidity G G.hk_ge4 A hA_pos
      hBsA hA_split hRig ht1 htn e
      (fun i => hL_eq.symm ▸ hxL i) (hL_eq.symm ▸ hyL) (hL_eq.symm ▸ hzL) hsol0
    exact ⟨fun i => hD_eq ▸ hxD i, hD_eq ▸ hyD, hD_eq ▸ hzD⟩
