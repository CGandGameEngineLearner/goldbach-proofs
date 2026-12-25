import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Completion
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Shell

namespace SunLow

set_option maxHeartbeats 800000 in
theorem assemble (hp : PrimeBound) : (by
  classical
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let L : ℕ := 16 * 3 * 577
  let FourthPowerFree : ℕ → Prop := fun N => 1 ≤ N ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)
  let rho : ℕ → ℕ → ℕ := fun d N =>
    ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
  let Rlift : ℕ → ℕ → ℕ → (ℕ × ℕ) → ℕ := fun d r N ξ =>
    ((Finset.range d ×ˢ Finset.range d).filter
      (fun z => z.1 % r = ξ.1 % r ∧ z.2 % r = ξ.2 % r ∧ F0 z.1 z.2 % d = N % d)).card
  let kappa : ℕ → ℕ := fun d =>
    ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2)
  let chi4 : ℕ → ℤ := fun n =>
    if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  let P_LargeProj : Prop :=
    ∀ W : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ W →
      (∀ u, 0 ≤ W u) →
      (∀ u, W u ≠ 0 →
        (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
      ∀ A : ℝ, 0 < A →
        ∃ B C K : ℝ, 0 < B ∧ 0 < C ∧ 0 < K ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
          ∀ (P N a0 t0 v D1 D2 : ℕ),
            N0 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
            FourthPowerFree N →
            a0 < L → t0 < L → v ≤ 2 →
            (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) →
            P ^ 2 / 4 ≤ D1 → D1 ≤ D2 → D2 ≤ 4 * P ^ 2 →
            let GA : ℝ :=
              (Real.log (P : ℝ)) ^ C * Real.exp (B * (Real.log (Real.log (P : ℝ))) ^ 2)
            let Dset : Finset ℕ :=
              (Finset.Icc D1 D2).filter (fun d => Nat.Coprime d L)
            let box : Finset (ℕ × ℕ) :=
              (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
                (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
            let Wsum : ℝ :=
              ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
            let Adg : ℕ → ℕ → ℝ := fun d g =>
              (1 / ((g : ℝ) ^ 2)) *
                ∑ ξ ∈ box,
                  W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) * (Rlift d (d / g) N ξ : ℝ)
            let Zd : ℕ → ℝ := fun d => ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * Wsum
            |∑ d ∈ Dset,
              ∑ g ∈ (d.divisors.filter Squarefree).filter (fun g : ℕ => GA ≤ (g : ℝ)),
                (chi4 d : ℝ) * ((ArithmeticFunction.moebius g : ℤ) : ℝ) * (Adg d g - Zd d)| ≤
              K * (P : ℝ) ^ 2 / (Real.log (P : ℝ)) ^ A
  exact
    (∀ W : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ W →
      (∀ u, 0 ≤ W u) →
      (∀ u, W u ≠ 0 →
        (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
      ∀ (k : ℕ) (ε : ℝ), 0 < ε →
        ∃ M : ℝ, 0 < M ∧
          ∀ (P N Y a0 t0 : ℕ) (C : ℕ → ℝ),
            1 ≤ P → 1 ≤ N → N ≤ 2 * P ^ 4 → 1 ≤ Y → Y ≤ 2 * P ^ 4 →
            a0 < L → t0 < L →
            (∀ m : ℕ, |C m| ≤ (m.divisors.card : ℝ) ^ k) →
            let box : Finset (ℕ × ℕ) :=
              (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
                (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
            let Wsum : ℝ :=
              ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
            let rm : ℕ → ℝ := fun r =>
              (∑ ξ ∈ box,
                if F0 ξ.1 ξ.2 % r = N % r then
                  W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
                else 0) -
              ((rho r N : ℝ) / ((r : ℝ) ^ 2)) * Wsum
            let EL : ℕ → ℝ := fun d =>
              (1 / (d : ℝ)) *
                ∑ r ∈ d.divisors,
                  ((ArithmeticFunction.moebius (d / r) : ℤ) : ℝ) * (r : ℝ) * rm r
            |∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L), C d * EL d| ≤
              M * (Y : ℝ) ^ ((3 : ℝ) / 2) * (P : ℝ) ^ ε) ∧
    (P_LargeProj →
      ∀ W : ℝ × ℝ → ℝ,
        ContDiff ℝ ⊤ W →
        (∀ u, 0 ≤ W u) →
        (∀ u, W u ≠ 0 →
          (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
        ∀ ε : ℝ, 0 < ε →
          ∃ B C1 C2 K : ℝ, 0 < B ∧ 0 < C1 ∧ 0 < C2 ∧ 0 < K ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
            ∀ (P N a0 t0 v : ℕ),
              N0 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
              FourthPowerFree N →
              a0 < L → t0 < L → v ≤ 2 →
              (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) →
              let G : ℝ :=
                (Real.log (P : ℝ)) ^ C2 * Real.exp (C1 * (Real.log (Real.log (P : ℝ))) ^ 2)
              let Dfull : Finset ℕ :=
                (Finset.Icc (P ^ 2 / 2) (2 * P ^ 2)).filter (fun d => Nat.Coprime d L)
              let Dcore : Finset ℕ :=
                Dfull.filter (fun d => (kappa d : ℝ) < (Real.log (P : ℝ)) ^ B)
              let box : Finset (ℕ × ℕ) :=
                (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
                  (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
              let Wsum : ℝ :=
                ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
              let Adg : ℕ → ℕ → ℝ := fun d g =>
                (1 / ((g : ℝ) ^ 2)) *
                  ∑ ξ ∈ box,
                    W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) * (Rlift d (d / g) N ξ : ℝ)
              let Zd : ℕ → ℝ := fun d => ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * Wsum
              let term : ℕ → ℕ → ℝ := fun d g =>
                (chi4 d : ℝ) * ((ArithmeticFunction.moebius g : ℤ) : ℝ) * (Adg d g - Zd d)
              |(∑ d ∈ Dfull, ∑ g ∈ d.divisors.filter Squarefree, term d g) -
               (∑ d ∈ Dcore, ∑ g ∈ (d.divisors.filter Squarefree).filter (fun g : ℕ => (g : ℝ) < G), term d g)| ≤
                K * (P : ℝ) ^ 2 / (Real.log (P : ℝ)) ^ (1 - ε))) := by
  classical
  dsimp only
  refine ⟨?_,shell⟩
  intro W hw _ hs k ε he
  obtain ⟨K,hK,j,hlocal⟩ := local_estimates hp hw hs
  obtain ⟨M,hM,h⟩ := aggregate he hK j k
  refine ⟨M,hM,?_⟩
  intro P N Y a b C hP hN hNP hY hYP _ _ hc
  have hr (r : ℕ) (hmem : r ∈ modSet Y) := hlocal P a b r N hP
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1 (Finset.mem_filter.mp hmem).2
  have hv := h P N Y (discrepancy (box P a b) (sample W P) N) C hP hN hNP hY hYP hc hr
  rw [box_eq] at hv
  exact hv

end SunLow
