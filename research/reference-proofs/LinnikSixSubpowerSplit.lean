import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
Reference typecheck and elementary implications for the frozen tasks in
`research/change-sets/linnik-six-subpower-split.json`.
-/

namespace LinnikSixSubpowerSplit

private abbrev SixSubpower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ,
      N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1) ∧
      ((∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε

private abbrev SevenSubpower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 7 → ℕ,
      N = p + q + ∑ i : Fin 7, 2 ^ (a i + 1) ∧
      ((∑ i : Fin 7, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε

private abbrev ShiftedPairBound322 : Prop :=
  by
    classical
    exact
      let C₂ : ℝ := ∏' p : Nat.Primes, if 2 < (p : ℕ) then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1
      let shiftFactor : ℕ → ℝ := fun h =>
        ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let jtPairs : ℕ → ℕ → ℕ := fun N h =>
        ((Finset.Icc 1 (N - h)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + h))).card
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ h : ℕ, 0 < h → (h : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) → Even h →
          (jtPairs N h : ℝ) ≤
            ((161 / 25 : ℝ) + ε) * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * shiftFactor h

private abbrev BadArcDim59 : Prop :=
  by
    classical
    exact
      let GRH : Prop :=
        ∀ (d : ℕ) (_ : NeZero d), ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
          ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℕ → ℝ → ℂ := fun N t =>
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * E ((n : ℝ) * t)
      let digit16 : ℕ → ℕ → ℕ → Fin 16 := fun r a q =>
        ⟨Nat.mod ((16 ^ (r + 1) * a) / q) 16, Nat.mod_lt _ (by decide)⟩
      GRH → ∀ ε : ℝ, 0 < ε → ∀ κ : ℝ, 0 < κ → ∀ Cw : ℝ, 0 < Cw →
        ∀ W : ∀ k : ℕ, Finset (Fin k → Fin 16),
          (∀ k : ℕ, 1 ≤ k → ((W k).card : ℝ) ≤ Cw * ((16 ^ k : ℕ) : ℝ) ^ (59 / 100 : ℝ)) →
          ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
            let η : ℝ := min (ε / 4) (1 / 16)
            let m : ℕ := ⌊η * (Real.log (N : ℝ) / Real.log 2)⌋₊
            let Q : ℕ := 2 ^ m
            let R : ℕ := 2 ^ (m / 2)
            let B : Set ℝ := {t : ℝ | ∃ q a : ℕ, R ≤ q ∧ q ≤ Q ∧ a < q ∧ Nat.Coprime a q ∧
              (fun i : Fin (Nat.log 4 (2 * q) + 1) => digit16 i.1 a q) ∈ W (Nat.log 4 (2 * q) + 1) ∧
              |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ))}
            intervalIntegral (B.indicator (fun t => ‖S N t‖ ^ 2)) (0 : ℝ) 1 MeasureTheory.volume ≤
              κ * (N : ℝ)

private lemma rpow_half_add_two_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      ((N - 2 : ℕ) : ℝ) ^ (ε / 2) + 2 ≤ (N : ℝ) ^ ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hhalf).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) 3)
  refine ⟨max N₁ 4, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have h3 : (3 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := hN₁ N hN1
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsub : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
  have hpow : ((N - 2 : ℕ) : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hsub hhalf.le
  have hsq : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ))]
    congr 1; ring
  nlinarith

/-- The six-power subpower-shift parent strictly implies the seven-power intermediate target. -/
theorem six_subpower_implies_seven_subpower : SixSubpower → SevenSubpower := by
  intro h6 ε hε
  obtain ⟨N₀, hN₀⟩ := h6 (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := rpow_half_add_two_le hε
  refine ⟨max (N₀ + 2) N₁, fun N hN hEven => ?_⟩
  have hN2 : N₀ ≤ N - 2 := by
    have : N₀ + 2 ≤ N := le_trans (le_max_left _ _) hN
    omega
  have hEven2 : Even (N - 2) := by
    rcases hEven with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      have : 2 ≤ k + k := by
        have := le_trans (le_max_left _ _) hN
        omega
      omega
    exact ⟨k - 1, by omega⟩
  obtain ⟨p, q, hp, hq, a, hsum, hbd⟩ := hN₀ (N - 2) hN2 hEven2
  let a7 : Fin 7 → ℕ := Fin.cons 0 a
  have hsum7 : ∑ i : Fin 7, (2 : ℕ) ^ (a7 i + 1) = 2 + ∑ i : Fin 6, 2 ^ (a i + 1) := by
    simp [a7, Fin.sum_univ_succ]
  refine ⟨p, q, hp, hq, a7, ?_, ?_⟩
  · have hge2 : 2 ≤ N := by
      have := le_trans (le_max_left _ _) hN
      omega
    omega
  · rw [hsum7, Nat.cast_add, Nat.cast_ofNat]
    have hstep := hN₁ N (le_trans (le_max_right _ _) hN)
    linarith

/-- Specializing `ShiftedPairBound322` to `h = 2` recovers the twin-prime upper bound `3.22`
(strictly improving Lichtman 2023 Theorem 1.1's `3.2290`). -/
theorem shifted_pair_bound_implies_twin_record :
    ShiftedPairBound322 →
      let C₂ : ℝ := ∏' p : Nat.Primes, if 2 < (p : ℕ) then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1
      let jtPairs : ℕ → ℕ → ℕ := fun N h =>
        ((Finset.Icc 1 (N - h)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + h))).card
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        (jtPairs N 2 : ℝ) ≤ ((161 / 25 : ℝ) + ε) * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  intro hPB C₂ jtPairs ε hε
  obtain ⟨N₀, _, hN₀⟩ := hPB ε hε
  refine ⟨max N₀ 16, le_max_right _ _, fun N hN => ?_⟩
  have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have h2le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h16eq : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos : (0 : ℝ) ≤ 2 := by norm_num
      have : ((16 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (2 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
        norm_num
      exact (pow_left_inj₀ (Real.rpow_nonneg (by norm_num) _) hpos (by norm_num)).mp this |>.symm
    rw [h16eq]
    exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hspec := hN₀ N (le_trans (le_max_left _ _) hN) 2 (by decide) (by simpa using h2le) ⟨1, rfl⟩
  have hsf : (∏ p ∈ (2 : ℕ).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
    have hfilt : (2 : ℕ).primeFactors.filter (fun p => 2 < p) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
      intro hp hgt
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp.2.1
      omega
    rw [hfilt, Finset.prod_empty]
  dsimp only [C₂, jtPairs]
  simpa [hsf] using hspec

end LinnikSixSubpowerSplit
