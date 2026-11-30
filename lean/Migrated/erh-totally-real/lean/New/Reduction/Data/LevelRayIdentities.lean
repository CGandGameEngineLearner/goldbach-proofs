import New.Reduction.Data.RayCycDensityOfRay
import New.Reduction.Data.PrincipalRayPhysicalRange

/-!
# The two arithmetic identifications of the principal-level prime count

`LevelRayPrimeIdealIdentities B q` asks, on every field `J = H_q(μ_{G · ∏ t})` of the level
sieve, for the density identity `rayCycDensity = [B : ℚ] / [J : ℚ]` and for the equality of the
split-prime tent sum of `J` with the prime-ideal sum over the base `B`, on windows beyond
`q · M · |disc B|`. Both hold for every totally complex Galois base and every modulus. With
`Parameters.eventually_levelRay_relative_counts` this gives the relative tent estimates at the
physical centres with no hypothesis left.
-/

noncomputable section

open Real Filter NumberField Finset
open scoped Classical

namespace New

/-- **The prime-ideal identities hold for every totally complex Galois base and every modulus.** -/
theorem levelRayPrimeIdealIdentities (B : Type) [Field B] [NumberField B] [IsGalois ℚ B]
    [IsTotallyComplex B] [Algebra B Ω] (q : ℕ) [NeZero q] :
    LevelRayPrimeIdealIdentities B q := by
  intro V _ t _ M J _ hI hV
  have hJ : (0 : ℝ) < Module.finrank ℚ J := Nat.cast_pos.mpr Module.finrank_pos
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr NeZero.one_le
  have hd1 : (1 : ℝ) ≤ ((discr B).natAbs : ℝ) :=
    Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero B))
  have hqV : (q : ℝ) ≤ Real.exp V := by
    refine le_trans ?_ hV
    calc (q : ℝ) = q * 1 * 1 := by ring
      _ ≤ q * M * ((discr B).natAbs : ℝ) := by gcongr
  have hMV : (M : ℝ) ≤ Real.exp V := by
    refine le_trans ?_ hV
    calc (M : ℝ) = 1 * M * 1 := by ring
      _ ≤ q * M * ((discr B).natAbs : ℝ) := by gcongr
  have hdV : ((discr B).natAbs : ℝ) ≤ Real.exp V := by
    refine le_trans ?_ hV
    calc ((discr B).natAbs : ℝ) = 1 * 1 * ((discr B).natAbs : ℝ) := by ring
      _ ≤ q * M * ((discr B).natAbs : ℝ) := by gcongr
  refine ⟨?_, levelSplitTent_eq_t14SplitPrimeIdealSum B q M hqV hMV hdV hI⟩
  rw [eq_div_iff hJ.ne']
  exact rayCycDensity_mul_finrank_rayCyclotomic B q M

/-- **The relative split-prime tent estimates at the physical centres, with no hypothesis.** -/
theorem Parameters.eventually_levelRay_relative_counts_unconditional {k : Type} [Field k]
    [NumberField k] [IsTotallyReal k] (P : Parameters k) (B : Type) [Field B] [NumberField B]
    [Algebra P.F B] [Algebra B Ω] [IsGalois ℚ B] :
    let C := sqrt (100 * P.q₀ * P.d + 2)
    let W : ℕ → ℝ := fun x ↦ exp (C * sqrt (log x * log (log x)))
    ∀ᶠ x : ℕ in atTop, ∀ s : ℕ, s ≤ 32 * log x →
      ∀ L ∈ Set.Icc (W x ^ 6) (W x ^ 6 + 1),
        2 ^ 20 * (levelRaySize B (P.q₂ s ^ 2)) ^ 2 ≤ 21 * L / 2 ∧
          LevelRaySplitTentRelEstimates B (P.q₂ s ^ 2) (21 * L / 2) := by
  have : IsTotallyComplex B := isTotallyComplex_of_algebra P.F B
  exact P.eventually_levelRay_relative_counts B fun s ↦ levelRayPrimeIdealIdentities B (P.q₂ s ^ 2)

/-- **Unconditional subpower admissible-data constructor with fixed-ray principal level pairs
(zero `h_scale`, zero `h_window`, zero `levelRaySize` hypothesis, zero `LevelRaySplitTentRelEstimates`
hypothesis, zero `LevelRayPrimeIdealIdentities` hypothesis):**
for every totally real `k`, every `P : Parameters k`, every `S : P.SourceProfile`, and every fixed
Galois radical base `B / ℚ` containing `P.F`, produces `D : Data P` at every large `x` with
`D.src = S` and full `PrincipalRayPairSpec` (including `q₂² ∣ D.piMBar - 1`, exact predecessor gcd
`Units.torsionOrder (localRayFixedField B (P.q₂ D.towerExp ^ 2))`, and both predecessor weights). -/
theorem eventually_exists_data_subpower_principal_ray {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (S : P.SourceProfile) (B : Type) [Field B]
    [NumberField B] [Algebra P.F B] [IsGalois ℚ B] [Algebra B Ω] :
    let C : ℝ := Real.sqrt (100 * P.q₀ * P.d + 2)
    let W : ℕ → ℝ := fun x ↦ exp (C * Real.sqrt (log x * log (log x)))
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.x = x ∧ D.src = S ∧
      D.logB ≤ 2 * exp (6 * C * Real.sqrt (log x * log (log x))) ∧ (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧
      W x - 1 ≤ D.logX₁ ∧
      PrincipalRayPairSpec P B D.towerExp D.logB (D.levelPrime 0) (D.levelPrime 1) D.piMBar :=
  eventually_exists_data_subpower_of_rel_tents P S B
    (P.eventually_levelRay_relative_counts_unconditional B)

end New

end
