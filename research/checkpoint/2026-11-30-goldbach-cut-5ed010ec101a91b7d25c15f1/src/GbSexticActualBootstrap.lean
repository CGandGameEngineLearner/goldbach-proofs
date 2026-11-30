import GbSexticCoprimeBound
import GbSexticLinkedScaleAssembly
import GbSexticForwardEnergy
import GbSexticNativeBootstrapScalars
import SexticFreeSeedActual
import SexticFreeIteration

open scoped BigOperators Classical SchwartzMap
open OAI.ActualEisensteinCubic (O)
open OAI.CanonicalQuadraticSieve (Supported mem_fullRange)
open OAI.CanonicalRowCompletion (idealRowHom)
open OAI.CompletedGauss (primaryGenerator)
open UniqueFactorizationMonoid (normalizedFactors)
open GoldbachSexticDivisorAssembly (coeffMass disk radialWeight)
open GoldbachSexticGcdEnergy (energy)
open GoldbachSexticCoprimeBound GoldbachSexticLinkedScaleAssembly GoldbachSexticForwardEnergy
open GoldbachSexticCumulativeBootstrap GoldbachSexticFreeBootstrap
open GoldbachSexticEisensteinCompletion (freeRange)

namespace GoldbachSexticActualBootstrap

local notation "Id" => Ideal O

private theorem majorant_energy_bound {α : ℝ} (hα : 7 / 6 ≤ α)
    (hU : UniformTransposedCapacity α) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ (cols : Finset Id) (a : Id → ℂ),
        (∀ J ∈ cols, Supported J) →
        (∀ J ∈ cols, ∀ P : Id, (normalizedFactors J).count P < 6) →
        (∀ J ∈ cols, (Ideal.absNorm J : ℝ) ≤ B) →
        energy (disk (2 * A)) cols (radialWeight majorantWeight (2 * A)) a ≤
          C * poissonEnvelope α ε A B * coeffMass cols a := by
  obtain ⟨H, hH, hCap⟩ := hU (ε / 20) (by positivity)
  obtain ⟨K, hK, hLocal⟩ := coprime_offDiagonal_dyad_pow_bound majorantWeight majorantSchwartz
    majorantSchwartz_apply majorantSchwartz_support hα (show 0 < ε / 20 by positivity) hH.le hCap
  have hεe : 10 * (ε / 20) = ε / 2 := by ring
  have hP : SameDyadCoprimePoissonBound majorantWeight α (ε / 2) K := by
    intro X Y hX hY cols hs hf hd a
    simpa only [poissonEnvelope, hεe, mul_assoc] using hLocal X Y hX hY cols hs hf hd a
  obtain ⟨C, hC, hCum⟩ := energy_le_cumulative_of_sameDyadCoprimePoissonBound (ε / 2) (by positivity)
  let D := C * (1 + K) * (2 : ℝ) ^ (1 + ε / 2)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A B hA hB cols a hcs hcf hcn
  have hA₀ := zero_lt_one.trans_le hA
  have hB₀ := zero_lt_one.trans_le hB
  have hmass : 0 ≤ coeffMass cols a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum := hCum majorantWeight (2 * A) B K 1 α (ε / 2) (by linarith) hB hK.le
    (show 1 ≤ α by linarith) (by positivity) majorantWeight_bounds cols a hcs hcf hcn hP
  have hpow : B ^ (ε / 2) * (A * B) ^ (ε / 2) ≤ (A * B) ^ ε := by
    calc
      _ ≤ (A * B) ^ (ε / 2) * (A * B) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB₀.le
          (le_mul_of_one_le_left hB₀.le hA) (by positivity)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (mul_pos hA₀ hB₀)]
        congr 1
        ring
  have hex : B ^ (ε / 2) * poissonEnvelope α (ε / 2) A B ≤ poissonEnvelope α ε A B := by
    unfold poissonEnvelope
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  apply hsum.trans
  calc
    _ ≤ C * (1 + K) * B ^ (ε / 2) * ((2 : ℝ) ^ (1 + ε / 2) *
        poissonEnvelope α (ε / 2) A B) * coeffMass cols a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (poissonEnvelope_double_row_le (show 1 ≤ α by linarith) hA hB) (by positivity)) hmass
    _ = D * (B ^ (ε / 2) * poissonEnvelope α (ε / 2) A B) * coeffMass cols a := by dsimp only [D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex hD.le) hmass

theorem initial_ideal_row_bound {α : ℝ} (hα : 7 / 6 ≤ α)
    (hU : UniformTransposedCapacity α) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ (rows cols : Finset Id) (a : Id → ℂ),
        (∀ I ∈ rows, Supported I) → (∀ I ∈ rows, (Ideal.absNorm I : ℝ) ≤ A) →
        (∀ J ∈ cols, Supported J) →
        (∀ J ∈ cols, ∀ P : Id, (normalizedFactors J).count P < 6) →
        (∀ J ∈ cols, (Ideal.absNorm J : ℝ) ≤ B) →
        (∑ I ∈ rows, ‖∑ J ∈ cols, a J * idealRowHom (primaryGenerator I) J‖ ^ 2) ≤
          C * poissonEnvelope α ε A B * coeffMass cols a := by
  obtain ⟨C, hC, hMajorant⟩ := majorant_energy_bound hα hU ε hε
  refine ⟨C, hC, ?_⟩
  intro A B hA hB rows cols a hrs hrn hcs hcf hcn
  exact (forward_energy_le_majorant rows cols a (zero_lt_one.trans_le hA) hrs hrn).trans
    (hMajorant A B hA hB cols a hcs hcf hcn)

private theorem raised_scale_improvement {α ε A B : ℝ} (hα : 7 / 6 ≤ α) (hε : 0 < ε)
    (hA : 1 ≤ A) (hB : 1 ≤ B) :
    poissonEnvelope α (ε / 3) (raisedCap α A B) B ≤
      3 * forwardEnvelope (nextExponent α) ε A B := by
  let A₀ := raisedCap α A B
  have hA₀ : 1 ≤ A₀ := hA.trans (le_max_left _ _)
  have hBpos := zero_lt_one.trans_le hB
  have hA₀pos := zero_lt_one.trans_le hA₀
  have hscale : A₀ * B ≤ (A * B) ^ 3 := by
    calc
      _ ≤ (A * B ^ 2) * B := mul_le_mul_of_nonneg_right (raisedCap_le_mul_sq hα hA hB) hBpos.le
      _ = A * B ^ 3 := by ring
      _ ≤ A ^ 3 * B ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : (1 : ℕ) ≤ 3)
      _ = _ := by ring
  have hpow : (A₀ * B) ^ (ε / 3) ≤ (A * B) ^ ε := by
    calc
      _ ≤ ((A * B) ^ 3) ^ (ε / 3) := Real.rpow_le_rpow (by positivity) hscale (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
  unfold poissonEnvelope forwardEnvelope
  calc
    _ ≤ (A * B) ^ ε *
          (3 * (A + B ^ nextExponent α + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ))) :=
      mul_le_mul hpow (raisedCap_error_bound hα hA hB) (by positivity) (by positivity)
    _ = _ := by ring

theorem improved_ideal_row_bound {α : ℝ} (hα : 7 / 6 ≤ α)
    (hU : UniformTransposedCapacity α) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ (rows cols : Finset Id) (a : Id → ℂ),
        (∀ I ∈ rows, Supported I) → (∀ I ∈ rows, (Ideal.absNorm I : ℝ) ≤ A) →
        (∀ J ∈ cols, Supported J) →
        (∀ J ∈ cols, ∀ P : Id, (normalizedFactors J).count P < 6) →
        (∀ J ∈ cols, (Ideal.absNorm J : ℝ) ≤ B) →
        (∑ I ∈ rows, ‖∑ J ∈ cols, a J * idealRowHom (primaryGenerator I) J‖ ^ 2) ≤
          C * forwardEnvelope (nextExponent α) ε A B * coeffMass cols a := by
  obtain ⟨C, hC, hBound⟩ := initial_ideal_row_bound hα hU (ε / 3) (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  intro A B hA hB rows cols a hrs hrn hcs hcf hcn
  let A₀ := raisedCap α A B
  have hAA₀ : A ≤ A₀ := le_max_left _ _
  have hA₀ := hA.trans hAA₀
  have hsum := hBound A₀ B hA₀ hB rows cols a hrs
    (fun I hI => (hrn I hI).trans hAA₀) hcs hcf hcn
  have hmass : 0 ≤ coeffMass cols a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply hsum.trans
  calc
    _ ≤ C * (3 * forwardEnvelope (nextExponent α) ε A B) * coeffMass cols a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (raised_scale_improvement hα hε hA hB) hC.le) hmass
    _ = _ := by ring

theorem actual_forward_improvement {α : ℝ} (hα : 7 / 6 ≤ α)
    (hU : UniformTransposedCapacity α) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ForwardFreeCapacity (nextExponent α) ε C := by
  obtain ⟨C, hC, hBound⟩ := improved_ideal_row_bound hα hU ε hε
  refine ⟨C, hC, ?_⟩
  intro rows hrs A hA hrn B hB v
  let cols := freeRange B
  let a (I : Id) : ℂ := if hI : I ∈ cols then v ⟨I, hI⟩ else 0
  have hav (I : cols) : a I.val = v I := by simp [a, I.property]
  have hcs (I : Id) (hI : I ∈ cols) : Supported I :=
    (mem_fullRange.mp (Finset.mem_filter.mp hI).1).1
  have hcf (I : Id) (hI : I ∈ cols) (P : Id) : (normalizedFactors I).count P < 6 :=
    (Finset.mem_filter.mp hI).2.2 P
  have hcn (I : Id) (hI : I ∈ cols) : (Ideal.absNorm I : ℝ) ≤ B :=
    (mem_fullRange.mp (Finset.mem_filter.mp hI).1).2
  have hline (I : Id) :
      (∑ J ∈ cols, a J * idealRowHom (primaryGenerator I) J) =
      ∑ J : cols, idealRowHom (primaryGenerator I) J.val * v J := by
    rw [← Finset.sum_coe_sort cols (fun J => a J * idealRowHom (primaryGenerator I) J)]
    apply Finset.sum_congr rfl
    intro J _
    rw [hav, mul_comm]
  have hMass : coeffMass cols a = ∑ J : cols, ‖v J‖ ^ 2 := by
    unfold coeffMass
    rw [← Finset.sum_coe_sort cols (fun J => ‖a J‖ ^ 2)]
    simp only [hav]
  have hsum := hBound A B hA hB rows cols a (fun I hI => (hrs I hI).1) hrn hcs hcf hcn
  rw [hMass] at hsum
  have hEq :
      (∑ I : rows, ‖∑ J : cols, forwardMatrix I J * v J‖ ^ 2) =
      ∑ I ∈ rows, ‖∑ J ∈ cols, a J * idealRowHom (primaryGenerator I) J‖ ^ 2 := by
    simp only [forwardMatrix, ← hline]
    exact Finset.sum_coe_sort rows (fun I => ‖∑ J ∈ cols, a J * idealRowHom (primaryGenerator I) J‖ ^ 2)
  change (∑ I : rows, ‖∑ J : cols, forwardMatrix I J * v J‖ ^ 2) ≤ _
  rw [hEq]
  exact hsum

theorem actual_uniform_improvement (α : ℝ) (hα : 7 / 6 ≤ α)
    (hU : UniformTransposedCapacity α) : UniformTransposedCapacity (nextExponent α) := by
  intro ε hε
  obtain ⟨C, hC, hF⟩ := actual_forward_improvement hα hU ε hε
  exact ⟨256 * C, by positivity, transposed_of_forward hC.le hF⟩

theorem actual_uniform_transposed_endpoint : UniformTransposedCapacity (7 / 6) :=
  uniform_transposed_endpoint (start := 2) (by norm_num)
    (fun ε hε => actual_transposed_seed ε hε.le) (fun α hα hU => actual_uniform_improvement α hα hU)

theorem improved_lattice_row_bound {α : ℝ} (hα : 7 / 6 ≤ α)
    (hU : UniformTransposedCapacity α) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ (rows : Finset O) (cols : Finset Id) (a : Id → ℂ), rows ⊆ disk A →
        (∀ J ∈ cols, Supported J) →
        (∀ J ∈ cols, ∀ P : Id, (normalizedFactors J).count P < 6) →
        (∀ J ∈ cols, (Ideal.absNorm J : ℝ) ≤ B) →
        (∑ z ∈ rows, ‖∑ J ∈ cols, a J * idealRowHom z J‖ ^ 2) ≤
          C * forwardEnvelope (nextExponent α) ε A B * coeffMass cols a := by
  obtain ⟨C, hC, hMajorant⟩ := majorant_energy_bound hα hU (ε / 3) (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  intro A B hA hB rows cols a hrows hcs hcf hcn
  let A₀ := raisedCap α A B
  have hAA₀ : A ≤ A₀ := le_max_left _ _
  have hA₀ : 1 ≤ A₀ := hA.trans hAA₀
  have hin : rows ⊆ disk A₀ := by
    intro z hz
    have hz' := hrows hz
    rw [disk, OAI.ConcretePrimeRowBridge.mem_rowNormDisk] at hz' ⊢
    exact ⟨hz'.1, hz'.2.trans (Nat.floor_mono hAA₀)⟩
  have hsmall : (∑ z ∈ rows, ‖∑ J ∈ cols, a J * idealRowHom z J‖ ^ 2) ≤
      energy (disk A₀) cols (fun _ => 1) a := by
    simpa only [energy, one_mul] using
      Finset.sum_le_sum_of_subset_of_nonneg hin (f := fun z => ‖∑ J ∈ cols, a J * idealRowHom z J‖ ^ 2)
        (fun _ _ _ => sq_nonneg _)
  have hw : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 1 ≤ majorantWeight t := by
    intro t ht
    rw [majorantWeight_at_short_radius ht.1 ht.2]
  have hmajor := disk_energy_le_weighted_double A₀ hA₀ majorantWeight (fun t => (majorantWeight_bounds t).1)
    hw cols a
  have hmass : 0 ≤ coeffMass cols a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ _ := hsmall.trans (hmajor.trans (hMajorant A₀ B hA₀ hB cols a hcs hcf hcn))
    _ ≤ C * (3 * forwardEnvelope (nextExponent α) ε A B) * coeffMass cols a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (raised_scale_improvement hα hε hA hB) hC.le) hmass
    _ = _ := by ring

end GoldbachSexticActualBootstrap

#print axioms GoldbachSexticActualBootstrap.initial_ideal_row_bound
#print axioms GoldbachSexticActualBootstrap.actual_forward_improvement
#print axioms GoldbachSexticActualBootstrap.actual_uniform_transposed_endpoint
#print axioms GoldbachSexticActualBootstrap.improved_lattice_row_bound
