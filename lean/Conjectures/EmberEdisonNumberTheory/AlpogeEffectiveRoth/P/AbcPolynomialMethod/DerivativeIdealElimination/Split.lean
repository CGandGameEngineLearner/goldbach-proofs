module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def elimInr_9 : elimInr (depInProof_17 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def matrixZMod : idealMvPowerSeries K (depInProof_17 (m + 1)) := X (elimInr_9 m) ^ p ^ m - X (elimInr_5 (m + 1))

theorem elimInrEqOne_2 : ((p ^ m : ℕ) : ℝ) * natDegreeBound p (elimInr_9 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natDegreeBound p (elimInr_9 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem elimInrEqOne : natDegreeBound p (elimInr_5 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natDegreeBound p (elimInr_5 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem matrixZModMemSubmoduleDep_2 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6Impl : ω 6 = 1) : matrixZMod p K m ∈ submoduleDep_2 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (elimInr_9 m) (p ^ m)
    rwa [show ω (elimInr_9 m).1.1 = 1 from h4, one_mul, elimInrEqOne_2] at this
  · have := depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) 1
    rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Impl, elimInrEqOne, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem elimInrMemSubmoduleDep_2 {ω : Fin 7 → ℝ} (h6Impl : ω 6 = 1) (k : ℕ) :
    (X (elimInr_5 (m + 1)) ^ k : idealMvPowerSeries K (depInProof_17 (m + 1))) ∈ submoduleDep_2 p _ K ω k := by
  have := depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) k
  rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Impl, elimInrEqOne, mul_one, mul_one] at this

theorem depIdentity_35 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : elimInr dep) (h : w.1.2 = 0) :
    algebraicIndependentEqZero dep K (wittVector_2 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (aevalIdentity p dep K w.1.1).coeff w.1.2 = X w := by rw [← depEqCoeff (K := K), depEqQ]
  rw [algebraicIndependentEqZero, depEqCoeff, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, wittVectorIdentity_8]

theorem wittVectorEqMatrixZMod [CharP K p] (z : Fin 3 → ℤ) : algebraicIndependentEqZero _ K (wittVector_2 p K (sig v e z)) (matrixZMod p K m) = matrixZMod p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : algebraicIndependentEqZero _ K (wittVector_2 p K (sig v e z)) (X (elimInr_9 m)) = C (z 1 : K) + X (elimInr_9 m) := depIdentity_35 (sig v e z) _ rfl
  have h6Impl : algebraicIndependentEqZero _ K (wittVector_2 p K (sig v e z)) (X (elimInr_5 (m + 1))) = C (z 1 : K) + X (elimInr_5 (m + 1)) :=
    depIdentity_35 (sig v e z) _ rfl
  rw [matrixZMod, map_sub, map_pow, h4, h6Impl, add_pow_char_pow, ← map_pow, hz]
  ring

theorem matrixZModMemSubmoduleDep [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    matrixZMod p K m ^ i ∈ submoduleDep_4 _ K (wittVector_2 p K (sig v e z)) (valuationLtOne_2 ackMembership) θ := by
  show algebraicIndependentEqZero _ K (wittVector_2 p K (sig v e z)) (matrixZMod p K m ^ i) ∈ submoduleDep_7 p _ K (valuationLtOne_2 ackMembership) θ
  rw [map_pow, wittVectorEqMatrixZMod]
  have h := matrixZModMemSubmoduleDep_2 (p := p) (K := K) (m := m) (ω := valuationLtOne_2 ackMembership) (by simp [valuationLtOne_2, ackMembership]) (by simp [valuationLtOne_2, ackMembership])
  exact qMemSubmoduleDep_2 (qMemSubmoduleDep_5 (powMemDep_2 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : idealMvPowerSeries K (depInProof_17 (m + 1))}
    (hB : X (elimInr_9 m) ^ (p ^ m * k) * B ∈ submoduleDep_5 p _ K N) :
    X (elimInr_9 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, submoduleDep_4 _ K (wittVector_2 p K (sig v e z)) (valuationLtOne_2 ackMembership) θ) ⊓ submoduleDep_5 p _ K N) ⊔
      (submoduleDep_7 p _ K (valuationLtOne_2 {6}) g ⊓ submoduleDep_5 p _ K N) := by
  have hB' : B ∈ submoduleDep_6 p _ K 1 (N - k) := by
    have := qMemSubmoduleDep_10 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, elimInrEqOne_2, one_mul] at this
  have hx : (X (elimInr_9 m) ^ p ^ m : idealMvPowerSeries K (depInProof_17 (m + 1))) = matrixZMod p K m + X (elimInr_5 (m + 1)) := by rw [matrixZMod, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : matrixZMod p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B ∈ submoduleDep_5 p _ K N := by
    have h := mulMemDep_3 (powMemDep_2 (matrixZModMemSubmoduleDep_2 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (elimInrMemSubmoduleDep_2 rfl (k - i))
    convert mulMemDep_9 (qMemSubmoduleDep h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mulMemDep_5 (valueNonneg_21 _) (matrixZModMemSubmoduleDep v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (matrixZMod p K m ^ i), mul_assoc]
    refine mulMemSubmoduleDep (valueNonneg_21 _) (qMemSubmoduleDep_2 (qMemSubmoduleDep_5 (elimInrMemSubmoduleDep_2 (by simp [valuationLtOne_2]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem fIffEqElimInr : fIff K m v (X (succPos m)) = X (elimInr_9 m) := rename_X _ _

theorem elimInrDvdFIff {A : idealMvPowerSeries K (depInProof 3 (m + 1))} {s : ℝ} (hA : A ∈ submoduleInProof_101 p K m s) :
    X (elimInr_9 m) ^ (p ^ m * ⌊s⌋₊) ∣ fIff K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← fIffEqElimInr v, ← map_pow]
  refine map_dvd _ (powDvdA_2 fun a ha => ?_)
  have h1 : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
