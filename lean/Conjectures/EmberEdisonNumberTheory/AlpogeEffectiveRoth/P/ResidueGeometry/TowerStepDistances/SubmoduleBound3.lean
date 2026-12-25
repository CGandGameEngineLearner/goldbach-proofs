module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.DistLeAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SymDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.AevalIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ENNRealIsDenseTheory

private theorem addIdentity_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem valuePos_29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem addBound_181 (s : Sc) (n C₀ k : ℕ) : s.algebraMapIdentity n C₀ ≤ s.logHeightLeFinrank_2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem lamIdentity_22 {s : Sc} {n C₀ p : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.matrixZMod (2 * a)) = s.erImpl a * s.lam := by
  have ht : 0 < s.t := by linarith [h.hLe_6]
  have := h.lamStrictBound
  rw [(h.matrixZModEqPow _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.erImpl; positivity), Sc.erImpl, inv_pow]
  field_simp
  ring

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem arithmeticSubIff_13 : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) → W.M.F), submoduleInProof_7 T j δ yo →
    PderivGtCondition T s j δ (s.logHeightLeFinrank_2 n C₀ (ex n j)) yo → SubmoduleZModIndepLamData T j (10 * δ + 1) (2 * s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [subIff_12 n h₀, arithmeticSubIff n (by omega : 1 ≤ C₀)] with s num mulEqCard p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.logBound_75 (sumLeCard n j)
  have subMemQ := fun (Y : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j))) hY =>
    (mulEqCard _ Y (by rw [valuePos_29 n j]; exact addBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, subInProof_14, -⟩ := isRatLeSqrt (ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eInProof, hElim_2⟩ := isRatLeSqrt (ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) subInProof_14.1
    exact dist_nonneg.trans (hS.up E' E (finTwoArrowEquivLinearIndependent eInProof subInProof_14 hElim_2))
  refine ⟨fun X V hX hi hV => (distLeAdd_7 h hj hq hS hP subMemQ ?_ hX hi hV).trans (by linarith),
    fun X E hu => (distLeAdd_10 h hj hq hS hP subMemQ ?_ hu).trans (by linarith)⟩
  · exact h.addBound_22 (by exact_mod_cast NeZero.pos _) (by rw [addIdentity_187 hj]; exact h.ratio _)
  · rw [valuePos_29 n j]
    exact_mod_cast h.powBoundInProof_144 _
theorem existsSubIffIsDense (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n → ∀ (yo : (MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) (X' : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1))),
    submoduleInProof_7 T j (s.erImpl a * s.lam) yo → SubmoduleZModIndepLamData T j (s.erImpl a * s.lam) (2 * s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) yo →
    IsUniformLocal (pairVariables X X') →
    let v := projFixedByStabilizer X' (s.matrixZMod r • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X')))
    radius (polynomialIff v) ≤ s.erImpl a * s.lam →
    ∃ yh, SubmoduleSubmoduleConditionCondition T j (s.erImpl a' * s.lam) yh ∧ ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm X') → dist v (yh E) ≤ s.erImpl a' * s.lam := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [subIff_12 n h₀, arithmeticSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (r + (2 * r + 1) + 1), antitoneStrictBound,
    powBoundInProof_19 10 r (a' + 1), powBoundInProof_19 30 (2 * r + 1) r, powBoundInProof_19 5 0 a']
    with s num mulEqCard one ⟨pos, anti, _⟩ lin distBound_4 last p W _ T j hj yo X X' hS hP hu v hvImpl
  have h := num p
  have hl := h.lamStrictBound
  have ht : 0 < s.t := by linarith [h.hLe_6]
  obtain ⟨E₀, eqvInProof_53, hSubmoduleDistinct_4⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) (indepIff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow r
  have e₁ : 10 * (s.matrixZMod r * (s.erImpl (r + (2 * r + 1) + 1) * s.lam)) ≤ s.erImpl (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.erImpl (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.erImpl (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.matrixZMod r * s.lam * s.t) * (5 * (s.matrixZMod r * (s.erImpl (r + (2 * r + 1) + 1) * s.lam)))) ≤
      s.erImpl (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.erImpl (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.erImpl r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.erImpl, Sc.erImpl]; ring
  obtain ⟨yh, hM, hd⟩ := aevalIdentity_8 h hj (h.logBound_75 (sumLeCard n j)) (h.powBoundInProof_144 _) (h.powLeAdd_5 _) ρ₁ one e₁ e₂
    (lamIdentity_22 h (a' + 1)).le hS hP hu eqvInProof_53 hSubmoduleDistinct_4 hvImpl
  have fin : 5 * (s.erImpl (a' + 1) * s.lam) ≤ s.erImpl a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem distLeLam_4 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n → ∀ (X' : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1))) (V : MixedSampleSpace → ℤ),
    IsUniformLocal X' → Indep X' V → MatrixPosCardBitsData s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimesCondition s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimesCondition s E V →
      dist (projFixedByStabilizer V (s.matrixZMod r • T.q j E₀ ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X' V))) (s.lamIdentity • T.G (j + 1) E) ≤ s.erImpl a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [subIff_12 n h₀, arithmeticSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (a' + 1), powBoundInProof_19 4 0 a',
    aevalIdentity_9 1 (2 * (a' + 1))] with s num mulEqCard one last hρ p W _ T j hj X' V hX hi hV hm
  have h := num p
  obtain ⟨X₀, eInProof_3, hSubmoduleDistinct_5⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) hX).2 p
  obtain ⟨L₀, eInProof_2, hSubmoduleDistinct_3⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundInProof_87] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1))
  have hmqImpl : (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1)) : ℝ) / s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.addBound_22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.powBoundInProof_9]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, distInProof_12, hd⟩ := maximalIdealIdentity_2 h (T := T) hj (h.hLogBound_14 _ (sumLeCard n (j + 1))) (h.powBoundInProof_144 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmqImpl eInProof_3 hSubmoduleDistinct_5 eInProof_2 hSubmoduleDistinct_3
  refine ⟨E₀, distInProof_12, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lamStrictBound.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [lamIdentity_22 h]
  linarith
theorem submoduleBound_5 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (x x' : (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MixedSampleSpace → ℤ) (Q : ℤ) (E' : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)),
    IsCenteredEquivariant x → IsCenteredEquivariant x' → Le x (entropyFiltration W) → Le x' (entropyFiltration W) → Loc X → Loc Y → MatrixPosCardBitsData s n C₀ (fun ω => X ω + Q * Y ω) →
    IsUniformLocal E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProbability (fun ω => E' ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) ∧ eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimesCondition s E (fun ω => X ω + Q * Y ω) →
        dist (projFixedByStabilizer (fun ω => X ω + Q * Y ω) (x (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.tiImpl c := by
  filter_upwards [subIff_12 n h₀, lamBound_11 (c + 1), lamBound_4 8 0 c, cLeLam 1]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eInProof hi hSubmoduleDistinct_2
  obtain ⟨L₀, eInProof_2, hSubmoduleDistinct_3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := symDistinct (num p) hx hx' le eInProof_2 hSubmoduleDistinct_3 eInProof hi hSubmoduleDistinct_2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valueNonneg_23 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith

end ArithmeticProofFramework.ResidueGeometry
