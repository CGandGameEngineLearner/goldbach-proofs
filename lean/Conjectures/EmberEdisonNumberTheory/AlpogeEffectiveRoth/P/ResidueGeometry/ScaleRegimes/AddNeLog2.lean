import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.GoodLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
private theorem _root_.Arithmetic.ScaleRegime.powLeSubmodule_2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, s.J ^ 20 ≤ s.algebraMapIdentity n C₀ ∧
    ∀ p : submoduleInProof_12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [Arithmetic.ScaleRegime.mulLePow_2 n h,
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hs hJImpl
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJImpl]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem aLePow_2 {J a q : ℝ} (hJImpl : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10Impl : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJImpl 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem _root_.Arithmetic.ScaleRegime.zModLePow_5 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (q : ℕ) [NeZero q] (X : MixedSampleSpace → ZMod q)
    (c : ℤ), s.algebraMapIdentity n C₀ ≤ q → IsUniformLocal X → ∀ p : submoduleInProof_12 C₀ s.J, ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E ∧
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [Arithmetic.ScaleRegime.powLeSubmodule_2 n h,
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hs hJImpl q _ X c hq hX p
  have hq' : (s.algebraMapIdentity n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have depInProof_131 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aLePow_2 hJImpl (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp (Nat.cast_le.1 hm) hX (AbsSubLeExpectEqSumDivCardTheory.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueApplySymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsSubLeExpectEqSumDivCardTheory.submoduleInlLe hEImpl fun ω e => by simp [submoduleInProof_2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (q : ℕ) [NeZero q] (X : MixedSampleSpace → ZMod q),
    s.algebraMapIdentity n C₀ ≤ q → IsUniformLocal X → MatrixPosCardBitsData s n C₀ (lieLeNorm X) := by
  filter_upwards [Arithmetic.ScaleRegime.zModLePow_5 n h,
    Arithmetic.ScaleRegime.cBound 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hs hJImpl q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff_6 : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ {n C₀ : ℕ} {V : MixedSampleSpace → ℤ}, MatrixPosCardBitsData s n C₀ V → ∀ p : submoduleInProof_12 C₀ s.J,
    ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimesCondition s E V := by
  filter_upwards [Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hJImpl n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem _root_.Arithmetic.ScaleRegime.nLeLam (c : ℕ)
    (hAddLeArithmetic : 4 * c + 1 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiImpl c := by
  filter_upwards [Arithmetic.ScaleRegime.lamBound 3 (4 * c) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hc hJImpl hl τ N h0 hτ hN
  clear hAddLeArithmetic
  have hJ0Impl : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJImpl
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (AbsSubLeExpectEqSumDivCardTheory.binEntropyLeMul h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hAlgebraMapMemIdentity : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0Impl (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.tiImpl c := by rw [Sc.tiImpl, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
private theorem locIff_2 {J z : ℝ} {L : MixedSampleSpace → ℤ} : MeasureUniformOnCondition J z L ↔ Loc L ∧ ∀ A : Set ℤ, |eventProbability (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset MixedAlphabetIndex}, DependsOn L (I : Set MixedAlphabetIndex) → ∀ A : Set ℤ,
      eventProbability (fun ω => L ω ∈ A) = sizeInProof_3 I fun ω => L ω ∈ A := fun hI A => submoduleSizeUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsOnIffElimInr.2 hI⟩, fun A => count (dependsOnIffElimInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsOnIffElimInr.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem sizeBound_4 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem iccIdentity {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : eventProbability (fun ω => submoduleInProof_60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (sizeBound_4 hz) l
  refine (AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsSubLeExpectEqSumDivCardTheory.zModEqIco _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem locInProof_9 (z : ℝ) (l : ℕ) : Loc (submoduleInProof_60 z l) :=
  Loc.comp ⟨_, dependsOnCoord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff_7 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (z : ℝ) (L : MixedSampleSpace → ℤ),
    s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L → MatrixPosCardBitsData s n C₀ L := by
  filter_upwards [Arithmetic.ScaleRegime.zModLePow_5 n h,
    Arithmetic.ScaleRegime.mulLePow_2 n h,
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hs hD ht z L hz hL
  have hz0Impl : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.detLog, fun p => ?_⟩
  have hq : s.algebraMapIdentity n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.algebraMapIdentity n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (sizeBound_4 hz0Impl) 0) p
  obtain ⟨I, hI, hI'⟩ := AbsSubLeExpectEqSumDivCardTheory.polynomialNeNum (locInProof_9 z 0) hL.detLog
  obtain ⟨g, -, hg⟩ := renamingBound hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [iccIdentity hz0Impl]
    exact (abs_sub_le_iff.1 ((locIff_2.1 hL).2 A)).2
  replace hτ := (locIdentity_2 g (AbsSubLeExpectEqSumDivCardTheory.locGt hE.1 (locInProof_9 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨moveVar g E, hE.locInProof g, le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [submoduleInProof_2, ← not_not.1 h₂]
  exact h₁
theorem _root_.Arithmetic.ScaleRegime.addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSubIff n C₀ ≤ z →
    expInProof_36 (z / 2 + s.logSubIff n C₀) l ≠ expInProof_36 (z - Real.log (expSubIff z)) l' →
    let X := submoduleInProof_60 (z / 2 + s.logSubIff n C₀) l
    let Y := submoduleInProof_60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MeasureUniformOnCondition s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : mixedRenamingGroup,
      eventProbability (fun ω => moveVar g (pairVariables X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : submoduleInProof_12 C₀ s.J, ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E ∧ Indep E L ∧
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [Arithmetic.ScaleRegime.powLeSubmodule_2 n h,
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_2] with s hs hJImpl hpos z l l' hz ne X Y L
  set D : ℝ := (s.algebraMapIdentity n C₀ : ℝ)
  have depInProof_131 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have isCMCondition_4 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJImpl.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have eD : Real.exp (s.logSubIff n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSubIff n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expSubIff z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AbsSubLeExpectEqSumDivCardTheory.addBound_70 hD hx (A := ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expSubIff z))⌋₊) (Q := expSubIff z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have : NeZero (expSubIff z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊ + 1) / expSubIff z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indepIff.2 ⟨AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (l := l) (by omega), AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (l := l') (by omega),
    AbsSubLeExpectEqSumDivCardTheory.indepCoord ne⟩
  have small := (aLePow_2 hJImpl zero_le_one (depInProof_131 1 (by linarith)) hD0).2
  have e6 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨locIff_2.2 ⟨AbsSubLeExpectEqSumDivCardTheory.locGt (locInProof_9 _ l) (locInProof_9 _ l') fun a b => a + expSubIff z * b, fun A =>
    (AbsSubLeExpectEqSumDivCardTheory.iccLeAdd rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvImpl => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AbsSubLeExpectEqSumDivCardTheory.locLeAdd hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aLePow_2 hJImpl (abs_nonneg (v : ℝ)) (depInProof_131 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJImpl 5)
    obtain ⟨hm₁, hm₂⟩ := aLePow_2 hJImpl (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AbsSubLeExpectEqSumDivCardTheory.zModLeAdd rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0Impl : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end ArithmeticProofFramework.ResidueGeometry
