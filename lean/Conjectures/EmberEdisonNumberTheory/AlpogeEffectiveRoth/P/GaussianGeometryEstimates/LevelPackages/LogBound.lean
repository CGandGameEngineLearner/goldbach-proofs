import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DepLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelConditionIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.IdealBoundLevel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

open scoped NNReal
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem submoduleEqZ_4 {σ : Type} [DecidableEq σ] (Z : σ → submoduleInProof_63) (α γ : σ) :
    submoduleInProof_131 Z α γ 1 0 = Z := by
  simp [submoduleInProof_131]

private theorem ofFiniteInProof {σ : Type} [Finite σ] [DecidableEq σ] {Z Z' : σ → submoduleInProof_63} {p : ℝ}
    (hZImpl : ExplicitBoundsCondition Z Z' p) (α γ : σ) (b c : ℤ) : ExplicitBoundsCondition (submoduleInProof_131 Z α γ b c) (submoduleInProof_131 Z' α
             γ b c) p := by
  have := Fintype.ofFinite σ
  convert submoduleCondition_11 Z Z' p hZImpl (fun x v => if x = α then b * v α + c * v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx : x = α <;> simp [submoduleInProof_131, hx]

private theorem submoduleEqZ_6 {σ : Type} (g : subgroupEquiv) (Z : σ → submoduleInProof_63) : submoduleInProof_91 g⁻¹ (submoduleInProof_91 g
    Z) = Z :=
  funext fun α => ResidueGeometry.ILeSqrtOfSqLeTheory.eIdentity g (Z α)

private theorem existsDepSubmatrixIdentity {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ β₀ : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity β₀ = l ∧ G.FamElimInrDepNilData.matrixDep β₀ = 0 ∧ ∀ β : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj0 : j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl

private theorem submoduleEqFinrankIdentity_2 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : matrixInProof_2 dep → submoduleInProof_63)
    (z : ι → ℤ) (l : ι) (β₀ : FamElimInrDepNilData dep) (hl : G.FamElimInrDepNilData.submatrixIdentity β₀ = l)
    (huniq : ∀ β : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity β = l → β = β₀) :
    submoduleInProof_131 (G.finrankIdentity dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.finrankIdentity dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [submoduleInProof_131, G.finrankIdentity]
  | false =>
    by_cases hβ : β = β₀
    · subst hβ
      simp [submoduleInProof_131, G.finrankIdentity, hl]
    · have hFalseIdentity_2 : G.FamElimInrDepNilData.submatrixIdentity β ≠ l := fun h => hβ (huniq β h)
      simp [submoduleInProof_131, G.finrankIdentity, hβ, hFalseIdentity_2]

namespace DepPrimesMatrixDepData.IterateClass
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
  (V : a.IterateClass)

theorem logBound_177 (h : K.BaseAlgebraMapCondition) (hs : DepCardDepData K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : FamElimInrDepNilData dep → ℝ≥0) (hz : a.NatAbsMinCondition z) (hl : dep l = 1) (hzlImpl : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (hgQImpl : g ≤ K.Q)
    (hslImpl : ∀ β, s β = if G.FamElimInrDepNilData.submatrixIdentity β = l then 1 else 0) :
    AtomToRealNonnegTheory.logFactorization_2 A u (g * K.levelInProof_5) (V.subInProof_29 ⟨z, s, 0, b⟩) (V.subInProof_29 ⟨0, s, 0, b
        - g⟩) ≤
      3 * K.logFinrank_3 2 * K.J := by
  have hN := h.levelInProof_4
  obtain ⟨β₀, hLevel_8, hLevel_6, hLevel_10⟩ := existsDepSubmatrixIdentity hl
  have hSDistinct : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [hslImpl, hLevel_8]
    · have hFalseIdentity_2 : G.FamElimInrDepNilData.submatrixIdentity β ≠ l := fun h' => hβ (hLevel_10 β h')
      simp [hslImpl, hβ, hFalseIdentity_2]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : FamElimInrDepNilData dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [hSDistinct]; split_ifs <;> simp, by simp⟩
  have hw : DepCondition_13 s 0 := ⟨hst, β₀, Or.inl (by simp [hSDistinct])⟩
  obtain ⟨hFilterGt, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have hilImpl : SubMembershipCondition (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert matrixDepLtOfLtOfLe hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, arithmeticAllDegreesForm_8, hLevel_6, hSDistinct]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (depLeLam hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.powBoundInProof_81 (by norm_num)
    nlinarith [hN.starPosAddBoundLe]
  have elimInProof_171 := locMeasure a.frame a.infinitePlaceInProof_3 0 a.hElimGt (a.move z)
  have hPolynomialMembership : K.FactorialBoundCardCompletionData (submoduleInProof_91 (a.move z) a.frame) a.infinitePlaceInProof_3 (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { hElimGt := elimInProof_171
      factorialBound := fun δ => (a.size δ).2
      card := (cardBound_13 hN hs).2.2
      ne := by simp
      completionIdentity := a.completionIdentity β₀
      cardGt_2 := hFilterGt.smul hN _ (V.repInProof_3 s 0)
      rep := hrep.smul hN _ a.hElimGt.1
      lamBound_6 := hilImpl
      sum_le := hsum }
  obtain ⟨f, hSLeUniv, hcon⟩ := h.levelInProof_10 _ _ _ _ _ _ hPolynomialMembership
  have hExpEqBy_34 : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.naturalInProof_13 l = Real.exp (a.naturalInProof_13 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.hMulLeLog_3 l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.valuePos_3.le (hN.powBoundInProof_51 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.naturalInProof_13 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.naturalInProof_13 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg hzlImpl.le⟩
  have hLtMinIdentity : 0 < s₀ := by omega
  have hByIdentity_216 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have hExpIdentity_51 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have logNumberField_4 : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd hLtMinIdentity hByIdentity_216
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos hByIdentity_216 hLtMinIdentity)]
    linarith
  have hkInProof : 0 < K.k := by have := hN.nodes.1; omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hkInProof
  obtain ⟨hC₁, hC₂, hCPos, -⟩ := hN.logFinrankBound_3
  have hφ : 0 ≤ g * K.levelInProof_5 := mul_nonneg hg hN.levelPos.le
  have hOneBoundIdentity_6 : 1 ≤ K.logFinrank_3 4 := hN.oneLeLogFinrank (by norm_num)
  have hMulEqBy_21 : (K.k : ℝ) * (2 * K.logFinrank_3 60) ≤ K.k * K.logFinrank_3 52 := by
    have := hN.logFinrankBound (i := 52) (j := 60) (by norm_num)
    have := hN.logFinrankPos 60
    gcongr
    linarith
  have hExpPosIdentity_2 : (K.k : ℝ) * (2 * K.logFinrank_3 60) ≤ K.k * K.logFinrank_3 50 :=
    hMulEqBy_21.trans (by gcongr; exact hN.logFinrankBound_2 (by norm_num))
  have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := by
    have := hN.powBoundInProof_56 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have hPowEqBy_38 : 100 ≤ K.Q ^ 9 := by
    have := hN.powBoundInProof_56 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, hAlgebraMapLeT⟩ := hcon s₀ u ⌈g * K.levelInProof_5⌉₊ (K.k * ⌈K.logFinrank_3 4⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.logFinrank_3 4⌉₊ : ℕ)) hLtMinIdentity hByIdentity_216 (Nat.mul_pos hkInProof hCPos)
  have hLevelEqBy_2 : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.logFinrank_3 4⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.logFinrank_3 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have hLevelEqBy : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have hLevelEqBy_6 : (V.level s 0 b : ℝ) - ⌈K.logFinrank_3 4⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ hValueEqZero_15]
    linarith
  have hLevelEqBy_7 : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ hValueEqZero_15]
    linarith
  have hw₁ := V.hLevelBound s 0 b
  have hw₂ := V.hLevelBound s 0 (b - g)
  have hG₁ : g * K.levelInProof_5 ≤ ⌈g * K.levelInProof_5⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.levelInProof_5⌉₊ : ℝ) < g * K.levelInProof_5 + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 2 * K.logFinrank_3 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hSigIdentity : ((c - ⌈g * K.levelInProof_5⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.levelInProof_5⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.levelInProof_5⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      5 * K.logFinrank_3 4 := by
    rw [hSigIdentity, sub_div, mul_div_cancel_right₀ _ hValueEqZero_15.ne', abs_le]
    constructor <;> linarith
  have hf₀ := hSLeUniv 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, submoduleEqZ_4] at hf₀
  have hFinrankIdentityGeDep : K.LevelCondition (G.finrankIdentity dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * K.logFinrank_3 52) 90 2 :=
    (hf₀.valEMembership (i := 97) hN (a.imageIdentity_2 z hz)).mono hN hMulEqBy_21 (by norm_num) le_rfl
  have hback := hf₀.smul hN (a.move z)⁻¹ elimInProof_171.1
  rw [submoduleEqZ_6] at hback
  have hHL := a.infinitePlaceBound_7 hN hs K.k s 0 _ hkInProof hst (hback.mono hN hExpPosIdentity_2 (by norm_num) hAevalNeZero_4)
  rw [LevelLevelData.levelEq_3 _ hf₀.1.1] at hHL
  rw [LevelLevelData.levelEq_3 _ (V.repInProof_3 s 0)] at hAlgebraMapLeT
  have hfsImpl := (hSLeUniv s₀ hExpIdentity_51).valEMembership (i := 97) hN (ofFiniteInProof (a.imageIdentity_2 z hz) _ _ 1 _)
  rw [hs₀, submoduleEqFinrankIdentity_2 a.frame z l β₀ hLevel_8 hLevel_10] at hfsImpl
  have hcondImpl : ∀ β, s β ≤ (0 : FamElimInrDepNilData dep → ℝ≥0) β ∨ Function.update z l 0 (G.FamElimInrDepNilData.submatrixIdentity β) = 0 := by
    intro β
    by_cases hβ : G.FamElimInrDepNilData.submatrixIdentity β = l
    · right
      simp [hβ]
    · left
      simp [hslImpl, hβ]
  have hFrameGeDep : K.LevelCondition (G.finrankIdentity dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * K.logFinrank_3 52) 90 2 := by
    rw [LevelLevelData.levelConditionIff a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [LevelLevelData.levelConditionIff a.frame (Function.update z l 0) s 0 _ _ _ _ _ hcondImpl] at hfsImpl
    exact hfsImpl.mono hN hMulEqBy_21 (by norm_num) le_rfl
  have ts₁ := a.stepLevelLam hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2 * K.logFinrank_3 4) hkInProof hw
    hFinrankIdentityGeDep hd₁
  have ts₂ := a.stepLevelLam hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.levelInProof_5⌉₊ * K.k)
    (V.level s 0 (b - g)) (5 * K.logFinrank_3 4) hkInProof hw hFrameGeDep hd₂
  rw [hSigIdentity] at ts₂
  have hadm0 : a.NatAbsMinCondition 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hShapeIdentity_2 := (levelInProof_8 hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have hShapeIdentity := (levelInProof_8 hN hs V ⟨0, s, 0, b - g⟩ ⟨hadm0, hw⟩).1
  have dA := hShapeIdentity_2.powBoundInProof_464 hN hs ts₁ (by omega)
  have dBImpl := ts₂.powBoundInProof_464 hN hs hShapeIdentity (by omega)
  have hmid : AtomToRealNonnegTheory.logFactorization_2 A u ⌈g * K.levelInProof_5⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.levelInProof_5⌉₊ * K.k)) ≤ 5 * K.logFinrank_3 5 * K.J := by
    have hX := (AtomToRealNonnegTheory.sumNonnegMulNonneg A u (⌈g * K.levelInProof_5⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.levelInProof_5⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have hk1Impl : (1 : ℝ) ≤ K.k * K.logFinrank_3 9 * K.levelLam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hkInProof)
        (hN.oneLeLogFinrank (by norm_num))) hN.oneLeLevelLam
    have hJImpl := le_mul_of_one_le_left hN.valuePos_3.le hk1Impl
    have relIndexInProof_2 : (K.k : ℝ) * (K.logFinrank_3 60 * K.levelLam * K.J) ≤
        K.k * (K.logFinrank_3 9 * K.levelLam * K.J) := by
      have := hN.logFinrankBound_2 (i := 9) (j := 60) (by norm_num)
      have := hN.levelLamPos
      have := hN.valuePos_3
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ hValueEqZero_15.le) hX
    have hB := mul_le_mul_of_nonneg_left hD hValueEqZero_15.le
    have e : (K.k : ℝ) * K.logFinrank_3 4 * (5 * K.logFinrank_3 5 * K.J) =
        5 * (K.k * K.logFinrank_3 9 * K.levelLam * K.J) := by
      linear_combination (5 * K.k * K.J) * K.logFinrankIdentity_3 4 5
    push_cast at hAlgebraMapLeT
    refine le_of_mul_le_mul_left ?_ (mul_pos hValueEqZero_15 (hN.logFinrankPos 4))
    linarith
  have hmono := (PrimesStepTheory.hULogBound A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ : K.levelInProof_5 ≤ K.levelLam := by
    linarith [hN.levelLamLeLevel.2, hN.levelLamPos]
  have hMvPolynomialIdentity_23 : g * K.levelInProof_5 ≤ K.Q * K.levelLam :=
    mul_le_mul hgQImpl hσ hN.levelPos.le hN.starPos.le
  have hMapDivIdentity_9 := hN.powBoundInProof_113 zero_le_one (i := 4) (j := 32) (by norm_num)
  have hZeroLeOneIdentity_2 := hN.powBoundInProof_113 zero_le_one (i := 4) (j := 60) (by norm_num)
  have hAlgebraMapNeZero := hN.levelLamPos.ne'
  have hq4 := (hN.powStrictBound_3 4).ne'
  have hr₁ : 2 * (2 * K.logFinrank_3 4) / K.levelLam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [LevelLevelData.logFinrankEqLevelLam]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.logFinrank_3 4) / K.levelLam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [LevelLevelData.logFinrankEqLevelLam]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at dBImpl
  have hLogHeightIdentity_5 := RealValuedLattice.relNonneg ((f 0).step c) (V.subInProof_29 ⟨z, s, 0, b⟩)
  have hRelNonnegIdentity := RealValuedLattice.relNonneg (V.subInProof_29 ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.levelInProof_5⌉₊ * K.k))
  rw [RealValuedLattice.relIdentity_2] at dA dBImpl
  have hrel : RealValuedLattice.rel (V.subInProof_29 ⟨z, s, 0, b⟩) ((f 0).step c) +
      RealValuedLattice.rel ((f s₀).step ((c : ℝ) - ⌈g * K.levelInProof_5⌉₊ * K.k))
        (V.subInProof_29 ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.powStrictBound_3 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have shrinkInProof : Real.log u * (g * K.levelInProof_5) * (RealValuedLattice.rel (V.subInProof_29 ⟨z, s, 0, b⟩)
      ((f 0).step c) + RealValuedLattice.rel ((f s₀).step ((c : ℝ) - ⌈g * K.levelInProof_5⌉₊ * K.k))
        (V.subInProof_29 ⟨0, s, 0, b - g⟩)) ≤ 90 * K.logFinrank_3 3 * K.J := by
    have hJImpl := hN.valuePos_3
    have h₁ : Real.log u * (g * K.levelInProof_5) ≤ 3 * K.J * (K.Q * K.levelLam) :=
      mul_le_mul logNumberField_4 hMvPolynomialIdentity_23 hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _))
      (by have := hN.starPos; have := hN.levelLamPos; positivity)
    have e : 3 * K.J * (K.Q * K.levelLam) * (30 * (1 / (K.Q : ℝ) ^ 4)) =
        90 * K.logFinrank_3 3 * K.J := by
      have := hN.starPos.ne'
      rw [LevelLevelData.logFinrankEqLevelLam]
      field_simp
      ring
    linarith
  have hfin : 90 * K.logFinrank_3 3 * K.J + 5 * K.logFinrank_3 5 * K.J ≤ 3 * K.logFinrank_3 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.logFinrankBound (i := 2) (j := 3) (by norm_num)) hN.valuePos_3.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.logFinrankBound (i := 2) (j := 5) (by norm_num)) hN.valuePos_3.le
    have h₃ := mul_pos (hN.logFinrankPos 2) hN.valuePos_3
    linarith
  have t₁ := AtomToRealNonnegTheory.logFactorizationSumAddDistrib A u _ (V.subInProof_29 ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.subInProof_29 ⟨0, s, 0, b - g⟩) hφ
  have t₂ := AtomToRealNonnegTheory.logFactorizationSumAddDistrib A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.levelInProof_5⌉₊ * K.k)) (V.subInProof_29 ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (AtomToRealNonnegTheory.sumNonnegMulNonneg A u _ (V.subInProof_29 ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (AtomToRealNonnegTheory.sumNonnegMulNonneg A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.levelInProof_5⌉₊ *
      K.k))
    (V.subInProof_29 ⟨0, s, 0, b - g⟩) hφ).2
  linarith

end DepPrimesMatrixDepData.IterateClass

end ExplicitBounds.PrimeLevels
