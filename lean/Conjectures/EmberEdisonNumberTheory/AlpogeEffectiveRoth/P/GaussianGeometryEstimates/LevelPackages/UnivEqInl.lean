import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.PrimesSubmoduleMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LogFinrankBound

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] [Fintype ι] in
private theorem powBoundInProof_1031 {l : ι} (hτ : τ l ≤ 1) : depInProof_29 K τ l ≤ K.Q ^ 13 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)

omit [DecidableEq ι] in
theorem oneLePow_4 (hs : DepCardDepData K dep τ) (l : ι) :
    1 ≤ depInProof_29 K τ l ∧ depInProof_29 K τ l ≤ K.Q ^ 13 + 1 ∧
      τ l * (K.Q : ℝ) ^ 13 + 1 ≤ depInProof_29 K τ l ∧ depInProof_29 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, powBoundInProof_1031 (hs.hOneBound_13 l), ?_, ?_⟩ <;>
    simp only [depInProof_29, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

omit [DecidableEq ι] [Fintype ι] in
private theorem depEqInl_8 (β : FamElimInrDepNilData dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [zModGtSub, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))

omit [DecidableEq ι] [Fintype ι] in
theorem inlInjEqEq {β β' : FamElimInrDepNilData dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 13 + 1) (hi' : i' ≤ K.Q ^ 13 + 1)
    (he : zModGtSub K dep β i = zModGtSub K dep β' i') : β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [zModGtSub] using he
  · simp [zModGtSub] at he
  · simp [zModGtSub] at he
  · rw [depEqInl_8 β (by omega), depEqInl_8 β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem depNeInr_2 (β β' : FamElimInrDepNilData dep) (i : ℕ) : zModGtSub K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [zModGtSub]

omit [DecidableEq ι] [Fintype ι] in
theorem depEqInl_6 (x : DepCarrier_2 K dep) : zModGtSub K dep x.1 ((x.2 : ℕ) + 1) = .inl x :=
  depEqInl_8 x.1 (Nat.le_of_lt_succ x.2.2)

omit [DecidableEq ι] [Fintype ι] in
theorem depEqAdd (β : FamElimInrDepNilData dep) {i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    depInProof_35 K dep (zModGtSub K dep β i) = K.realInProof_22 + i * K.levelInProof_2 := by
  cases i with
  | zero => simp [zModGtSub, depInProof_35]
  | succ i =>
    rw [depEqInl_8 β (by omega)]
    rfl

omit [DecidableEq ι] in
theorem depEqMatrixDep_3 (hs : DepCardDepData K dep τ) (β : FamElimInrDepNilData dep) {i : ℕ}
    (hi : i ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)) (j : Fin n) :
    depInProof_61 K dep τ (zModGtSub K dep β i, j) = arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [depEqInl_8 β (Nat.le_of_succ_le_succ (hi.trans (powBoundInProof_1031 (hs.hOneBound_13 _))))]
    exact ite_eq_left hi

omit [DecidableEq ι] [Fintype ι] in
private theorem submatrixIdentityEqDep (hτ : ∀ l, τ l ≤ 1) (β : FamElimInrDepNilData dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) = (i : ℕ) + 1 ∧
      matrixDep_6 K dep τ (β, false) = .inl (β, i) := by
  have h := powBoundInProof_1031 (K := K) (hτ (G.FamElimInrDepNilData.submatrixIdentity β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, depEqInl_8 β (Nat.le_of_succ_le_succ h)⟩

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem depEqInr_5 (β : FamElimInrDepNilData dep) :
    matrixDep_6 K dep τ (β, true) = .inr (β, true) := rfl

omit [DecidableEq ι] in
theorem depEqMatrixDep_2 (hs : DepCardDepData K dep τ) (β : FamElimInrDepNilData dep) (j : Fin n) :
    depInProof_32 K dep τ (matrixDep_6 K dep τ (β, false), j) =
      arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)) j := by
  obtain ⟨i, hi, hf⟩ := submatrixIdentityEqDep (K := K) hs.hOneBound_13 β
  rw [hf, hi]
  exact ite_eq_left hi.ge

omit [DecidableEq ι] [Fintype ι] in
private theorem unfoldExtIff {o : ℕ} (ho : o < n) (i : ℕ) :
    (arithmeticAllDegreesForm_8 (n := n) o i : Fin n → ℝ≥0) = infInProof ⟨o, ho⟩ i := by
  funext j
  unfold arithmeticAllDegreesForm_8 infInProof
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]

omit [DecidableEq ι] in
theorem matrixDepLtOfLtOfLe (hs : DepCardDepData K dep τ) (β : FamElimInrDepNilData dep) (i : ℕ) :
    SubMembershipCondition (arithmeticAllDegreesForm_8 (n := n) (G.FamElimInrDepNilData.matrixDep β) (i + 1)) (arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) i) := by
  have ho : G.FamElimInrDepNilData.matrixDep β < n := lt_of_lt_of_le β.2 (hs.hDepPos_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2
  rw [unfoldExtIff ho, unfoldExtIff ho]
  exact leSelfAddLtOrGe _ i

omit [DecidableEq ι] in
theorem injectiveDep (hs : DepCardDepData K dep τ) : Function.Injective (matrixDep_6 K dep τ) := by
  have hr := fun l => powBoundInProof_1031 (K := K) (hs.hOneBound_13 l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(inlInjEqEq (hr _) (hr _) h).1]
  · exact (depNeInr_2 β β' (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)) h).elim
  · exact (depNeInr_2 β' β (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β')) h.symm).elim
  · simp only [depEqInr_5, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]

omit [DecidableEq ι] [Fintype ι] in
theorem depEqZero_10 (ω : ι → ℝ≥0) :
    (∀ α j, depInProof_72 K dep τ ω (matrixDep_6 K dep τ α, j) = matrixDep_8 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (matrixDep_6 K dep τ) → depInProof_72 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim

omit [DecidableEq ι] in
private theorem cardBound_58 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) :
    Fintype.card (DepCarrierDepCarrier K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (DepCarrier_2 K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (matrixInProof_2 dep) ≤ 2 * K.Q ^ 14 := by
  have h13 : K.Q ^ 13 + 3 ≤ 2 * K.Q ^ 13 := by
    have := h.powBoundInProof_56 (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 3) ≤ K.Q * (2 * K.Q ^ 13) :=
          Nat.mul_le_mul hs.hCardBound_10 h13
      _ = 2 * K.Q ^ 14 := by ring
  simp only [DepCarrierDepCarrier, DepCarrier_2, matrixInProof_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (FamElimInrDepNilData dep))]

omit [DecidableEq ι] in
theorem cardBound_13 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) :
    Fintype.card (DepCarrierDepCarrier K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepCarrier_2 K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (matrixInProof_2 dep) ≤ K.Q ^ 15 := by
  obtain ⟨h1, h2, h3⟩ := cardBound_58 h hs
  have depInProof_131 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.hLe_4])
      _ = K.Q ^ 15 := by ring
  exact ⟨h1.trans depInProof_131, h2.trans depInProof_131, h3.trans depInProof_131⟩

omit [DecidableEq ι] [Fintype ι] in
theorem depBound_10 (h : K.AddBoundPowBoundLevelLamLevelData) (x : DepCarrierDepCarrier K dep) :
    depInProof_35 K dep x ∈ K.level.sizes ∧ K.realInProof_15 ≤ depInProof_35 K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.powLeLog
  have hJImpl : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.valuePos_3.le (h.powStrictBound_3 12).le
  have indepInProof_38 : K.realInProof_15 ≤ K.realInProof_22 := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.sqrtBoundMembership.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.levelInProof_2 :=
      mul_nonneg (Nat.cast_nonneg _) h.valuePos_36.le
    exact indepInProof_38.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, indepInProof_38⟩
    simpa [depInProof_35] using h.sqrtBoundMembership.2 0 (Nat.zero_le _)
  · exact ⟨h.sqrtBoundMembership.1, le_rfl⟩

private theorem addBound_581 (o i : ℕ) (j : Fin n) :
    (arithmeticAllDegreesForm_8 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold arithmeticAllDegreesForm_8
  split_ifs <;> simp

private theorem sumLeAdd_6 (o i : ℕ) : ∑ j : Fin n, (arithmeticAllDegreesForm_8 o i j : ℝ) ≤ i + n :=
  calc ∑ j : Fin n, (arithmeticAllDegreesForm_8 o i j : ℝ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => addBound_581 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

private theorem sumLePow_26 (h : K.AddBoundPowBoundLevelLamLevelData) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (arithmeticAllDegreesForm_8 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sumLeAdd_6 (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using h.powBoundInProof_81 (i := 1) (j := 13) (by norm_num)
  linarith [h.addBoundPowPosLe_2, h.powBoundInProof_51 13]

private theorem sumLeCard_5 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y

omit [DecidableEq ι] [Fintype ι] in
private theorem depLePow_10 (h : K.AddBoundPowBoundLevelLamLevelData) (y : DepCarrier_2 K dep) :
    ∑ j, (submatrixIdentityMatrixDep K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity y.1)
  · simpa only [submatrixIdentityMatrixDep, hc, ↓reduceIte] using
      sumLePow_26 h (Nat.succ_le_of_lt y.2.2)
  · simp [submatrixIdentityMatrixDep, hc]

omit [DecidableEq ι] [Fintype ι] in
private theorem depLePow_11 (h : K.AddBoundPowBoundLevelLamLevelData) (x : DepCarrierDepCarrier K dep) :
    ∑ j, (depInProof_61 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact depLePow_10 h y
  · exact sumLePow_26 h (Nat.zero_le _)
  · simp [depInProof_61]

omit [DecidableEq ι] [Fintype ι] in
private theorem depLePow_13 (h : K.AddBoundPowBoundLevelLamLevelData) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0)
    (x : matrixInProof_2 dep) : ∑ j, (matrixDep_8 K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [matrixDep_8]
  · by_cases hc : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)
    · simpa only [matrixDep_8, hc, ↓reduceIte] using
        sumLePow_26 h (powBoundInProof_1031 (hτ _))
    · simp [matrixDep_8, hc]

private theorem cardLeOne (h : K.AddBoundPowBoundLevelLamLevelData) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) :
    (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 := by
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.starPosAddBoundLe]
    _ = (K.Q : ℝ) ^ 28 := by ring

omit [DecidableEq ι] in
theorem depBound_14 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) :
    ∑ x, (submatrixIdentityMatrixDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (depInProof_61 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (matrixDep_8 K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  obtain ⟨hI, hY, hN⟩ := cardBound_58 h hs
  exact ⟨(sumLeCard_5 _ _ (depLePow_10 h)).trans (cardLeOne h hY),
    (sumLeCard_5 _ _ (depLePow_11 h)).trans (cardLeOne h hI),
    fun ω => (sumLeCard_5 _ _ (depLePow_13 h hs.hOneBound_13 ω)).trans
      (cardLeOne h hN)⟩

private theorem depEqInr_3 (y : ι → ℤ) (v : DepCarrierDepCarrier K dep → ℤ) (β : FamElimInrDepNilData dep) :
    depInProof_70 K dep y v (.inr (β, false)) =
      v (.inr (β, false)) + y (G.FamElimInrDepNilData.submatrixIdentity β) * v (.inr (β, true)) := by
  simp [depInProof_70, topBot_5]

theorem depEqFinrankIdentity (hs : DepCardDepData K dep τ) (z : ι → ℤ)
    (v : DepCarrierDepCarrier K dep → ℤ) :
    depInProof_52 K dep τ z v ∘ matrixDep_6 K dep τ = G.finrankIdentity dep z (v ∘ matrixDep_6 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : FamElimInrDepNilData dep, matrixDep_6 K dep τ (b, false) = matrixDep_6 K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using injectiveDep hs h, fun h => h ▸ rfl⟩
    simp [depInProof_52, topBot_5, hinj, G.finrankIdentity]
  · have hNeInProof : ∀ b : FamElimInrDepNilData dep, matrixDep_6 K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := submatrixIdentityEqDep (K := K) hs.hOneBound_13 b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [depInProof_52, topBot_5, G.finrankIdentity, hNeInProof]

theorem depEqInl_5 (y : ι → ℤ) (v : DepCarrierDepCarrier K dep → ℤ) (x : DepCarrier_2 K dep) :
    depInProof_70 K dep y v (.inl x) = v (.inl x) := by
  simp [depInProof_70, topBot_5]

theorem univEqFinrankIdentity_3 (hs : DepCardDepData K dep τ) (u : ℤ) (y : ι → ℤ)
    (v : DepCarrierDepCarrier K dep → ℤ) :
    univInProof K dep τ u (depInProof_70 K dep y v) ∘ matrixDep_6 K dep τ =
      G.finrankIdentity dep (fun l => y l * u ^ depInProof_29 K τ l) (univInProof K dep τ u v ∘ matrixDep_6 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := submatrixIdentityEqDep (K := K) hs.hOneBound_13 β
    simp only [Function.comp_apply, G.finrankIdentity, smul_eq_mul, hb, depEqInr_5, univInProof, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', zModGtSub, depEqInl_5, depEqInr_3, Nat.sub_zero]
    ring
  · simp [univInProof, depInProof_70, topBot_5, G.finrankIdentity]

omit [DecidableEq ι] in
theorem univEqInl (hs : DepCardDepData K dep τ) (u : ℤ) (β : FamElimInrDepNilData dep) :
    ∃ f : (DepCarrier_2 K dep → ℤ) → ℤ, ∀ v, univInProof K dep τ u v (matrixDep_6 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) * v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := submatrixIdentityEqDep (K := K) hs.hOneBound_13 β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, univInProof, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', zModGtSub, Nat.sub_zero,
    Function.comp_apply]

end ExplicitBounds.PrimeLevels
