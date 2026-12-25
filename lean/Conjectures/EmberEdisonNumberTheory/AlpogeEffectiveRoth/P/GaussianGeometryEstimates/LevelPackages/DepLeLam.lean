import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.UnivEqInl

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

section EqSelfIffTrueSqrtEqZeroTheory
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem minIsLt {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |cardEqT σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold cardEqT
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp

private theorem sumBound_26 (S : RootAckPrimesLogSizesData d n) (v : σ × Fin n → ℝ) :
    SubalgebraDifferentiableOnCondition.extIffInProof_2 S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  calc SubalgebraDifferentiableOnCondition.extIffInProof_2 S v v = ∑ x, ∑ y, v x * cardEqT σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x * cardEqT σ n S.κ x y * v y ≤ |v x| * |cardEqT σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := by
              gcongr; exact minIsLt S.hValueNonneg_3 x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

private theorem cBound_8 (S : RootAckPrimesLogSizesData d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : SubalgebraDifferentiableOnCondition.extIffInProof S a b ≤ c := by
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := by
    gcongr with α; exact hB α
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg n.cast_nonneg S.hValueNonneg_3
  rw [SubalgebraDifferentiableOnCondition.extIffInProof, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((sumBound_26 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))

end EqSelfIffTrueSqrtEqZeroTheory

section Weights
variable {n : ℕ}

private theorem sumLeC {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)

private theorem sumLeAdd_2 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := by gcongr with j; exact hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sumLeC hc o

private theorem addBound_711 (o i : ℕ) (j : Fin n) :
    (arithmeticAllDegreesForm_8 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold arithmeticAllDegreesForm_8
  split_ifs <;> simp

private theorem sumLeAdd_6 (o i : ℕ) : ∑ j : Fin n, (arithmeticAllDegreesForm_8 o i j : ℝ) ≤ i + n :=
  sumLeAdd_2 i.cast_nonneg o _ (addBound_711 o i)

end Weights

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem matrixEqCard_5 {β : Type} [Fintype β] (M : ℝ) :
    ∑ x : β × Bool, (if x.2 then M else 0) ^ 2 = Fintype.card β * M ^ 2 := by
  simp [Fintype.sum_prod_type]

private theorem powBoundInProof_1204 (h : K.AddBoundPowBoundLevelLamLevelData) :
    (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h1 := h.powBoundInProof_37 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.leTransOnePosLe_2]

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqMatrixDep {s t : FamElimInrDepNilData dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : FamElimInrDepNilData dep)
    (b : Bool) (j : Fin n) :
    (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.FamElimInrDepNilData.matrixDep β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem levelLeLevelLam_4 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) :
    SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) (depInProof_61 K dep τ) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam := by
  have hc : (Fintype.card (FamElimInrDepNilData dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBound_10
  refine cBound_8 K.level _ _
    (Sum.elim (fun _ => 0) fun x : matrixInProof_2 dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := h.levelLamPos; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [depInProof_32, depInProof_61]
    · calc ∑ j, |(depInProof_32 K dep τ (.inr (β, false), j) : ℝ) -
              depInProof_61 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := by
              gcongr with j
              simpa [depInProof_32, depInProof_61] using addBound_711 (n := n) (G.FamElimInrDepNilData.matrixDep β) 0 j
        _ = _ := by simp
    · simp [depInProof_32, depInProof_61]
  · have hsum : ∑ α : DepCarrierDepCarrier K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : matrixInProof_2 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (FamElimInrDepNilData dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.levelLam ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (FamElimInrDepNilData dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.levelLam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := by
          refine mul_le_mul h.levelLeLevelLam ?_ (by positivity) (by positivity)
          have := h.addBoundPowPosLe_2
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam) ^ 2 := by nlinarith [h4]

theorem levelLeLevelLam_2 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) :
    K.levelInProof_2 * SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.levelLam * K.J / 2 := by
  have hc : (Fintype.card (FamElimInrDepNilData dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBound_10
  have hM := powBoundInProof_1204 h
  have hq1Impl : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [h.powBoundInProof_51 13]
  have hgd : SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.levelLam
      / 2 := by
    refine cBound_8 K.level _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
      (by have := h.levelLamPos; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(depInProof_32 K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin n, (arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [depInProof_32, submatrixIdentityMatrixDep]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sumLeAdd_6 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.addBoundPowPosLe_2]
      · simp [depInProof_32]
    · have hsum : ∑ α : DepCarrierDepCarrier K dep,
          (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : matrixInProof_2 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (FamElimInrDepNilData dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have idealInProof_67 : 0 ≤ (K.Q : ℝ) ^ 41 * K.levelLam ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (FamElimInrDepNilData dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.levelLam ^ 2) *
              (K.Q * (2 * (K.Q : ℝ) ^ 13) * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul h.levelLeLevelLam ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q : ℝ) ^ 21 * K.levelLam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.starPosAddBoundLe) idealInProof_67]
  calc K.levelInProof_2 * SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0
      ≤ K.levelInProof_2 * ((K.Q : ℝ) ^ 21 * K.levelLam / 2) := by
        gcongr; exact h.valuePos_36.le
    _ = (K.Q : ℝ) ^ 13 * K.levelInProof_2 * ((K.Q : ℝ) ^ 8 * K.levelLam / 2) := by ring
    _ = _ := by rw [h.powIdentity_81]; ring

theorem levelLeLevelLam_5 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (ω : ι → ℝ≥0) :
    SubalgebraDifferentiableOnCondition.extIffInProof K.level (matrixDep_8 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 *
        K.levelLam := by
  have hc : (Fintype.card (FamElimInrDepNilData dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBound_10
  have hM := powBoundInProof_1204 h
  refine cBound_8 K.level _ _ (fun x : matrixInProof_2 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0)
    ?_ (by have := h.levelLamPos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [matrixDep_8]
    · have hr : (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (oneLePow_4 hs (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
      calc ∑ j, |(matrixDep_8 K dep τ ω ((β, true), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)) j : ℝ) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [matrixDep_8]
              split_ifs <;> simp
        _ ≤ (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) + n := sumLeAdd_6 _ _
        _ ≤ _ := by simp only [↓reduceIte]; linarith [h.addBoundPowPosLe_2]
  · rw [matrixEqCard_5]
    have pointsInProof_14 : 0 ≤ (K.Q : ℝ) ^ 28 * K.levelLam ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (FamElimInrDepNilData dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.levelLam ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
          refine mul_le_mul h.levelLeLevelLam ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.levelLam) ^ 2 := by nlinarith [pointsInProof_14]

theorem levelLeLevelLam_3 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    SubalgebraDifferentiableOnCondition.extIffInProof K.level (matrixDep_8 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam := by
  have hc : (Fintype.card (FamElimInrDepNilData dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBound_10
  refine cBound_8 K.level _ _ (fun x : matrixInProof_2 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := h.levelLamPos; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [matrixDep_8, G.wt]
    · refine sumLeAdd_2 (by norm_num) (G.FamElimInrDepNilData.matrixDep β) _ fun j => ?_
      simp only [matrixDep_8, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)
      · obtain ⟨-, -, h1, h2⟩ := oneLePow_4 hs (G.FamElimInrDepNilData.submatrixIdentity β)
        by_cases hj : (j : ℕ) = G.FamElimInrDepNilData.matrixDep β
        · simp only [hτ, hj, arithmeticAllDegreesForm_8, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, arithmeticAllDegreesForm_8, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [matrixEqCard_5]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.levelLam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [h.addBoundPowPosLe_2, h.starPosAddBoundLe]
    calc n * K.level.κ * (Fintype.card (FamElimInrDepNilData dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.levelLam ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ)) ^ 2) := by
          refine mul_le_mul h.levelLeLevelLam ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam) ^ 2 := by nlinarith [h4]

theorem depLeLam (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    SubalgebraDifferentiableOnCondition.extIffInProof K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.levelLam)
        ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hc : (Fintype.card (FamElimInrDepNilData dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.hCardBound_10
  have hcard : ∑ _x : matrixInProof_2 dep, (1 : ℝ) = 2 * Fintype.card (FamElimInrDepNilData dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine cBound_8 K.level _ _ (fun _ : matrixInProof_2 dep => (N : ℝ)) ?_
      (by have := h.levelLamPos; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (N : ℝ) * (if (j : ℕ) = G.FamElimInrDepNilData.matrixDep β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact depEqMatrixDep hst β b j
        _ ≤ N := by simpa using sumLeC (n := n) N.cast_nonneg (G.FamElimInrDepNilData.matrixDep β)
    · have hsum : ∑ _x : matrixInProof_2 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (FamElimInrDepNilData dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.levelLam ^ 2 := by positivity
      calc n * K.level.κ * (2 * Fintype.card (FamElimInrDepNilData dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.levelLam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := by
            refine mul_le_mul h.levelLeLevelLam ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.levelLam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : matrixInProof_2 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : matrixInProof_2 dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => depEqMatrixDep hst α.1 α.2 j).trans
            (sumLeC zero_le_one _)
      _ = 2 * Fintype.card (FamElimInrDepNilData dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end ExplicitBounds.PrimeLevels
