module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.SubLoc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.LoadPos

@[expose] public section

open Finset Filter

namespace ArithmeticProofFramework

namespace GridTensorNetworks

theorem sumIdentity_155 {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 :=
    { toFun y := (y 0, y 1, y 2, y 3)
      invFun y := Fin.cons y.1 (Fin.cons y.2.1 (Fin.cons y.2.2.1 (Fin.cons y.2.2.2 finZeroElim)))
      left_inv y := by
        funext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {u : ℕ}

def tableInProof_11 (t : DyadicFourCycleTable u) (z : weierstrassCurveSubmodule → Fin (2 ^ u)) : ℤ :=
  ∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (t.table 0 (z (loadInProof_2 0)) hAbel signType_10 : ℤ) * (t.table 1 (z (loadInProof_2 1)) hAbel signType_9 : ℤ) *
    (t.table 2 (z (loadInProof_2 2)) i₂₃ signType_9 : ℤ) * (t.table 3 (z (loadInProof_2 3)) i₂₃ signType_10 : ℤ)

theorem valueEqTable (t : DyadicFourCycleTable u) (z : weierstrassCurveSubmodule → Fin (2 ^ u)) :
    t.contract (fun v => z (loadInProof_2 v)) = tableInProof_11 t z / 2 ^ t.h := by
  simp [DyadicFourCycleTable.contract, tableInProof_11]

theorem tableLePow (t : DyadicFourCycleTable u) (z : weierstrassCurveSubmodule → Fin (2 ^ u)) : |(tableInProof_11 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have hs : ∀ s : SignType, |(s : ℝ)| ≤ 1 := fun s => by cases s <;> simp
  have hsum : ∀ {n : ℕ} {f : Fin n → ℝ} {b : ℝ}, (∀ i, |f i| ≤ b) → |∑ i, f i| ≤ n * b := fun h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))
  simp only [tableInProof_11, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  refine (hsum fun _ => hsum fun _ => hsum fun _ => hsum (b := 1) fun _ => ?_).trans_eq ?_
  · simp only [abs_mul]
    refine le_of_le_of_eq (b := 1 * 1 * 1 * 1) ?_ (by norm_num)
    gcongr <;> exact hs _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le t.hp
    have : u - t.p = d := by omega
    rw [this, show 2 * u = t.p + t.p + d + d by omega]
    push_cast
    ring

theorem tableGt (t : DyadicFourCycleTable u) : MaxCondition (fun z => (tableInProof_11 t z : ℚ))
    (logIdentity loadInProof fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine MaxCondition.logIdentity_11 loadInProof_2 (fun v x y => ![t.table 0 x (y 0) (y 2), t.table 1 x (y 0) (y 3),
    t.table 2 x (y 1) (y 3), t.table 3 x (y 1) (y 2)] v) (fun v x y y' hy => ?_) fun z => ?_
  · fin_cases v
    · simp [hy 0 false rfl, hy 2 false rfl]
    · simp [hy 0 true rfl, hy 3 false rfl]
    · simp [hy 1 false rfl, hy 3 true rfl]
    · simp [hy 1 true rfl, hy 2 true rfl]
  · simp only [tableInProof_11, Int.cast_sum, Int.cast_mul, Fin.prod_univ_four]
    exact (sumIdentity_155 (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) _).symm

theorem cutAndInteriorCoordinatesIdentity (z : weierstrassCurveSubmodule → Fin (2 ^ u)) : cutAndInteriorCoordinates _ z = oppositePairIndicator u fun v => z (loadInProof_2 v) := by
  rw [cutAndInteriorCoordinates, oppositePairIndicator, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr (by simp [loadInProof_2, Fin.forall_fin_two, eq_comm]) rfl rfl

theorem sumLeCard_13 {T : (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b :=
  (sum_le_sum fun z _ => h z).trans_eq (by simp [pow_mul'])

theorem tableIdentity {J C₀ : ℕ} (hu : 2 ≤ u) (hJImpl : (J : ℝ) ≤ 2 ^ u)
    (h : HasDyadicCycleApproximation u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) (t : Fin J → DyadicFourCycleTable u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (tableInProof_11 (t j) z : ℚ)) ∧
        ArithmeticCondition L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, hZImpl⟩ := h
  set D : (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (tableInProof_11 (t j) z : ℚ) with hD
  set Z' : (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ := fun z => 2 * Z fun v => z (loadInProof_2 v) with hZ'
  have hDv : ∀ z, (D z : ℝ) = 2 * ∑ j, (t j).contract fun v => z (loadInProof_2 v) := fun z => by
    simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, valueEqTable, mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have h4 : (4 : ℝ) ≤ 2 ^ u := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := pow_le_pow_right₀ one_le_two hu
  have honeImpl : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ one_le_two
  have hE : ∀ z, |((cutAndInteriorCoordinates (Fin (2 ^ u)) - D - Z' :) z : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) := fun z => by
    have := hZImpl fun v => z (loadInProof_2 v)
    rw [abs_le] at this ⊢
    simp only [Pi.sub_apply, Rat.cast_sub, hDv, hZ', cutAndInteriorCoordinatesIdentity]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have hDle : ∀ z, |(D z : ℝ)| ≤ 2 * 2 ^ (3 * u) := fun z => by
    have h1 : ∀ j, |(t j).contract fun v => z (loadInProof_2 v)| ≤ 2 ^ (2 * u) := fun j => by
      rw [valueEqTable, abs_div, abs_of_pos (a := (2 : ℝ) ^ _) (by positivity)]
      exact (div_le_self (abs_nonneg _) (honeImpl _)).trans (tableLePow _ _)
    have h2 := (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => h1 j)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [hDv, abs_mul, abs_two, show 3 * u = u + 2 * u by ring, pow_add]
    gcongr
    exact h2.trans (by gcongr)
  have hZLePow : ∀ z, |(Z' z : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    have h1 := abs_le.1 (hE z)
    have h2 := abs_le.1 (hDle z)
    have h3 : |(cutAndInteriorCoordinates _ z : ℝ)| ≤ 1 := by
      unfold cutAndInteriorCoordinates
      split_ifs <;> simp
    have h5 : (1 : ℝ) / 2 ^ ((C₀ + 5) * u) ≤ 1 := div_le_self zero_le_one (honeImpl _)
    have h6Impl : (4 : ℝ) ≤ 2 ^ (3 * u) := h4.trans (pow_le_pow_right₀ one_le_two (by omega))
    simp only [Pi.sub_apply, Rat.cast_sub] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h8Impl : (2 : ℝ) ^ (4 * u) * (4 * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := by
    rw [show 8 * u = 4 * u + (u + 3 * u) by ring, pow_add, pow_add]
    gcongr
  refine ⟨![D, cutAndInteriorCoordinates _ - D - Z', Z'], t, rfl, ?_, fun z => ⟨_, rfl⟩, (sumLeCard_13 hE).trans ?_,
    div_le_self zero_le_one (honeImpl _), honeImpl _, (sumLeCard_13 hDle).trans (le_trans (by gcongr; norm_num) h8Impl),
    (sumLeCard_13 hZLePow).trans h8Impl⟩
  · exact (add_assoc ..).trans (by simp)
  · rw [show (C₀ + 5) * u = C₀ * u + 4 * u + u by ring, pow_add, pow_add]
    field_simp
    linarith

end GridTensorNetworks

end ArithmeticProofFramework
