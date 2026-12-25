import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.MCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardCondition

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

def SubmoduleCondition_76 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    ExplicitBoundsCondition_2 S Z a y e p m → ExplicitBoundsCondition_2 S Z a y.shiftByNegFirstMoment e p m

theorem submoduleCondition_39 : SubmoduleCondition_76 := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := liftDistBound S Z _ y e p m h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  have hc : (S.matrixNeZero P E a).shiftByNegFirstMoment = S.matrixNeZero P E a := by
    simp [L2Filtration.shiftByNegFirstMoment, (S.lamInProof_16 P hP).mean E a hE.1]
  simpa only [hc] using hq P hP logHeightInProof_8 E hE

def SubmoduleRangeCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    ExplicitBoundsCondition_2 S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → ExplicitBoundsCondition_2 S Z a y e p m

theorem dsimpLam : SubmoduleRangeCondition_2 := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  dsimp only
  rw [(S.lamInProof_16 P hP).sub E i a hE.1 ha]
  exact hq P hP logHeightInProof_8 (E ∘ i) (zModAddMonoidHom_2 _ Z E p hE i)

def SubmoduleCondition_63 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    ExplicitBoundsCondition_2 S Z a y e p m → ExplicitBoundsCondition_2 S Z (ξ • a) (ξ • y) (ξ * e) p m

theorem submoduleCondition_41 : SubmoduleCondition_63 := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  dsimp only
  rw [ArithmeticGaussianGeometry.resIdentity, (S.lamInProof_16 P hP).smul E ξ a hE.1, RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left (hq P hP logHeightInProof_8 E hE) ξ.coe_nonneg

def SubmoduleCondition_72 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    ExplicitBoundsCondition_2 S Z a y e p m →
        HasFDerivAtFderivCondition S Z (fun P E => S.hResIdentity P E a) y (e + S.subringMembershipScale * ∑ x, (a x : ℝ)) p m

theorem submoduleCondition_42 : SubmoduleCondition_72 := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  calc dist (A.reduceFiltration P y) (S.hResIdentity P E a)
      ≤ dist (A.reduceFiltration P y) (S.matrixNeZero P E a) + dist (S.matrixNeZero P E a) (S.hResIdentity P E a) := dist_triangle
          _ _ _
    _ ≤ e + S.subringMembershipScale * ∑ x, (a x : ℝ) := add_le_add (hq P hP logHeightInProof_8 E hE)
        ((dist_comm _ _).le.trans (S.carrierInProof_10 P hP E a hE.1))

def SubmoduleExpCondition_8 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, subMembership (fun j => a (α, j)) l ≤ subMembership (fun j => a (γ, j)) l) →
    (ExplicitBoundsCondition_2 S Z a y e p m → ExplicitBoundsCondition_2 S (submoduleInProof_131 Z α γ β χ) a y e p (m + 2 *
        T)) ∧
      (ExplicitBoundsCondition_2 S (submoduleInProof_131 Z α γ β χ) a y e p m → ExplicitBoundsCondition_2 S Z a y e p (m + 2 *
          T))

theorem hunitFilterPrimes_2 : SubmoduleExpCondition_8 := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T hNeInProof hβ hT hlev
  have hunit := filterPrimes_4 S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => primesCondition_3 S _ _ _ _ (primesCondition S _ _ _ _ h hunit) le_rfl ?_,
    fun h => primesCondition_3 S _ _ _ _ (primesCondition S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' hEImpl
    obtain ⟨E, hE, rfl⟩ := hbExistsRightInv _ Z E' p α γ β χ hNeInProof hu hEImpl
    dsimp only
    rw [(S.lamInProof_16 P hP).mvPolynomialDvdAeval E a α γ _ _ hNeInProof hu hE.1 hlev]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.lamInProof_16 P hP).mvPolynomialDvdAeval E a α γ _ _ hNeInProof hu hE.1 hlev]
    exact h _ (polynomialZMod _ Z E p α γ β χ hE hNeInProof hu)

def SubmoduleExpCondition_14 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    ExplicitBoundsCondition_2 S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    ExplicitBoundsCondition_2 S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

theorem hunitFilterPrimes : SubmoduleExpCondition_14 := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := filterPrimes_4 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine primesCondition_3 S _ _ _ _ (primesCondition S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' hEImpl
  have hu' (α : σ) : IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α : σ) : (ZMod ((P : ℕ) ^ n))ˣ := (hu' α).unit
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => ((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) * v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := pushNotInProof_5 _ (fun α ω => β α * Z α ω) E' p Z Φ hEImpl
    (fun w => ⟨fun α => u α * w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have hEqImpl : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← hEqImpl, S.carrierInProof_11 P hP _ a u hE.1]
  exact h _ hE

end ExplicitBounds.SubalgebraDifferentiableOnCondition
