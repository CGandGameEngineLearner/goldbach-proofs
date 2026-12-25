module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.OnePointZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open RadialMetricAction ResidueGeometry

section Windows
variable {η x : ℝ}

theorem valuePos_9 (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem mulLeMulOfNonnegLeftLe (hη : 0 < η) (hx : 0 < x) : lo η x ≤ hiEnd η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem valueNonneg_31 (hη : 0 < η) (existsCongr : η < 1 / 4) : 0 ≤ windowMass η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem expLeAdd_2 (hη : 0 < η) (existsCongr : η < 1 / 4) : Real.exp (windowMass η) ≤ 1 + η := by
  rw [windowMass, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem oneBound_72 (hη : 0 < η) (existsCongr : η < 1 / 4) : windowMass η ≤ 1 := by
  linarith [Real.add_one_le_exp (windowMass η), expLeAdd_2 hη existsCongr]

theorem subLeAdd_4 (hη : 0 < η) (existsCongr : η < 1 / 4) (hx : 0 < x) :
    hiEnd η x - lo η x ≤ (1 + η) * lo η x * windowMass η := by
  have hl := valuePos_9 existsCongr hx
  have hw := valueNonneg_31 hη existsCongr
  have ratio : hiEnd η x = lo η x * Real.exp (windowMass η) := by
    rw [windowMass, Real.exp_log (div_pos (by linarith) (by linarith)), lo, hiEnd, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (windowMass η) - 1 ≤ Real.exp (windowMass η) * windowMass η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-windowMass η)) (Real.exp_pos (windowMass η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (expLeAdd_2 hη existsCongr) hw
  rw [ratio]
  nlinarith
end Windows

theorem distLeIntegral {L : Type*} [CompleteRankLattice L] (x : L2Filtration L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.rankMeasure) :
    (A * dist x (x.truncate A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.rankMeasure := by
  rw [mul_pow, L2Filtration.distEqMax, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def cardBound (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem cardBoundLeMax (a b : σ × Fin n → ℝ≥0) : cardBound η Λ (a + b) = cardBound η Λ a + cardBound η Λ b :=
  funext fun _ => add_mul _ _ _

theorem cardBoundIdentity_6 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : cardBound η Λ (t • a) = t • cardBound η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem subMembershipIdentity_5 (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    subMembership (fun j => cardBound η Λ a (α, l, j)) m = subMembership (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [subMembership, cardBound, Finset.sum_mul, ite_mul, zero_mul]

theorem toNNRealIdentity_13 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (valuePos_9 hη (hl l l.2)).le

theorem cardBoundLeSum {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, cardBound η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((mulLeMulOfNonnegLeftLe hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [cardBound, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem cardBoundEqSum_2 [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (cardBound η Λ a (α, l, j) * cardBound η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η =
    ∑ x, ∑ y, (a x : ℝ) * cardEqT σ n (∑ x ∈ Λ, lo η x ^ 2 * windowMass η) x y * b y := by
  simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cardBound, NNReal.coe_mul, toNNRealIdentity_13 hη hl]
  ring

theorem cardBoundEqSum (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (cardBound η Λ a ((), l, j) : ℝ) * (j + 1) * windowMass η =
      eNNRealLeMetric n (∑ x ∈ Λ, lo η x * windowMass η) fun j => a ((), j) := by
  rw [Finset.sum_comm, eNNRealLeMetric]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cardBound, NNReal.coe_mul, toNNRealIdentity_13 hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p}

theorem expEqPolynomialIdentity [Fintype σ] (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    tendstoGtElimDistinct 𝒥 E a = 𝒥.comb E (cardBound η Λ a) := rfl

theorem lamInProof_3 (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ l) :
    SubmoduleZModSmulOnePointData (tendstoGtElimDistinct 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * windowMass η) (∑ x ∈ Λ, lo η x * windowMass η) l where
  add E a b hE := by rw [expEqPolynomialIdentity, cardBoundLeMax, 𝒥.addIdentity_7 E _ _ hE]; rfl
  smul E t a hE := by rw [expEqPolynomialIdentity, cardBoundIdentity_6, 𝒥.spanIdentityEq E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (cardBoundEqSum_2 hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  zMod_5 E a g hE := 𝒥.zMod_5 E _ g hE
  mvPolynomialDvdAeval E a α γ β χ hNeInProof hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.mvPolynomialDvdAeval E (cardBound η Λ a) α γ β χ 0 hNeInProof hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← subMembershipIdentity_5, ← subMembershipIdentity_5] at this
    simpa [expEqPolynomialIdentity] using this
  submoduleZMod_22 E Z f a hE hZImpl h := 𝒥.submoduleZMod_22 E Z f _ l hE hZImpl fun x =>
    (cardBoundLeSum hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE hEImpl := 𝒥.powDivisibility_3 E E' (cardBound η Λ a) _ hE hEImpl (cardBoundLeSum hη.1 hl a ())
  submoduleZMod_45 E Z a hE hZImpl := by
    rw [lab, one_smul]
    exact (𝒥.submoduleZMod_40 E Z _ hE hZImpl).trans (cardBoundEqSum hη.2 (fun x hx => (hl x hx).1) a)
  yMembership E a hE := 𝒥.yMembership E _ hE
  prod E Z a b y y' hE hZImpl hy hy' := 𝒥.prod E Z _ _ y y' hE hZImpl hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (cardBound η Λ a) 2 hE
    refine (distLeIntegral _ A int).trans (bound.trans_eq ?_)
    norm_num [expEqPolynomialIdentity, Nat.doubleFactorial]

end ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
