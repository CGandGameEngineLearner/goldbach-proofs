import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.CardRootAck
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.NeZeroSubmoduleCondition

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

section Points

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
  {κ κ₁ : ℝ} {l : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem evalAddMonoidHomZMod {q : ℕ} [NeZero q] {E : σ → MixedSampleSpace → ZMod q}
    (h : IsUniformLocal fun ω α => E α ω) (β : σ) : IsUniformLocal (E β) :=
  h.comp (ResidueGeometry.cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)

private theorem distLeSum_14 (hz : SubmoduleZModSmulOnePointData ζ κ κ₁ l) (E E' : σ → MixedSampleSpace → ZMod (p ^ n))
    (a : σ × Fin n → ℝ≥0) (hE : IsUniformLocal fun ω α => E α ω) (hEImpl : IsUniformLocal fun ω α => E' α ω)
    (s : Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(ResidueGeometry.H fun ω => E α ω - E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ hEImpl fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i : Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit : (fun x : σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0) + fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h : x.1 = β <;> simp [h, hβ]
    have hsingle : ∀ F : σ → MixedSampleSpace → ZMod (p ^ n), (IsUniformLocal fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ hEImpl, Finset.sum_insert hβ, hsingle E hE,
      hsingle E' hEImpl]
    refine (distBound _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (evalAddMonoidHomZMod hE β) (evalAddMonoidHomZMod hEImpl β)

end Points

def SubmodulePrimesCondition_7 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (P : Nat.Primes) (E E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (p p' : ℝ)
      (a : σ × Fin n → ℝ≥0),
    P ∈ S.idealNeZero → ZModCondition_2 ((P : ℕ) ^ n) Z E p → ZModCondition_2 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.matrixNeZero P E a) (S.matrixNeZero P E' a) ≤ (∑ x, (a x : ℝ)) * S.lamBinEntropy_3 (p + p')

theorem hEAddNonneg : SubmodulePrimesCondition_7 := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE hEImpl hpp
  have hp : 0 ≤ p + p' :=
    add_nonneg (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans hEImpl.2)
  have differentiableOnEqExp : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.realInProof_18 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hLogBound_17 P hP).2 n.cast_nonneg
  have hH (α : σ) : ResidueGeometry.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.realInProof_18) :=
    (hELoc_2 _ Z E E' p p' hE hEImpl hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left differentiableOnEqExp hp))
  have h := distLeSum_14 (S.lamInProof_16 P hP) E E' a hE.1 hEImpl.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [RootAckPrimesLogSizesData.lamBinEntropy_3, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z : ℝ, 4 * (x * y) * z = y * (4 * x * z) by
    intros; ring]
  gcongr
  exact hH α

def PrimesSubmoduleCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.idealNeZero → IsUniformLocal (fun ω α => E α ω) →
    dist (S.matrixNeZero P E a) (S.matrixNeZero P E b) = extIffInProof S a b ∧ radius (S.matrixNeZero P E a) = extIffInProof S a 0 ∧
      conePairing (S.matrixNeZero P E a) (S.matrixNeZero P E b) = extIffInProof_2 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

section EqSelfIffTrueSqrtEqZeroTheory

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem subEqAdd_7 (S : RootAckPrimesLogSizesData d n) (u v : σ × Fin n → ℝ) :
    extIffInProof_2 S (fun x => u x - v x) (fun x => u x - v x) =
      extIffInProof_2 S u u - extIffInProof_2 S u v - extIffInProof_2 S v u + extIffInProof_2 S v v := by
  simp only [extIffInProof_2, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem sumBound_141 (S : RootAckPrimesLogSizesData d n) (c : σ × Fin n → ℝ) :
    extIffInProof_2 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  simp only [extIffInProof_2, cardEqT, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j) * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n * S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring

end EqSelfIffTrueSqrtEqZeroTheory

theorem matrixLam : PrimesSubmoduleCondition_2 := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v : σ × Fin n → ℝ≥0) : conePairing (S.matrixNeZero P E u) (S.matrixNeZero P E v) =
      extIffInProof_2 S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    (S.lamInProof_16 P hP).gram E u v hU
  have sqrtLog_7 (u : σ × Fin n → ℝ≥0) : radius (S.matrixNeZero P E u) ^ 2 =
      extIffInProof_2 S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    rw [← hip, RadialMetricAction.conePairing, dist_self]
    ring
  have hdist : dist (S.matrixNeZero P E a) (S.matrixNeZero P E b) ^ 2 =
      extIffInProof_2 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [subEqAdd_7, ← hip, ← hip, ← hip, ← hip, RadialMetricAction.conePairing, RadialMetricAction.conePairing, RadialMetricAction.conePairing, RadialMetricAction.conePairing,
      dist_self, dist_self, dist_comm (S.matrixNeZero P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [extIffInProof, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [extIffInProof, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← sqrtLog_7]
    exact (Real.sqrt_sq dist_nonneg).symm

def ExtIffCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    extIffInProof S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

theorem sqSqrtMaxLe : ExtIffCondition := by
  intro A d n S σ _ _ a b
  have := S.hValueNonneg_3
  rw [extIffInProof, Real.sq_sqrt']
  exact max_le (sumBound_141 S _) (by positivity)

def ExplicitBoundsCondition_10 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), SubgroupEquivLocCondition_2 S (fun P E => S.matrixNeZero P E a) ∧
      SubgroupEquivLocCondition_2 S fun P E => S.hResIdentity P E a

theorem lamZMod : ExplicitBoundsCondition_10 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.lamInProof_16 P hP).zMod_5 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.zMod_5 E a g hU

end ExplicitBounds.SubalgebraDifferentiableOnCondition
