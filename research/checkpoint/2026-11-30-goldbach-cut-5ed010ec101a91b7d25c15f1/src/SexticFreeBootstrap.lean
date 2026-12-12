import SexticBandOperatorCompletion

/-!
# Transposing the actual free sextic operator

The forward matrix uses squarefree supported row ideals and sixth-power-free
supported column ideals. Reciprocity and one phase-class partition give the
reversed matrix estimate with an absolute constant.
-/

namespace GoldbachSexticFreeBootstrap
open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (Supported mem_fullRange supported_primaryGenerator_ne_zero)
open OAI.CanonicalRowCompletion
open OAI.CompletedGauss (primaryGenerator)
open OAI.ActualEisensteinCoordinates (residue)
open OAI.QuadraticAllOddCRT (quadraticRaySign)
open GoldbachSexticEisensteinCompletion (freeRange)
open GoldbachSexticBandOperatorCompletion (TransposedFreeCapacity)
open scoped BigOperators Classical

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "Ray" => EisensteinEPrimaryPhase.Coord

def forwardEnvelope (α ε A B : ℝ) : ℝ :=
  (A * B) ^ ε * (A + B ^ α + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ))

def forwardMatrix {r s : Finset Id} : Matrix (↥r) (↥s) ℂ :=
  fun I J => idealRowHom (primaryGenerator I.val) J.val

/-- The matrix energy on actual squarefree rows and all free columns. -/
def ForwardFreeCapacity (α ε T : ℝ) : Prop :=
  ∀ (rows : Finset Id), (∀ I ∈ rows, Supported I ∧ Squarefree I) →
    ∀ (A : ℝ), 1 ≤ A → (∀ I ∈ rows, N[I] ≤ A) →
    ∀ (B : ℝ), 1 ≤ B → ∀ v : (↥(freeRange B)) → ℂ,
      (∑ I : rows, ‖∑ J : freeRange B, forwardMatrix I J * v J‖ ^ 2) ≤
        T * forwardEnvelope α ε A B * ∑ J, ‖v J‖ ^ 2

private theorem raySign_norm_le (a b : Ray) : ‖(quadraticRaySign a b : ℂ)‖ ≤ 1 := by
  unfold quadraticRaySign
  split
  · split <;> norm_num
  · norm_num

private theorem free_supported {X : ℝ} {I : Id} (hI : I ∈ freeRange X) : Supported I :=
  (mem_fullRange.mp (Finset.mem_filter.mp hI).1).1

private theorem forwardEnvelope_nonneg {α ε A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ forwardEnvelope α ε A B := by unfold forwardEnvelope; positivity

private theorem norm_sq_le_of_energy {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (F : Matrix m n ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v : n → ℂ, (∑ i, ‖∑ j, F i j * v j‖ ^ 2) ≤ M * ∑ j, ‖v j‖ ^ 2) :
    ‖FiniteSieveOperator.operator F‖ ^ 2 ≤ M := by
  have hop : ‖FiniteSieveOperator.operator F‖ ≤ Real.sqrt M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hM, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [FiniteSieveOperator.operator_apply] using h (fun j => x j)
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hM)

private theorem reciprocity_operator_norm_le {r s : Finset Id}
    (hr : ∀ I ∈ r, Supported I) (hs : ∀ J ∈ s, Supported J) :
    ‖FiniteSieveOperator.operator (fun I : s => fun J : r =>
      star (forwardMatrix I J))‖ ≤ 16 * ‖FiniteSieveOperator.operator
        (forwardMatrix : Matrix (↥r) (↥s) ℂ)‖ := by
  let F : Matrix (↥r) (↥s) ℂ := forwardMatrix
  let G : Matrix (↥s) (↥r) ℂ := fun I J => star (forwardMatrix I J)
  let a (I : s) : Ray := residue (primaryGenerator I.val)
  let b (J : r) : Ray := residue (primaryGenerator J.val)
  let left (k : Ray) (I : s) : ℂ := if a I = k then 1 else 0
  let right (k : Ray) (J : r) : ℂ := star (quadraticRaySign (b J) k : ℂ)
  have hl (k : Ray) (I : s) : ‖left k I‖ ≤ 1 := by dsimp [left]; split <;> simp
  have hr' (k : Ray) (J : r) : ‖right k J‖ ≤ 1 := by
    change ‖star (quadraticRaySign (b J) k : ℂ)‖ ≤ 1
    rw [norm_star]
    exact raySign_norm_le (b J) k
  have heq (I : s) (J : r) :
      G I J = ∑ k : Ray, (1 : ℂ) * (left k I * F.conjTranspose I J * right k J) := by
    have hrec := idealRowHom_ideal_reciprocity J.val I.val (hr J.val J.property) (hs I.val I.property)
    change star (idealRowHom (primaryGenerator I.val) J.val) = _
    rw [hrec, star_mul]
    simp only [left, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hop := FiniteSieveOperator.separated_phase_norm_le G F.conjTranspose
    (fun _ : Ray => (1 : ℂ)) left right hl hr' heq
  rw [FiniteSieveOperator.operator_conjTranspose_norm] at hop
  have hconst : (∑ _ : Ray, ‖(1 : ℂ)‖) = (16 : ℝ) := by norm_num [Fintype.card_prod]
  rw [hconst] at hop
  exact hop

/-- A forward estimate of size `A + B^α + A^(5/6) B^(1/3)` supplies
the transposed input for the two completion procedures. -/
theorem transposed_of_forward {α ε T : ℝ} (hT : 0 ≤ T)
    (h : ForwardFreeCapacity α ε T) : TransposedFreeCapacity α ε (256 * T) := by
  intro cols hcols L hL hcap X hX c
  let rows := freeRange X
  let F : Matrix (↥cols) (↥rows) ℂ := forwardMatrix
  let G : Matrix (↥rows) (↥cols) ℂ := fun I J => star (forwardMatrix I J)
  let v (J : cols) : ℂ := star (c J.val)
  have hM : 0 ≤ T * forwardEnvelope α ε L X :=
    mul_nonneg hT (forwardEnvelope_nonneg (zero_le_one.trans hL) (zero_le_one.trans hX))
  have hF := norm_sq_le_of_energy F hM (h cols hcols L hL hcap X hX)
  have hR : ‖FiniteSieveOperator.operator G‖ ≤ 16 * ‖FiniteSieveOperator.operator F‖ :=
    reciprocity_operator_norm_le (fun I hI => (hcols I hI).1) (fun _ => free_supported)
  have hnorm : ‖FiniteSieveOperator.operator G‖ ^ 2 ≤ 256 * (T * forwardEnvelope α ε L X) := by
    calc
      _ ≤ (16 * ‖FiniteSieveOperator.operator F‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
      _ = 256 * ‖FiniteSieveOperator.operator F‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (by norm_num)
  have hv (I : rows) : (∑ J : cols, G I J * v J) =
      star (∑ J ∈ cols, idealRowHom (primaryGenerator I.val) J * c J) := by
    simp only [G, forwardMatrix, v, star_sum, star_mul]
    rw [Finset.sum_coe_sort cols
      (fun J => star (idealRowHom (primaryGenerator I.val) J) * star (c J))]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hE := (FiniteSieveOperator.energy_bound G v).trans
    (mul_le_mul_of_nonneg_right hnorm (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  simp_rw [hv, norm_star] at hE
  simp only [v, norm_star] at hE
  rw [Finset.sum_coe_sort rows (fun I => ‖∑ J ∈ cols, idealRowHom (primaryGenerator I) J * c J‖ ^ 2),
    Finset.sum_coe_sort cols (fun J => ‖c J‖ ^ 2)] at hE
  change _ ≤ 256 * T * (X * L) ^ ε *
    (X ^ α + L + X ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) +
      X ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) * (∑ J ∈ cols, ‖c J‖ ^ 2)
  have hs : 0 ≤ 256 * T * (X * L) ^ ε := by positivity
  calc
    _ ≤ 256 * (T * forwardEnvelope α ε L X) * (∑ J ∈ cols, ‖c J‖ ^ 2) := hE
    _ = 256 * T * (X * L) ^ ε *
        (X ^ α + L + X ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) * (∑ J ∈ cols, ‖c J‖ ^ 2) := by
      unfold forwardEnvelope
      rw [mul_comm L X]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      apply mul_le_mul_of_nonneg_left _ hs
      have hp : 0 ≤ X ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) := by positivity
      linarith

end
end GoldbachSexticFreeBootstrap

#print axioms GoldbachSexticFreeBootstrap.transposed_of_forward
