module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.OnePointSumComp

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev IsAlgClosedCharZeroCondition : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev PointImpl : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def onePointZMod_17 : PointImpl p → OnePoint (ZMod p) → IsAlgClosedCharZeroCondition p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem injectiveInProof_150 (x : PointImpl p) : Function.Injective (onePointZMod_17 x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [onePointZMod_17]

theorem sumIdentity_388 (f : IsAlgClosedCharZeroCondition p → ℝ) : ∑ x, ∑ t, f (onePointZMod_17 x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, onePointZMod_17, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def matrixInProof_531 (l : IsAlgClosedCharZeroCondition p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => matrixInProof_165 p x.1 x.2

theorem matrixNeZero_51 (l : IsAlgClosedCharZeroCondition p) : (matrixInProof_531 K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [matrixInProof_531]
  · induction j using OnePoint.rec <;> simp [matrixInProof_531, matrixInProof_165, Matrix.det_fin_three]

variable (K) in
def fieldIdentity : PointImpl p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem detIdentity_21 (x : PointImpl p) : (fieldIdentity K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [fieldIdentity, Matrix.det_fin_three]
  · simp [fieldIdentity, Matrix.det_fin_three]

theorem matrixEqMul_56 (x : PointImpl p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (matrixInProof_531 K (onePointZMod_17 x t) 0) (fieldIdentity K x) =
    ![c * toZeroMatrix (onePointEmbedding p t) 0 0, c * toZeroMatrix (onePointEmbedding p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [matrixInProof_531, onePointZMod_17, fieldIdentity, onePointEmbedding, toZeroMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [matrixInProof_531, matrixInProof_165, onePointZMod_17, fieldIdentity, onePointEmbedding, toZeroMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [matrixInProof_531, matrixInProof_165, onePointZMod_17, fieldIdentity, onePointEmbedding, toZeroMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [matrixInProof_531, matrixInProof_165, onePointZMod_17, fieldIdentity, onePointEmbedding, toZeroMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem matrixIdentity_800 {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2 * H' j 2 - H j 2 * H' i 2)⁻¹ • (H' j 2 • Pi.single i 1 - H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring

theorem matrixIdentity_581 (x y : PointImpl p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (fieldIdentity K x) 2 = 1 ∧ Matrix.vecMul l (fieldIdentity K y) 2 = 0 := by
  refine matrixIdentity_800 ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj : ∀ a b : ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [fieldIdentity]
  · induction j using OnePoint.rec <;> simp [fieldIdentity] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [fieldIdentity] at h₁ h₂
  · simp_all [fieldIdentity, Prod.ext_iff]

theorem finitePlaceLeInfinitePlace [Infinite K] {z : IsAlgClosedCharZeroCondition p → M.F} {R : ℕ} (hz : ∀ l, IsIntegerStepWithin (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * ∑ l, onePoint_11 (z l) R - p * ∑ l, onePoint_10 (z l) R +
      ∑ x, onePoint_10 (onePointData (onePoint_7 p K) (onePoint_6 p fun t => z (onePointZMod_17 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    rank (⨅ l, subInProof_63 (matrixInProof_531 K l) (z l) R n : M.Sub (ProjectiveVarietiesCondition n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (PointImpl p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := matrixIdentity_353 (detIdentity_21 (K := K)) matrixIdentity_581 q hn
  have key := sumBound_66 (fun l => subInProof_63 (matrixInProof_531 K l) (z l) R n) onePointZMod_17 injectiveInProof_150
    (fun x => matrixInProof_276 (fieldIdentity K x) q n) S hS (fun x t => subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (z (onePointZMod_17 x t)) R q)
    fun x t => matrixLeSubmoduleIdentity (by rw [matrixEqOne_2]; exact one_ne_zero) (matrixEqMul_56 x t).choose_spec _ R q n
  have line : ∀ l, subInProof_50 (subInProof_63 (matrixInProof_531 K l) (z l) R n) = (n + 1) * onePoint_11 (z l) R - onePoint_10 (z l) R := fun l =>
    subEqAdd_2 (matrixNeZero_51 l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => matrixEqOnePoint (fun t => hz (onePointZMod_17 x t)) le_rfl, Finset.sum_sub_distrib,
    sumIdentity_388 fun l => onePoint_10 (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, subInProof_50, rank_top_eq_card_mul_mass, cardEqAdd_3] at key
  linarith

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
