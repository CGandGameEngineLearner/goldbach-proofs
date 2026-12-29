import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Dual fundamental weights and the height pairing

The identity G G_inv = 1 suffices to obtain the duality and height
formulas. Finiteness of the index type bounds the set of nonnegative
coefficient vectors with a fixed height bound.
-/

open Matrix

universe u

namespace Liuxiv.DominantWeightPairing

/-- A rational pairing matrix equipped with a right inverse. -/
structure WeightPairingDatum (ι : Type u) [Fintype ι] [DecidableEq ι] where
  G : Matrix ι ι ℚ
  G_inv : Matrix ι ι ℚ
  mul_inv_left : G * G_inv = 1

namespace WeightPairingDatum

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Evaluation of the second coordinate vector on the image of the first. -/
def pairing (d : WeightPairingDatum ι) (x y : ι → ℚ) : ℚ :=
  ∑ i, y i * (d.G *ᵥ x) i

/-- A simple root in the chosen coordinates. -/
def alpha (k : ι) : ι → ℚ := fun i => if i = k then 1 else 0

/-- The column of the right inverse dual to the indexed simple root. -/
def omegaDual (d : WeightPairingDatum ι) (j : ι) : ι → ℚ :=
  d.G_inv *ᵥ alpha j

/-- The sum of the fundamental coweights. -/
def rhoDual (d : WeightPairingDatum ι) : ι → ℚ :=
  ∑ j ∈ (Finset.univ : Finset ι), d.omegaDual j

theorem pairing_add (d : WeightPairingDatum ι) (x y z : ι → ℚ) :
    d.pairing (x + y) z = d.pairing x z + d.pairing y z := by
  simp only [pairing, mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairing_sum (d : WeightPairingDatum ι) (f : ι → ι → ℚ) (z : ι → ℚ) :
    d.pairing (∑ j ∈ (Finset.univ : Finset ι), f j) z =
      ∑ j ∈ (Finset.univ : Finset ι), d.pairing (f j) z := by
  simp only [pairing, mulVec_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem pairing_smul (d : WeightPairingDatum ι) (c : ℚ) (x y : ι → ℚ) :
    d.pairing (c • x) y = c * d.pairing x y := by
  simp only [pairing, mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mulVec_omegaDual (d : WeightPairingDatum ι) (j : ι) :
    d.G *ᵥ d.omegaDual j = alpha j := by
  rw [omegaDual, mulVec_mulVec, d.mul_inv_left, one_mulVec]

theorem pairing_alpha (d : WeightPairingDatum ι) (x : ι → ℚ) (k : ι) :
    d.pairing x (alpha k) = (d.G *ᵥ x) k := by
  simp [pairing, alpha]

theorem pairing_omegaDual_alpha (d : WeightPairingDatum ι) (j k : ι) :
    d.pairing (d.omegaDual j) (alpha k) = if j = k then 1 else 0 := by
  rw [pairing_alpha, mulVec_omegaDual, alpha]
  simp only [eq_comm]

theorem mulVec_rhoDual_eq_one (d : WeightPairingDatum ι) : d.G *ᵥ d.rhoDual = 1 := by
  rw [rhoDual, mulVec_sum]
  funext i
  simp [Finset.sum_apply, mulVec_omegaDual, alpha]

theorem pairing_rhoDual_alpha (d : WeightPairingDatum ι) (k : ι) :
    d.pairing d.rhoDual (alpha k) = 1 := by
  rw [pairing_alpha, mulVec_rhoDual_eq_one]
  rfl

/-- Expansion in the dual fundamental basis. -/
def weightOfCoeffs (d : WeightPairingDatum ι) (m : ι → ℚ) : ι → ℚ :=
  ∑ j ∈ (Finset.univ : Finset ι), m j • d.omegaDual j

theorem pairing_weightOfCoeffs_alpha (d : WeightPairingDatum ι) (m : ι → ℚ) (k : ι) :
    d.pairing (d.weightOfCoeffs m) (alpha k) = m k := by
  simp [weightOfCoeffs, pairing_sum, pairing_smul, pairing_omegaDual_alpha]

/-- All simple-root pairings are nonnegative. -/
def IsDominant (d : WeightPairingDatum ι) (w : ι → ℚ) : Prop :=
  ∀ k, 0 ≤ d.pairing w (alpha k)

theorem dominant_weightOfCoeffs_iff (d : WeightPairingDatum ι) (m : ι → ℚ) :
    d.IsDominant (d.weightOfCoeffs m) ↔ ∀ j, 0 ≤ m j := by
  simp only [IsDominant, pairing_weightOfCoeffs_alpha]

/-- Natural root coordinates, viewed over the rationals. -/
def coneWeight (n : ι → ℕ) : ι → ℚ := fun k => (n k : ℚ)

theorem pairing_twiceRhoDual_coneWeight (d : WeightPairingDatum ι) (n : ι → ℕ) :
    d.pairing (2 • d.rhoDual) (coneWeight n) = 2 * ∑ j, (n j : ℚ) := by
  rw [two_smul ℕ, pairing_add, two_mul]
  simp [pairing, coneWeight, mulVec_rhoDual_eq_one]

/-- Each coordinate of a bounded nonnegative sum lies in the same finite interval. -/
noncomputable instance bounded_height_fintype (N : ℕ) :
    Fintype {n : ι → ℕ // (∑ j, n j) ≤ N} := by
  let f : {n : ι → ℕ // (∑ j, n j) ≤ N} → (ι → Fin (N + 1)) := fun n j =>
    ⟨n.val j, Nat.lt_succ_of_le ((Finset.single_le_sum (f := n.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans n.property)⟩
  exact Fintype.ofInjective f fun x y h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i))

end WeightPairingDatum

def a2Cartan : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -1, 2]

def a2CartanInv : Matrix (Fin 2) (Fin 2) ℚ := !![2 / 3, 1 / 3; 1 / 3, 2 / 3]

def a2WeightPairingDatum : WeightPairingDatum (Fin 2) where
  G := a2Cartan
  G_inv := a2CartanInv
  mul_inv_left := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a2Cartan, a2CartanInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem a2_omegaDual_zero : a2WeightPairingDatum.omegaDual 0 = ![2 / 3, 1 / 3] := by
  funext i
  fin_cases i <;>
    norm_num [WeightPairingDatum.omegaDual, WeightPairingDatum.alpha,
      a2WeightPairingDatum, a2CartanInv, mulVec, dotProduct, Fin.sum_univ_two]

theorem a2_omegaDual_one : a2WeightPairingDatum.omegaDual 1 = ![1 / 3, 2 / 3] := by
  funext i
  fin_cases i <;>
    norm_num [WeightPairingDatum.omegaDual, WeightPairingDatum.alpha,
      a2WeightPairingDatum, a2CartanInv, mulVec, dotProduct, Fin.sum_univ_two]

theorem a2_rhoDual : a2WeightPairingDatum.rhoDual = ![1, 1] := by
  rw [WeightPairingDatum.rhoDual, Fin.sum_univ_two, a2_omegaDual_zero, a2_omegaDual_one]
  funext i
  fin_cases i <;> norm_num

/-- In type D4 node 1 is the central node. -/
def d4Cartan : Matrix (Fin 4) (Fin 4) ℚ :=
  !![2, -1, 0, 0;
    -1, 2, -1, -1;
    0, -1, 2, 0;
    0, -1, 0, 2]

def d4RhoDual : Fin 4 → ℚ := ![3, 5, 3, 3]

theorem d4_cartan_mulVec_rhoDual_eq_one (k : Fin 4) : (d4Cartan *ᵥ d4RhoDual) k = 1 := by
  fin_cases k <;>
    norm_num [d4Cartan, d4RhoDual, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The trivalent node is 3 in the specified E6 numbering. -/
def e6Cartan : Matrix (Fin 6) (Fin 6) ℚ :=
  !![2, 0, -1, 0, 0, 0;
    0, 2, 0, -1, 0, 0;
    -1, 0, 2, -1, 0, 0;
    0, -1, -1, 2, -1, 0;
    0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, -1, 2]

def e6RhoDual : Fin 6 → ℚ := ![8, 11, 15, 21, 15, 8]

theorem e6_cartan_mulVec_rhoDual_eq_one (k : Fin 6) : (e6Cartan *ᵥ e6RhoDual) k = 1 := by
  fin_cases k <;>
    norm_num [e6Cartan, e6RhoDual, mulVec, dotProduct, Fin.sum_univ_succ]

end Liuxiv.DominantWeightPairing
