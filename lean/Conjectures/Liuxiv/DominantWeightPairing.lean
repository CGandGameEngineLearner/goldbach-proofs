import Mathlib

universe u

open scoped BigOperators
open Matrix

namespace Liuxiv.DominantWeightPairing

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

structure WeightPairingDatum (ι : Type u) [Fintype ι] [DecidableEq ι] where
  G : Matrix ι ι ℚ
  G_inv : Matrix ι ι ℚ
  mul_inv_left : G * G_inv = 1

namespace WeightPairingDatum

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

def pairing (d : WeightPairingDatum ι) (x y : ι → ℚ) : ℚ := ∑ i, y i * (d.G *ᵥ x) i

def alpha (k : ι) : ι → ℚ := fun i => if i = k then 1 else 0

def omegaDual (d : WeightPairingDatum ι) (j : ι) : ι → ℚ := d.G_inv *ᵥ alpha j

def rhoDual (d : WeightPairingDatum ι) : ι → ℚ :=
  ∑ j ∈ (Finset.univ : Finset ι), d.omegaDual j

theorem pairing_add (d : WeightPairingDatum ι) (x y z : ι → ℚ) :
    d.pairing (x + y) z = d.pairing x z + d.pairing y z := by
  simp only [pairing, Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairing_sum (d : WeightPairingDatum ι) (f : ι → ι → ℚ) (z : ι → ℚ) :
    d.pairing (∑ j ∈ (Finset.univ : Finset ι), f j) z =
      ∑ j ∈ (Finset.univ : Finset ι), d.pairing (f j) z := by
  simp only [pairing]
  have hmul : d.G *ᵥ ∑ j ∈ (Finset.univ : Finset ι), f j =
      ∑ j ∈ (Finset.univ : Finset ι), d.G *ᵥ f j :=
    Matrix.mulVec_sum _ _ _
  have hpush : (∑ j ∈ (Finset.univ : Finset ι), d.G *ᵥ f j) =
      fun i => ∑ j ∈ (Finset.univ : Finset ι), (d.G *ᵥ f j) i := by
    funext i
    exact Finset.sum_apply i _ _
  rw [hmul, hpush]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem pairing_smul (d : WeightPairingDatum ι) (c : ℚ) (x y : ι → ℚ) :
    d.pairing (c • x) y = c * d.pairing x y := by
  simp only [pairing, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mulVec_omegaDual (d : WeightPairingDatum ι) (j : ι) :
    d.G *ᵥ d.omegaDual j = alpha j := by
  simp only [omegaDual]
  rw [Matrix.mulVec_mulVec, d.mul_inv_left, Matrix.one_mulVec]

theorem pairing_alpha (d : WeightPairingDatum ι) (x : ι → ℚ) (k : ι) :
    d.pairing x (alpha k) = (d.G *ᵥ x) k := by
  simp only [pairing, alpha]
  rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik])
    (fun h => absurd (Finset.mem_univ k) h)]
  simp

theorem pairing_omegaDual_alpha (d : WeightPairingDatum ι) (j k : ι) :
    d.pairing (d.omegaDual j) (alpha k) = if j = k then 1 else 0 := by
  rw [pairing_alpha, mulVec_omegaDual]
  simp only [alpha]
  by_cases h : k = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem mulVec_rhoDual_eq_one (d : WeightPairingDatum ι) :
    d.G *ᵥ d.rhoDual = 1 := by
  funext i
  simp only [rhoDual]
  have hmul : d.G *ᵥ ∑ j ∈ (Finset.univ : Finset ι), d.omegaDual j =
      ∑ j ∈ (Finset.univ : Finset ι), d.G *ᵥ d.omegaDual j :=
    Matrix.mulVec_sum _ _ _
  rw [hmul]
  have hpush : (∑ j ∈ (Finset.univ : Finset ι), d.G *ᵥ d.omegaDual j) =
      fun i => ∑ j ∈ (Finset.univ : Finset ι), (d.G *ᵥ d.omegaDual j) i := by
    funext i
    exact Finset.sum_apply i _ _
  rw [hpush]
  simp_rw [mulVec_omegaDual]
  have hsingle : ∑ j ∈ (Finset.univ : Finset ι), alpha j i = alpha i i :=
    Finset.sum_eq_single i (fun j _ hj => by simp [alpha, Ne.symm hj])
      (fun h => absurd (Finset.mem_univ i) h)
  rw [hsingle]
  simp [alpha]

theorem pairing_rhoDual_alpha (d : WeightPairingDatum ι) (k : ι) :
    d.pairing d.rhoDual (alpha k) = 1 := by
  rw [pairing_alpha, mulVec_rhoDual_eq_one]
  simp

def weightOfCoeffs (d : WeightPairingDatum ι) (m : ι → ℚ) : ι → ℚ :=
  ∑ j ∈ (Finset.univ : Finset ι), m j • d.omegaDual j

theorem pairing_weightOfCoeffs_alpha (d : WeightPairingDatum ι) (m : ι → ℚ) (k : ι) :
    d.pairing (d.weightOfCoeffs m) (alpha k) = m k := by
  simp only [weightOfCoeffs]
  rw [pairing_sum]
  have hterm : ∀ j : ι, d.pairing (m j • d.omegaDual j) (alpha k)
      = m j * (if j = k then 1 else 0) := by
    intro j
    rw [pairing_smul, pairing_omegaDual_alpha]
  simp_rw [hterm]
  rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik])
    (fun h => absurd (Finset.mem_univ k) h)]
  simp

def IsDominant (d : WeightPairingDatum ι) (w : ι → ℚ) : Prop :=
  ∀ k, 0 ≤ d.pairing w (alpha k)

theorem dominant_weightOfCoeffs_iff (d : WeightPairingDatum ι) (m : ι → ℚ) :
    d.IsDominant (d.weightOfCoeffs m) ↔ ∀ j, 0 ≤ m j := by
  constructor
  · intro h j
    have hj := h j
    rw [pairing_weightOfCoeffs_alpha] at hj
    exact hj
  · intro h k
    rw [pairing_weightOfCoeffs_alpha]
    exact h k

def coneWeight (n : ι → ℕ) : ι → ℚ := fun k => (n k : ℚ)

theorem pairing_twiceRhoDual_coneWeight (d : WeightPairingDatum ι) (n : ι → ℕ) :
    d.pairing (2 • d.rhoDual) (coneWeight n) = 2 * ∑ j, (n j : ℚ) := by
  have h1 : d.G *ᵥ (2 • d.rhoDual) = fun _ => (2 : ℚ) := by
    rw [Matrix.mulVec_smul, mulVec_rhoDual_eq_one]
    funext i
    simp
  simp only [pairing, coneWeight, h1]
  rw [← Finset.sum_mul, mul_comm]

noncomputable instance bounded_height_fintype (N : ℕ) :
    Fintype {n : ι → ℕ // (∑ j, n j) ≤ N} := by
  have hsub : ({n : ι → ℕ | ∑ j, n j ≤ N} : Set (ι → ℕ)) ⊆
      {n : ι → ℕ | ∀ j, n j ≤ N} := by
    intro n hn j
    calc n j ≤ ∑ k, n k :=
        Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ N := hn
  have hbound : ({n : ι → ℕ | ∀ j, n j ≤ N} : Set (ι → ℕ)).Finite := by
    have hpi : ({n : ι → ℕ | ∀ j, n j ≤ N} : Set (ι → ℕ)) =
        Set.pi (Set.univ : Set ι) (fun _ : ι => Set.Iic N) := by
      ext n
      constructor
      · intro h
        rw [Set.mem_pi]
        intro j _
        rw [Set.mem_Iic]
        exact h j
      · intro h
        rw [Set.mem_pi] at h
        intro j
        have hj := h j (Set.mem_univ j)
        rw [Set.mem_Iic] at hj
        exact hj
    rw [hpi]
    exact Set.Finite.pi (fun _ => Set.finite_Iic N)
  exact (hbound.subset hsub).fintype

end WeightPairingDatum

def a2Cartan : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -1, 2]

def a2CartanInv : Matrix (Fin 2) (Fin 2) ℚ := !![2 / 3, 1 / 3; 1 / 3, 2 / 3]

def a2WeightPairingDatum : WeightPairingDatum (Fin 2) :=
  { G := a2Cartan, G_inv := a2CartanInv,
    mul_inv_left := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [a2Cartan, a2CartanInv, Matrix.mul_apply, Fin.sum_univ_two] }

theorem a2_omegaDual_zero : a2WeightPairingDatum.omegaDual 0 = ![2 / 3, 1 / 3] := by
  have halpha : WeightPairingDatum.alpha (0 : Fin 2) = ![1, 0] := by
    ext i
    fin_cases i <;> simp [WeightPairingDatum.alpha]
  simp only [WeightPairingDatum.omegaDual, a2WeightPairingDatum, halpha]
  ext i
  fin_cases i <;> simp [a2CartanInv, Matrix.mulVec]

theorem a2_omegaDual_one : a2WeightPairingDatum.omegaDual 1 = ![1 / 3, 2 / 3] := by
  have halpha : WeightPairingDatum.alpha (1 : Fin 2) = ![0, 1] := by
    ext i
    fin_cases i <;> simp [WeightPairingDatum.alpha]
  simp only [WeightPairingDatum.omegaDual, a2WeightPairingDatum, halpha]
  ext i
  fin_cases i <;> simp [a2CartanInv, Matrix.mulVec]

theorem a2_rhoDual : a2WeightPairingDatum.rhoDual = ![1, 1] := by
  simp only [WeightPairingDatum.rhoDual, Fin.sum_univ_two, a2_omegaDual_zero, a2_omegaDual_one]
  ext i
  fin_cases i <;> norm_num

def d4Cartan : Matrix (Fin 4) (Fin 4) ℚ :=
  !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2]

def d4RhoDual : Fin 4 → ℚ := ![3, 5, 3, 3]

theorem d4_cartan_mulVec_rhoDual_eq_one (k : Fin 4) : (d4Cartan *ᵥ d4RhoDual) k = 1 := by
  fin_cases k <;> simp [d4Cartan, d4RhoDual, Matrix.mulVec] <;> norm_num

def e6Cartan : Matrix (Fin 6) (Fin 6) ℚ :=
  !![2, 0, -1, 0, 0, 0;
     0, 2, 0, -1, 0, 0;
     -1, 0, 2, -1, 0, 0;
     0, -1, -1, 2, -1, 0;
     0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, -1, 2]

def e6RhoDual : Fin 6 → ℚ := ![8, 11, 15, 21, 15, 8]

theorem e6_cartan_mulVec_rhoDual_eq_one (k : Fin 6) : (e6Cartan *ᵥ e6RhoDual) k = 1 := by
  fin_cases k <;> simp [e6Cartan, e6RhoDual, Matrix.mulVec] <;> norm_num

end Liuxiv.DominantWeightPairing