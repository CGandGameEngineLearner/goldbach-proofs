
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.Block
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Alternating anti-diagonals in the tensor of two unramified chains. -/


noncomputable section
namespace LFInfra.HerbrandWD
namespace WD
open Module Polynomial

variable {K : Type*} [Field K] {m n : ℕ}

abbrev Kernel (K : Type*) [Field K] (m n : ℕ) := LinearMap.ker (N K m n)

theorem recurrence (x : Kernel K m n) (i j : ℕ) :
    coeff x.val (i+1) j = -coeff x.val i (j+1) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← coeff_N, show N K m n x.val = 0 from x.property, coeff_zero]

theorem alternating (x : Kernel K m n) (i j : ℕ) :
    coeff x.val i j = (-1 : K) ^ i * coeff x.val 0 (i+j) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [recurrence, ih, show i + (j + 1) = i.succ + j by omega, pow_succ]
    ring

theorem first_row_out (x : Kernel K m n) {r : ℕ} (h : min m n ≤ r) :
    coeff x.val 0 r = 0 := by
  by_cases hr : n ≤ r
  · exact outside _ (.inr hr)
  have hm : m ≤ r := by omega
  have e := alternating x m (r-m)
  rw [outside _ (.inl le_rfl), Nat.add_sub_of_le hm] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by simp)

def synth (z : Fin (min m n) → K) : Space K m n :=
  (grid K m n).symm fun j i => (-1 : K) ^ i.val * pad z (i.val + j.val)

theorem synth_coeff (z : Fin (min m n) → K) (i j : ℕ) :
    coeff (synth z) i j = (-1 : K) ^ i * pad z (i+j) := by
  by_cases h : i < m ∧ j < n
  · simp only [coeff, synth, LinearEquiv.apply_symm_apply, pad, dite_eq_left h.1,
      dite_eq_left h.2]
  rw [outside _ (by omega), pad_out _ (by omega), mul_zero]

theorem synth_mem (z : Fin (min m n) → K) : synth z ∈ Kernel K m n := by
  apply LinearMap.mem_ker.mpr
  apply coeff_ext
  intro i j
  rw [coeff_N, synth_coeff, synth_coeff, show i + 1 + j = i + (j+1) by omega, pow_succ,
    coeff_zero]
  ring

/-- Free coordinates on the first row. The equation in the first forbidden
row forces all coordinates beyond the shorter chain to vanish. -/
def kernelEquiv (K : Type*) [Field K] (m n : ℕ) :
    (Fin (min m n) → K) ≃ₗ[K] Kernel K m n where
  toFun z := ⟨synth z, synth_mem z⟩
  invFun x r := coeff x.val 0 r
  left_inv z := by
    funext r
    simp [synth_coeff]
  right_inv x := by
    apply Subtype.ext
    apply coeff_ext
    intro i j
    change coeff (synth (fun r : Fin (min m n) => coeff x.val 0 r)) i j = _
    rw [synth_coeff, alternating x i j]
    unfold pad
    split
    · rfl
    · rw [first_row_out x (by omega)]
  map_add' z w := by
    apply Subtype.ext
    apply coeff_ext
    intro i j
    change coeff (synth (z + w)) i j = coeff (synth z + synth w) i j
    rw [coeff_add, synth_coeff, synth_coeff, synth_coeff]
    unfold pad
    split <;> simp [mul_add]
  map_smul' d z := by
    apply Subtype.ext
    apply coeff_ext
    intro i j
    change coeff (synth (d • z)) i j = coeff (d • synth z) i j
    rw [coeff_smul, synth_coeff, synth_coeff]
    unfold pad
    split <;> simp [mul_left_comm]

theorem kernel_dim (K : Type*) [Field K] (m n : ℕ) :
    finrank K (Kernel K m n) = min m n := by
  rw [← (kernelEquiv K m n).finrank_eq, finrank_pi, Fintype.card_fin]

def antiBasis (K : Type*) [Field K] (m n : ℕ) : Basis (Fin (min m n)) K (Kernel K m n) :=
  (Pi.basisFun K _).map (kernelEquiv K m n)

theorem antiBasis_coeff (K : Type*) [Field K] (r : Fin (min m n)) (i j : ℕ) :
    coeff (antiBasis K m n r).val i j = if i+j = r.val then (-1 : K)^i else 0 := by
  rw [antiBasis, Basis.map_apply, Pi.basisFun_apply]
  change coeff (synth (Pi.single r (1 : K))) i j = _
  rw [synth_coeff, pad]
  split
  · simp [Pi.single_apply, Fin.ext_iff]
  · rw [ite_eq_right (by omega), mul_zero]

theorem stable (a b c : Kˣ) (x : Space K m n) (hx : x ∈ Kernel K m n) :
    Phi m n a b c x ∈ Kernel K m n := by
  rw [LinearMap.mem_ker, monodromy, LinearMap.mem_ker.mp hx, map_zero, smul_zero]

def onKernel (m n : ℕ) (a b c : Kˣ) : Module.End K (Kernel K m n) :=
  (Phi m n a b c).restrict (stable a b c)

theorem antiBasis_eigen (a b c : Kˣ) (r : Fin (min m n)) :
    onKernel m n a b c (antiBasis K m n r) =
      ((a : K) * b * (c : K)^r.val) • antiBasis K m n r := by
  apply Subtype.ext
  apply coeff_ext
  intro i j
  change coeff (Phi m n a b c (antiBasis K m n r).val) i j =
    coeff (_ • (antiBasis K m n r).val) i j
  rw [coeff_Phi, coeff_smul, antiBasis_coeff]
  split
  · next h => rw [h]
  · simp

/-- The basis-independent inverse factor, with X the local variable T. -/
def inverseL (m n : ℕ) (a b c : Kˣ) : K[X] :=
  letI := Module.Free.of_basis (antiBasis K m n)
  (LinearMap.charpoly (M := Kernel K m n) (onKernel m n a b c)).reverse

theorem inverseL_eq_det (a b c : Kˣ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Basis ι K (Kernel K m n)) :
    inverseL m n a b c =
      (1 - (X : K[X]) • (LinearMap.toMatrix B B (onKernel m n a b c)).map C).det := by
  let := Module.Free.of_basis (antiBasis K m n)
  rw [inverseL, ← LinearMap.charpoly_toMatrix _ B, Matrix.reverse_charpoly]
  rfl

theorem inverseL_formula (m n : ℕ) (a b c : Kˣ) :
    inverseL m n a b c =
      ∏ r ∈ Finset.range (min m n), (1 - C ((a : K) * b * (c : K)^r) * X) := by
  let B := antiBasis K m n
  let w : Fin (min m n) → K := fun i => (a : K) * b * (c : K)^i.val
  have h : 1 - (X : K[X]) • (LinearMap.toMatrix B B (onKernel m n a b c)).map C =
      Matrix.diagonal (fun i => 1 - C (w i) * X) := by
    ext i j : 1
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      LinearMap.toMatrix_apply, B, antiBasis_eigen, map_smul, Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      simp [w, mul_comm]
    · simp [hij, Ne.symm hij]
  rw [inverseL_eq_det _ _ _ B, h, Matrix.det_diagonal]
  exact Fin.prod_univ_eq_prod_range (fun r => 1 - C ((a : K) * b * (c : K)^r) * X) _

end WD
end LFInfra.HerbrandWD
