import Conjectures.LanglandsBridges.Assembly.CompactChamber

namespace LiuEisenstein
open Finset
variable {r n : ℕ}

/-- Individual one-sided bounds and a lower bound for the total already control
all coordinates. Opposite pairs of extra central characters may be included;
their sum cancels in the direction but not in the length bound. -/
theorem lengthFromTotal (W : Matrix (Fin r) (Fin n) ℝ) (D : Matrix (Fin n) (Fin r) ℝ)
    (left : D * W = 1) (z : Fin n → ℝ) (v : Fin r → ℝ)
    (eval : ∀ j, v j = ∑ i, W j i * z i)
    (H A : ℝ) (hH : 0 ≤ H) (hA : 0 ≤ A) (hi : ∀ j, v j ≤ A)
    (lo : -(∑ j, v j) ≤ H + A) :
    let L := ∑ i, ∑ j, |D i j|
    (∑ i, |z i|) ≤ L * ((r + 1 : ℝ) * A) + L * H ∧
    (∑ i, (-(∑ j, W j i)) * z i) = -(∑ j, v j) := by
  intro L
  have nonneg (j) : 0 ≤ A - v j := sub_nonneg.mpr (hi j)
  have one (j) : A - v j ≤ (r : ℝ) * A - ∑ k, v k := by
    have h := single_le_sum (f := fun k => A - v k) (fun k _ => nonneg k) (mem_univ j)
    simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  constructor
  · have h := fh_real (d := 1) W D left z v eval H (((r : ℝ)+1)*A)
      (fun j => by nlinarith [hi j, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hA])
      (fun j => by push_cast; nlinarith [one j]) hH
    simpa only [Nat.cast_one,mul_one] using h
  · simp only [neg_mul, sum_mul, sum_neg_distrib]
    rw [sum_comm]
    exact congrArg Neg.neg (sum_congr rfl fun j _ => (eval j).symm)

/-- A single nonzero value on the degree lattice witnesses nonvanishing of
the *same* direction that later enters the tube estimate. -/
theorem directionFromValue (W : Matrix (Fin r) (Fin n) ℝ) (z : Fin n → ℝ)
    (witness : (∑ j, ∑ i, W j i * z i) ≠ 0) :
    ∃ i, -(∑ j, W j i) ≠ 0 := by
  by_contra! h
  apply witness
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← sum_mul, neg_eq_zero.mp (h i), zero_mul]

#print axioms lengthFromTotal
#print axioms directionFromValue
end LiuEisenstein
