import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.DiagFlat

noncomputable section

namespace WattDS

open Finset Erdos287.MaassPoincare
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

/-- Reindex the positive multiples of the level by their quotients. The zero
index contributes zero, and all omitted positive moduli have zero weight. -/
theorem finite_diagonal_eq {N : ℕ} (hN : 0 < N) (n : ℕ) (S : Finset (Modulus N))
    (φ : ℝ → ℂ) (hS : ∀ q : Modulus N, q ∉ S →
      φ (4 * Real.pi * Real.sqrt ((n : ℝ) * n) / q.val) = 0) :
    (∑ q ∈ S, conj (Erdos287.Kloosterman.sum q.val ((n : ℤ) : ZMod q.val)
      ((n : ℤ) : ZMod q.val)) *
      ((1 / (q.val : ℝ) : ℝ) • φ (4 * Real.pi * Real.sqrt ((n : ℝ) * n) / q.val))) =
    geom 1 N 1 φ n n := by
  let idx : Modulus N → ℕ := fun q => q.val / N
  have hidx (q : Modulus N) : N * idx q = q.val := Nat.mul_div_cancel' q.property.2
  have hinj : Set.InjOn idx ↑S := by
    intro p _ q _ he
    exact Subtype.ext ((hidx p).symm.trans ((congrArg (N * ·) he).trans (hidx q)))
  have hz (c : ℕ) (hc : c ∉ S.image idx) : geomTerm 1 N c 1 φ n n = 0 := by
    by_cases h : N * c = 0
    · rw [geomTerm, dite_eq_right (fun ht => ht.2 h)]
    let q : Modulus N := ⟨N * c, Nat.pos_of_ne_zero h, dvd_mul_right _ _⟩
    let _ : NeZero q.val := ⟨h⟩
    have hq : q ∉ S := fun hq => hc (mem_image.mpr ⟨q, hq, Nat.mul_div_cancel_left c hN⟩)
    rw [geomTerm_diagonal (show N * c = q.val from rfl), hS q hq, zero_mul, zero_div]
  rw [geom, tsum_eq_sum (s := S.image idx) hz, sum_image hinj]
  refine sum_congr rfl fun q _ => ?_
  have hk : Erdos287.Kloosterman.sum q.val n n =
      Goldbach.Dyadic2k.HighModulus.kloostermanSum q.val n n := rfl
  rw [geomTerm_diagonal (hidx q)]
  simp only [Int.cast_natCast, hk, r7_kl_real, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one]
  ring

end WattDS
