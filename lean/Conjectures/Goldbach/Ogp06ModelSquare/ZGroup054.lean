import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup053
import Conjectures.Goldbach.Anon03Single.AsIBigCS

-- BilinearCost
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open ASingle.TI (bil endpt Lg)
open private ASingle.TI.bil_rows ASingle.TI.energy ASingle.TI.weighted from Conjectures.Goldbach.Anon03Single.AsIBigCS

def total (H R w : ℕ) (C : ℝ) (P : Finset ℕ) :=
  (P.card:ℝ)^2 * edgeErr H R C + gain H C * (reserve H P / w)

lemma Data.mixed (h : Data R w C l P S T W V)
    (hr : R ≤ H) (hH : 0 < H) (hs : P ⊆ Ioc w H) (hy : Y ≤ H) :
    ∑ p ∈ P, ∑ q ∈ P, |∑ t ∈ Icc 1 (duration Y p q),
      (t:ℝ) * rows S T W V l p t * rows S T W V l q t| ≤ total H R w C P := by
  refine (sum_le_sum fun p hp => sum_le_sum fun q hq => h.one hp hq hr hH hs hy).trans ?_
  simp_rw [sum_add_distrib,← mul_sum]
  unfold total
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (sum_deficit h.cut hH hs)
    (by unfold gain;positivity))
  simp only [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma bil_cs (P : Finset ℕ) (Y : ℕ) (K : ℕ → ℕ → ℝ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖bil (Y+1) 0 P f g K‖^2 ≤ Lg (Y+1) *
      ∑ p ∈ P, ∑ q ∈ P, |∑ t ∈ Icc 1 (duration Y p q), (t:ℝ) * K p t * K q t| := by
  rw [ASingle.TI.bil_rows]
  refine (ASingle.TI.weighted (Nat.succ_pos Y) _ _ hg).trans ?_
  have hz : 0 ≤ Lg (Y+1) := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Nat.succ_pos Y))
  apply mul_le_mul_of_nonneg_left _ hz
  simpa only [endpt,Nat.add_sub_cancel,Nat.sub_zero,duration] using
    ASingle.TI.energy (Y+1) 0 P f hf K

lemma Data.bil (h : Data R w C l P S T W V)
    (hr : R ≤ H) (hH : 0 < H) (hs : P ⊆ Ioc w H) (hy : Y ≤ H)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖ASingle.TI.bil (Y+1) 0 P f g (rows S T W V l)‖^2 ≤
      Lg (Y+1) * total H R w C P := by
  have hz : 0 ≤ Lg (Y+1) := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Nat.succ_pos Y))
  exact (bil_cs P Y _ hf hg).trans (mul_le_mul_of_nonneg_left (h.mixed hr hH hs hy) hz)
end Center

end DM
end
