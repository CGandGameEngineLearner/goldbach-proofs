import Conjectures.EdgePublic.FerroFixedLengthConcentration.Proxy
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Replace

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical
variable {l D : ℕ} {β δ : ℝ}

lemma errors (hb : 0 < β) (hs : dt β D ≤ 1) (t : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (P : FixedClock.Path l D → ℝ) (hp : SafeTilt δ P) (k : ℕ) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) :
    expect D β t (fun p _ => P p * (score k a (net p) - score k a (sorted (mask p)))) ≤
      2*(k:ℝ) * (Fintype.card (Slot l D) * (1000000 * (dt β D)^2 * fee β t P)) := by
  let G (z : Slot l D) (p : FixedClock.Path l D) (_u : Spins l D) := P p * bad z.2 (p z.1)
  have h : (∑ z, expect D β t (G z)) ≤
      Fintype.card (Slot l D) * (1000000 * (dt β D)^2 * fee β t P) := by
    simpa only [G,fee,expect,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun z _ => bad_read hb hs t hd hd' P hp z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← exp_sum,← exp_mul]
  refine sum_le_sum fun p _ => sum_le_sum fun u _ => ?_
  by_cases h0 : law β p = 0
  · simp only [joint,h0,zero_mul,le_refl]
  have hker (i : T D) : 0 < ker l (dt β D) (p i) := by
    refine lt_of_le_of_ne (ker_nonneg (gap_nn hb D) _) ?_
    exact fun H => h0 (prod_eq_zero (mem_univ i) H.symm)
  refine mul_le_mul_of_nonneg_left ?_ (joint_pos' hb p u)
  simp only [G,← Finset.mul_sum]
  rw [mul_left_comm (2*(k:ℝ))]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (score_bad k a ha p hker)) (hp.1 p)

lemma sum_estimate (k : ℕ) (s R : ℝ) (hr : 0 ≤ R) (hd : 0 ≤ δ) :
    2*(k:ℝ) * (Fintype.card (Slot l D) * (1000000 * s^2 * R)) +
      Fintype.card (Slot l D) * (100*((k:ℝ)+1) * (1000000*(s^2+δ) * R)) ≤
      price k D * (s^2+δ) * V l * R := by
  have he : (Fintype.card (Slot l D) : ℝ) = ((D:ℝ)+1) * (V l : ℝ) * 3 := by
    simp only [Slot,E,T,Fintype.card_prod,Fintype.card_fin,volume_card]
    push_cast
    ring
  rw [he,price]
  have hh : 0 ≤ (D:ℝ)+1 := by positivity
  have hf : 0 ≤ (V l:ℝ) := by positivity
  have hz : 0 ≤ 1000000000*((k:ℝ)+1) * (s^2+δ) -
      (2*k*3*(1000000*s^2) + 3*(100*((k:ℝ)+1)*(1000000*(s^2+δ)))) := by
    nlinarith only [sq_nonneg s, hd,mul_nonneg (Nat.cast_nonneg k) hd,
      mul_nonneg (Nat.cast_nonneg k) (sq_nonneg s)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hz hh) hf) hr]

end FTOD.FLC
