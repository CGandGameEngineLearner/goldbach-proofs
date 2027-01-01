import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorLaw
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadBase

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical
variable {l D : ℕ} {s q t β : ℝ}

def expect (D : ℕ) (β t : ℝ) (f : FixedClock.Path l D → Spins l D → ℝ) :=
  ∑ p, ∑ u, joint β t p u * f p u

lemma expect_sub (β t : ℝ) (f g : FixedClock.Path l D → Spins l D → ℝ) :
    expect D β t f - expect D β t g = expect D β t (fun p u => f p u - g p u) := by
  simp only [expect,mul_sub,sum_sub_distrib]

lemma expect_plain (β t : ℝ) (f : FixedClock.Path l D → ℝ) :
    expect D β t (fun p _ => f p) = ∑ p, law β p * weight t (net p) * f p := by
  simp only [expect,joint,← sum_mul,← Finset.mul_sum,sum_dye]


lemma gap_nn (hb : 0 < β) (D : ℕ) : 0 ≤ dt β D := by unfold dt; positivity

lemma path_nn (hb : 0 < β) (p : FixedClock.Path l D) : 0 ≤ law β p :=
  prod_nonneg fun _ _ => ker_nonneg (gap_nn hb _) _

lemma joint_pos' (hb : 0 < β) (p : FixedClock.Path l D) (u : Spins l D) : 0 ≤ joint β t p u :=
  mul_nonneg (path_nn hb p) (by unfold dye; split <;> positivity)

lemma exp_mono (hb : 0 < β) {f g : FixedClock.Path l D → Spins l D → ℝ}
    (h : ∀ p u, f p u ≤ g p u) : expect D β t f ≤ expect D β t g :=
  sum_le_sum fun p _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h p u) (joint_pos' hb p u)

lemma exp_mul (c : ℝ) (β t : ℝ) (f : FixedClock.Path l D → Spins l D → ℝ) :
    expect D β t (fun p u => c*f p u) = c * expect D β t f := by
  simp only [expect,Finset.mul_sum,mul_left_comm c]


lemma exp_const (β t c : ℝ) :
    expect (l:=l) D β t (fun _ _ => c) = c * part l β t := by
  rw [expect_plain,← sum_mul]
  unfold part
  rw [sum_law,mul_comm]

lemma exp_sum {I : Type} [Fintype I] (β t : ℝ) (g : I → FixedClock.Path l D → Spins l D → ℝ) :
    expect D β t (fun p u => ∑ i, g i p u) = ∑ i, expect D β t (g i) := by
  simp only [expect,Finset.mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i p => ∑ u, joint β t p u * g i p u)]
  exact sum_congr rfl fun _ _ => sum_comm

def tilt (k : ℕ) (a : X l → ℝ) (q : ℝ) (p : FixedClock.Path l D) :=
  Real.exp (q * score k a (net p))

def fee (β t : ℝ) (P : FixedClock.Path l D → ℝ) := expect D β t (fun p _ => P p)

lemma pay_nn (hb : 0 < β) (t : ℝ) {P : FixedClock.Path l D → ℝ} (hp : ∀ p, 0 ≤ P p) :
    0 ≤ fee β t P :=
  sum_nonneg fun p _ => sum_nonneg fun u _ => mul_nonneg (joint_pos' hb p u) (hp p)

lemma tilt_size (k : ℕ) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (hq : 0 < q)
    (p : FixedClock.Path l D) :
    Real.exp (-(q*V l)) ≤ tilt k a q p ∧ tilt k a q p ≤ Real.exp (q*V l) := by
  have h : |score k a (net p)| ≤ V l := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h (x : X l) : |a x * long k (net p) x| ≤ 1 := by
      unfold long
      split <;> simp [ha x]
    simpa only [sum_const,card_univ,volume_card,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=univ) fun x _ => h x
  rw [tilt,Real.exp_le_exp,Real.exp_le_exp,← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left (abs_le.mp h).1 hq.le,
    mul_le_mul_of_nonneg_left (abs_le.mp h).2 hq.le⟩

lemma exp_delta {X Y L : ℝ} (h : |X-Y| ≤ L) (hL : L ≤ 1) :
    |Real.exp X - Real.exp Y| ≤ 3*L * Real.exp Y := by
  have hp := (abs_nonneg _).trans h
  have hpos := Real.exp_pos (X-Y)
  have hu : Real.exp (X-Y) ≤ 3 :=
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (h.trans hL))).trans (by linarith [Real.exp_one_lt_d9])
  have h1 := Real.add_one_le_exp (X-Y)
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(X-Y))) hpos.le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h2
  rw [show Real.exp X = Real.exp (X-Y) * Real.exp Y by rw [← Real.exp_add,sub_add_cancel],
    ← sub_one_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (Real.exp_pos _).le
  · linarith only [h1,(abs_le.mp h).1,hp]
  · nlinarith only [h2,mul_le_mul_of_nonneg_right (abs_le.mp h).2 hpos.le,
      mul_le_mul_of_nonneg_left hu hp]

end FTOD.FLC
