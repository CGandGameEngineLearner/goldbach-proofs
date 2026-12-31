import Conjectures.TriangleLogSaving.Eg05.GateTransfer

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L K : ℕ} [NeZero L] {B : Oct Segment} {J T U : Finset ℕ}
  {o : Seat} {a : Core} {c C G Z H : ℝ} {f : Mark}

def majorCost (C G Z : ℝ) := G^2 * (9*(singularConstant C*Z^2+1))
def stackCost (C G Z : ℝ) :=
  (1+(100000000:ℝ)^2)*majorCost C G 1 + majorCost C G Z +
    (1+(100000000:ℝ)^2)*36

lemma stackCost_pos (C G Z : ℝ) : 0 < stackCost C G Z := by
  unfold stackCost majorCost singularConstant
  positivity

structure MomentBudget (M W K : ℕ) (J T U : Finset ℕ) (C G Z : ℝ) : Prop where
  mods : Moduli J K W
  amp : AmpBudget C
  count : (J.card:ℝ)*height M ≤ G*K
  low : height M^2 * (rho T*rho U) ≤ Z

lemma Shape.projection_le (h : Shape B M W A F D E) (r : Level M P W)
    (l : Room M L) (m : Moduli J K W) (b : AmpBudget C)
    (hG : (J.card:ℝ)*height M ≤ G*K)
    (hc : 0 ≤ c) (hf : Controlled B M W P L J f c)
    (hh : 0 ≤ H) (hm : H ≤ height M^2) (hz : H*c ≤ Z) :
    height M^2 * (H^2 * power B.box J (mainTones M W L) f) ≤
      majorCost C G Z * volume A F D E^2 := by
  have hp := m.positive
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ)^2)
  have he := mul_le_mul_of_nonneg_left (h.projection r l b m hc hf hh hm) (sq_nonneg (height M))
  have h1 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pos_height M).le) hG 2
  have h2 := pow_le_pow_left₀ (mul_nonneg hh hc) hz 2
  have h3 : 0 ≤ singularConstant C := by unfold singularConstant; positivity
  have h4 := mul_le_mul h1 (add_le_add (mul_le_mul_of_nonneg_left h2 h3)
    (le_refl (1:ℝ))) (by positivity) (by positivity)
  apply le_trans (le_of_eq (by ring)) (he.trans ?_)
  unfold majorCost
  convert mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 9*volume A F D E^2) using 1 <;> ring

lemma small_diagonal {V : ℝ} (loss : (M:ℝ)^8*height M^20 ≤ K*V^2) (hk : 0 < K) :
    height M^2 * (((100000000:ℝ)^2+height M^4)*(36*(M:ℝ)^8*height M^14/K)) ≤
      (1+(100000000:ℝ)^2)*36*V^2 := by
  have hh : (100000000:ℝ)^2+height M^4 ≤ (1+(100000000:ℝ)^2)*height M^4 := by
    nlinarith only [one_le_pow₀ (one_height M) (n:=4)]
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ 36*(M:ℝ)^8*height M^14/K)) (sq_nonneg (height M))
  apply he.trans
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left loss
    (by norm_num : 0 ≤ (1+(100000000:ℝ)^2)*36) using 1 <;> ring

theorem Shape.second (h : Shape B M W A F D E) (r : Level M P W)
    (l : Room M L) (b : MomentBudget M W K J T U C G Z)
    (hr : Ready B.box M W) (hs : Ready (o.turn B.box) M W)
    (s : Sieve T P) (g : Sieve U P)
    (loss : (M:ℝ)^8*height M^20 ≤ K * volume A F D E^2) :
    height M^4 * stack B.box J L (o.mark T U) plain ≤
      stackCost C G Z * volume A F D E^2 := by
  have h1 := h.projection_le r l b.mods b.amp b.count zero_le_one (h.basic_control r b.mods)
    zero_le_one (one_le_pow₀ (one_height M)) (mul_one (1:ℝ)).le
  rw [one_pow,one_mul] at h1
  have h2 := h.projection_le r l b.mods b.amp b.count
    (mul_nonneg (rho_nonneg T) (rho_nonneg U)) (h.mark_control r hs s g b.mods)
    (sq_nonneg _) le_rfl b.low
  rw [← pow_mul,show 2*2 = 4 by decide] at h2
  have h3 := small_diagonal loss b.mods.positive
  have h4 := hr.overlap r.toScale l b.mods (Seat.mark_bounded s g r hs J)
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (height M))
  have h6 := mul_le_mul_of_nonneg_left h1 (by norm_num : 0 ≤ 1 + (100000000:ℝ)^2)
  unfold stackCost
  linarith only [h2,h3,h5,h6]

end EG05
end
