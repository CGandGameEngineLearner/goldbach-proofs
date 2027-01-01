import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarSheet

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

variable {Ω J I : Type} [Fintype Ω] [Fintype J] [Fintype I] {s : ℂ} {κ ε d p : ℝ}
  {w : Ω → ℝ} {y : Ω → J → I → Bool} {χ : Ω → J → ℝ}

structure Bound (w : Ω → ℝ) (y : Ω → J → I → Bool) (s : ℂ)
    (κ ε d p : ℝ) : Prop where
  angle : Angle I s κ
  hw : ∀ u, 0 ≤ w u
  hs : ∑ u, w u = 1
  he : 0 < ε
  hd : 0 < d
  hp : 0 < p
  hp' : goodRate I p d
  prev : Strict w y ε d

def fee (I : Type) [Fintype I] (J : Type) [Fintype J] (ε p : ℝ) :=
  ε * (4*tall I*p) * (Fintype.card J:ℝ)

lemma Bound.lower (h : Bound w y s κ ε d p) (b : J → ℂ) (hb : ∀ j, ‖b j‖ ≤ 2) :
    ∑ u, w u * Real.exp (p * ∑ j, (lowerQ w y s u j * b j).re) ≤
      Real.exp (fee I J ε p) := by
  let C (j : J) (A : Finset I) := ((avQ w y s j)⁻¹ * s^A.card * b j).re
  have hC (j : J) (A : Finset I) : |C j A| ≤ 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    refine (mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) h.angle.small)).trans
      (h.angle.inv h.hw h.hs y j)) (hb j) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hm (u : Ω) (j : J) : (lowerQ w y s u j * b j).re =
      ∑ A, C j A * under w y u j A := by
    rw [lowerQ,sum_mul,Complex.re_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_right_comm _ _ (b j),Complex.mul_re]
    simp [C]
  simp_rw [hm]
  exact changes h.hw h.hs h.he h.hd h.hp h.hp' h.prev C hC

def pairs (w : Ω → ℝ) (f : Ω → Ω → ℝ) := ∑ u, ∑ v, w u*w v*f u v

lemma pairs_le (hw : ∀ u, 0 ≤ w u) {f g : Ω → Ω → ℝ} (h : ∀ u v, f u v ≤ g u v) :
    pairs w f ≤ pairs w g :=
  sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h u v) (mul_nonneg (hw u) (hw v))

lemma Bound.crossed (h : Bound w y s κ ε d p) {b : Ω → J → ℂ} (hb : ∀ v j, ‖b v j‖ ≤ 2)
    {c : J → ℂ} (hc : ∀ j, ‖c j‖ ≤ 2) :
    pairs w (fun u v => Real.exp (p * ∑ j,
      ((lowerQ w y s u j * b v j).re + (lowerQ w y s v j * c j).re))) ≤
      Real.exp (2 * fee I J ε p) := by
  unfold pairs
  rw [sum_comm,two_mul,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.lower c hc) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [sum_add_distrib,mul_add,Real.exp_add]
  simp_rw [mul_mul_mul_comm (w _) (w v) (Real.exp _) (Real.exp _), ← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.lower (b v) (hb v))
    (mul_nonneg (h.hw _) (Real.exp_pos _).le)

def CrossLaw (w : Ω → ℝ) (A : Ω → J → Cell) (p B : ℝ) : Prop :=
  pairs w (fun u v => Real.exp (p*∑ j, cross (A u j) (A v j).flip)) ≤ Real.exp B ∧
  pairs w (fun u v => Real.exp (-(p*∑ j, cross (A u j) (A v j)))) ≤ Real.exp B

lemma Bound.cost (h : Bound w y s κ ε d p) {c : J → ℝ} (hc : ∀ j, |c j| ≤ 1)
    (hχ : ∀ u j, |χ u j| ≤ 1) :
    CrossLaw w (tile w y χ c s) p (2 * fee I J ε p) := by
  let A := tile w y χ c s
  have hn (v : Ω) (j : J) : ‖(A v j).y‖ ≤ 2 :=
    (h.angle.tile_ok h.hw h.hs y hχ hc v j).norm h.angle.bound
  constructor
  · have ht := h.crossed (b:=fun v j => conj (A v j).y)
      (fun v j => (RCLike.norm_conj _).le.trans (hn v j))
      (c:=fun _ => 1) (by simp)
    simpa only [cross,A,tile,Cell.flip,Complex.add_re,Complex.conj_re,mul_one] using ht
  · have ht := h.crossed (b:=fun v j => -(A v j).y)
      (fun v j => (norm_neg _).le.trans (hn v j)) (c:=fun _ => -1) (by simp)
    simpa only [cross,A,tile,Complex.add_re,mul_neg,Complex.neg_re,mul_one,
      ← neg_add, sum_neg_distrib] using ht

end FTOD.HalfPulse.Scalar
