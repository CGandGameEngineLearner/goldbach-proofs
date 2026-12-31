import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Lower

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


def rev (n : ℕ) (f : ℤ → ℝ) := ∑ d ∈ W n, f d * f (-d)

private theorem symmSq (n : ℕ) (X Y : Finset ℕ) :
    cost n (gain X Y) + rev n (gain X Y) =
      2 * ∑ d ∈ W n, (cross X X d - cross Y Y d)^2 := by
  let f := gain X Y
  have hw : ∑ d ∈ W n, (f (-d))^2 = cost n f := neg_sum n (fun d => f d ^ 2)
  have hs : ∑ d ∈ W n, ((f d)^2 + (f (-d))^2 + 2*(f d*f (-d))) =
      4 * ∑ d ∈ W n, (cross X X d - cross Y Y d)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    simp only [f,gain,cross_neg]
    ring
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hw] at hs
  change cost n f + cost n f + 2 * rev n f = _ at hs
  linarith only [hs]

private lemma boundFour (x a b y t : ℝ) (h : |x-a| ≤ b + 4*y + 4*t) :
    x^2 ≤ 4*a^2 + 4*b^2 + 64*y^2 + 64*t^2 := by
  have hb := (abs_le.mp h).2
  have ht := (abs_le.mp h).1
  have hu : |x| ≤ |a| + b + 4*y + 4*t := by
    have ha := abs_le.mp (le_refl |a|)
    rw [abs_le]
    constructor <;> linarith only [ht,hb,ha]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  have aux (i j k l : ℝ) :
      (i+j+k+l)^2 ≤ 4*i^2+4*j^2+4*k^2+4*l^2 := by
    linarith only [sq_nonneg (i-j),sq_nonneg (k-l),sq_nonneg (i+j-k-l)]
  have hi := aux |a| b (4*y) (4*t)
  rw [sq_abs] at hi
  linarith only [hi,hv]

theorem estimate {n : ℕ} (g : Room n) (X Y R V : Finset ℕ) (a : ℤ → ℝ)
    (he : ∀ d, |cross X X d - cross Y Y d - a d| ≤
      cross V V d + 4*cross R Y d + 4*cross R Y (-d))
    (ha : ∑ d ∈ W n, (a d)^2 ≤ vol n 88)
    (hv : eng n V V ≤ vol n 86) (hr : eng n R Y ≤ vol n 88) :
    cost n (gain X Y) + rev n (gain X Y) ≤ 1000 * vol n 86 := by
  rw [symmSq]
  have h := sum_le_sum (s:=W n) fun d _ =>
    boundFour _ _ _ _ _ (he d)
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [neg_sum n (fun d => cross R Y d ^ 2)] at h
  have ht := g.vm (by decide : 86 ≤ 88)
  unfold eng cost at hv hr
  linarith only [h,ha,hv,hr,ht,g.vp 86]

end AsymG
