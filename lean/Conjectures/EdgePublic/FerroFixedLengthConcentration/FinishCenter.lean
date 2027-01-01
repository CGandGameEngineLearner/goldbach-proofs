import Conjectures.EdgePublic.FerroFixedLengthConcentration.FinishCompare

noncomputable section
namespace FTOD.FLC
open Finset Equiv Filter Press FixedClock.Final
open scoped Classical Topology
namespace Closing

variable {l : ℕ} {k : ℕ} {β ε d t b : ℝ}

def center (k : ℕ) (β : ℝ) (a : X l → ℝ) :=
  (∑ x, a x) * av l β (fun σ => long k σ 0)

lemma score_av (k : ℕ) (β : ℝ) (a : X l → ℝ) :
    av l β (score k a) = center k β a := by
  unfold score center
  rw [av_sum _ _ univ (fun x σ => a x*long k σ x),Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [av_mul]
  simp only [long,av_alive]

lemma score_size (k : ℕ) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (σ : Perm (X l)) :
    |score k a σ| ≤ V l := by
  unfold score
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (x : X l) : |a x * long k σ x| ≤ 1 := by
    unfold long
    split
    · simpa using ha x
    norm_num
  simpa only [sum_const,card_univ,volume_card,nsmul_eq_mul,mul_one] using
    sum_le_sum (s:=univ) fun x _ => h x

lemma read_sub (a c : X l → ℝ) (σ : Perm (X l)) :
    lin k a c σ = score k a σ - cent a c := by
  simp only [lin,score,cent,mul_sub,sum_sub_distrib]

lemma mean_clip (hb : 0 < β) (he : 0 < ε) (a c : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hbad : av l β (fun σ => flag (3*ε*V l) |lin k a c σ|) ≤ ε) :
    |center k β a - clip (V l) (cent a c)| ≤ 5 * ε * V l := by
  let C := clip (V l) (cent a c)
  let f (σ : Perm (X l)) := flag (3*ε*V l) |lin k a c σ|
  have hv := volume_pos l
  have hm (σ : Perm (X l)) : |score k a σ-C| ≤ 3*ε*V l + 2*(V l : ℝ)* f σ := by
    have hc := clip_abs (cent a c) (score_size k a ha σ)
    unfold f
    rw [read_sub,flag]
    split
    · rw [mul_one]
      exact hc.2.trans (le_add_of_nonneg_left (by positivity))
    · rename_i hn
      rw [mul_zero,add_zero]
      exact hc.1.trans (not_lt.mp hn)
  have hh : |av l β (fun σ => score k a σ-C)| ≤
      av l β (fun σ => |score k a σ-C|) := by
    rw [av_eq,av_eq]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun σ _ => ?_)
    rw [abs_mul,abs_of_nonneg (mass_nonneg l hb σ)]
  rw [av_sub,av_const l hb,score_av] at hh
  refine (hh.trans (av_mono hb hm)).trans ?_
  have hg : av l β (fun σ => 3*ε*V l + 2*(V l:ℝ)*f σ) =
      3*ε*V l + 2*(V l:ℝ)*av l β f := by
    rw [av_eq,av_eq]
    simp only [mul_add,sum_add_distrib,← sum_mul, mass_sum l hb,
      mul_left_comm (mass _ _ _) (2*_ : ℝ),← Finset.mul_sum,one_mul]
  rw [hg]
  change av l β f ≤ ε at hbad
  linarith only [mul_le_mul_of_nonneg_left hbad hv.le]

lemma transfer (hb : 0 < β) (he : 0 < ε) (a c : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hbad : av l β (fun σ => flag (3*ε*V l) |lin k a c σ|) ≤ ε) (σ : Perm (X l)) :
    (if 8*ε*(V l:ℝ) < |∑ x, a x * (long k σ x - av l β (fun τ => long k τ 0))|
      then (1:ℝ) else 0) ≤ flag (3*ε*V l) |lin k a c σ| := by
  have hmean := mean_clip hb he a c ha hbad
  have h0 := (clip_abs (cent a c) (score_size k a ha σ)).1
  have h1 := abs_sub_le (score k a σ) (clip (V l) (cent a c)) (center k β a)
  rw [abs_sub_comm (clip (V l) (cent a c)) (center k β a)] at h1
  rw [read_sub]
  have hm : (∑ x, a x * (long k σ x - av l β (fun τ => long k τ 0))) =
      score k a σ - center k β a := by
    simp only [score,center,mul_sub,sum_sub_distrib,← sum_mul]
  rw [hm]
  unfold flag
  split_ifs <;> first | (norm_num; done) | linarith


end Closing

end FTOD.FLC
