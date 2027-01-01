import Conjectures.EdgePublic.FerroHalfCircleClockTail.EndTransfer

noncomputable section
namespace FTOD.HC.Final
open Finset Filter Equiv Press
open scoped Classical Topology

variable {l : ℕ} {β b h t d δ ε m : ℝ}


def read (a : X l → ℝ) (A : Finset (E l)) := ∑ x, a x * miss x A
def cent (a c : X l → ℝ) := ∑ x, a x * c x
def mean (β h : ℝ) (a : X l → ℝ) :=
  (∑ x, a x) * (slab l β h (miss 0) / part l β h)

lemma read_sub (a c : X l → ℝ) (A : Finset (E l)) :
    lin a c A = read a A - cent a c := by
  simp only [lin,read,cent,mul_sub,sum_sub_distrib]

lemma read_abs (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (A : Finset (E l)) :
    |read a A| ≤ V l := by
  unfold read
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : X l, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      unfold miss
      split
      · simp
      rw [mul_one]
      exact ha i
    _ = _ := by rw [sum_const,card_univ,volume_card,nsmul_eq_mul,mul_one]

lemma read_slab (a : X l → ℝ) (β h : ℝ) :
    slab l β h (read a) = (∑ x, a x) * slab l β h (miss 0) := by
  have h1 : 0 < (1:ℕ) := by decide
  rw [← sum_slab h1,Finset.sum_mul]
  simp only [read,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← slab_shift l β h x,← sum_slab h1,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma read_centered (hb : 0 < β) (a : X l → ℝ) (h C : ℝ) :
    slab l β h (fun A => read a A - C) = (mean β h a - C) * part l β h := by
  have h1 : 0 < (1:ℕ) := by decide
  have ht : slab l β h (fun A => read a A - C) =
      slab l β h (read a) - C * slab l β h (fun _ => 1) := by
    rw [← sum_slab h1,← sum_slab h1,← sum_slab h1,Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ht,read_slab,slab_one,mean,sub_mul,mul_assoc,div_mul_cancel₀ _ (part_pos _ hb _).ne']

lemma slab_abs (hb : 0 < β) (h : ℝ) (f : Finset (E l) → ℝ) :
    |slab l β h f| ≤ slab l β h (fun A => |f A|) := by
  have h1 : 0 < (1:ℕ) := by decide
  rw [← sum_slab h1,← sum_slab h1]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  refine sum_congr rfl fun p _ => ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg (law_pos hb p) (weight_pos _ _).le)]

def clip (v c : ℝ) := max (-v) (min v c)

lemma clip_abs {v x : ℝ} (c : ℝ) (hx : |x| ≤ v) :
    |x - clip v c| ≤ |x-c| ∧ |x - clip v c| ≤ 2*v := by
  rw [abs_le] at hx
  unfold clip
  constructor
  · rw [abs_le]
    rcases le_total v c with h|h
    · rw [min_eq_left h,max_eq_right (by linarith : -v ≤ v)]
      constructor <;> linarith only [hx,h,le_abs_self (x-c),neg_le_abs (x-c)]
    rw [min_eq_right h]
    rcases le_total (-v) c with h'|h'
    · rw [max_eq_right h']
      exact ⟨neg_le.mp (neg_le_abs (x-c)),le_abs_self _⟩
    rw [max_eq_left h']
    constructor <;> linarith only [hx,h,h',le_abs_self (x-c),neg_le_abs (x-c)]
  rw [abs_le]
  have l : -v ≤ max (-v) (min v c) := le_max_left _ _
  have u : max (-v) (min v c) ≤ v := max_le (by linarith) (min_le_left _ _)
  constructor <;> linarith only [l,u,hx]

lemma center_bound (hb : 0 < β) (he : 0 < ε) (a c : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hbad : slab l β h (fun A => flag (3*ε*V l) |lin a c A|) ≤
      ε * part l β h) :
    |mean β h a - clip (V l) (cent a c)| ≤ 5 * ε * V l := by
  let C := clip (V l) (cent a c)
  let f := fun A => flag (3*ε*V l) |lin a c A|
  have hv := volume_pos l
  have hm (A : Finset (E l)) :
      |read a A-C| ≤ 3*ε*V l * 1 + 2*(V l : ℝ)* f A := by
    have hc := clip_abs (cent a c) (read_abs a ha A)
    unfold f
    rw [read_sub,flag]
    split
    · rw [mul_one,mul_one]
      exact hc.2.trans (le_add_of_nonneg_left (by positivity))
    · rename_i hn
      rw [mul_one,mul_zero,add_zero]
      exact hc.1.trans (not_lt.mp hn)
  have h1 := slab_lin (a:=3*ε*V l) (c:=2*V l) hb h
    (f:=fun A => |read a A-C|) (g:=fun _ => 1) (k:=f) hm
  have h2 := (slab_abs hb h (fun A => read a A-C)).trans h1
  rw [read_centered hb,abs_mul,abs_of_pos (part_pos _ hb _),slab_one] at h2
  apply le_of_mul_le_mul_right _ (part_pos l hb h)
  refine h2.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad
    (by positivity : 0 ≤ 2*(V l:ℝ)))).trans_eq ?_)
  ring

end FTOD.HC.Final
