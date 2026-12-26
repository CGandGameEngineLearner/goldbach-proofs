import Conjectures.TriangleLogSaving.Br01.Z10Coef
import Mathlib

section PartUnity
noncomputable section
namespace Osc
open Filter Topology Real Finset

lemma bell_abs (x : ℝ) : bell |x| = bell x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  simp [abs_of_nonpos h,bell,neg_div]

lemma bell_neg (x : ℝ) : bell (-x) = bell x := by simp [bell,neg_div]

lemma bell_nonneg (x : ℝ) : 0 ≤ bell x := by rw [bell_trim]; positivity
lemma bell_le (x : ℝ) : bell x ≤ 1 := by
  rw [bell_trim, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
lemma bell_off {x : ℝ} (h : 1 ≤ |x|) : bell x = 0 := ite_eq_right (not_lt.mpr h)
lemma bell_left {x : ℝ} (h : x ≤ -1) : bell x = 0 := bell_off
  ((show 1 ≤ -x by linarith).trans (neg_le_abs x))
lemma bell_right {x : ℝ} (h : 1 ≤ x) : bell x = 0 := bell_off (h.trans (le_abs_self _))

lemma bell_shift {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : bell x + bell (x-1) = 1 := by
  rw [bell_raw (by rwa [abs_of_nonneg hx]),bell_raw (abs_le.mpr ⟨by linarith,by linarith⟩),
    show π*(x-1)/2 = π*x/2-π/2 by ring,cos_sub_pi_div_two,cos_sq_add_sin_sq]

def cut (x : ℝ) : ℝ := if |x| ≤ 1 then 1 else if |x| < 2 then
  Real.cos (Real.pi*(|x|-1)/2)^2 else 0

lemma cut_high {x : ℝ} (h : 0 ≤ x) :
    cut x = bell x + bell (x-1) + bell (x+1) := by
  rw [cut,abs_of_nonneg h,bell_right (by linarith : 1 ≤ x+1),add_zero]
  split_ifs with hx hx'
  · exact (bell_shift h hx).symm
  · rw [bell_right (by linarith : 1 ≤ x),zero_add,bell_raw (abs_le.mpr ⟨by linarith,by linarith⟩)]
  rw [bell_right (by linarith : 1 ≤ x),bell_right (by linarith : 1 ≤ x-1),add_zero]

lemma cut_eq (x : ℝ) : cut x = bell x + bell (x-1) + bell (x+1) := by
  rcases le_total 0 x with h|h
  · exact cut_high h
  have he := cut_high (neg_nonneg.mpr h)
  rw [show cut (-x) = cut x by simp [cut], show -x-1= -(x+1) by ring,
    show -x+1 = -(x-1) by ring,bell_neg,bell_neg,bell_neg] at he
  rw [he];ring

lemma cut_nn (x : ℝ) : 0 ≤ cut x := by
  rw [cut_eq]
  exact add_nonneg (add_nonneg (bell_nonneg _) (bell_nonneg _)) (bell_nonneg _)
lemma cut_le (x : ℝ) : cut x ≤ 1 := by
  unfold cut
  split_ifs
  · exact le_rfl
  · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
  exact zero_le_one
lemma cut_off {x : ℝ} (hx : 2 ≤ |x|) : cut x = 0 := by
  rw [cut,ite_eq_right (by linarith : ¬|x| ≤ 1),ite_eq_right (not_lt.mpr hx)]

def cells (T : ℝ) : Finset ℤ := Icc (-⌈T⌉-1) (⌈T⌉+1)

lemma partition {T x : ℝ} (h : |x| ≤ T) : (∑ j ∈ cells T, bell (x-j)) = 1 := by
  have ha := Int.floor_le x
  have hb := Int.lt_floor_add_one x
  have hx := abs_le.mp h
  have ht := Int.le_ceil T
  have h₁ : -⌈T⌉-1 ≤ ⌊x⌋ := by
    exact_mod_cast (show -(⌈T⌉:ℝ)-1 ≤ ⌊x⌋ by linarith)
  have h₂ : ⌊x⌋ ≤ ⌈T⌉ := by exact_mod_cast
    (show (⌊x⌋:ℝ) ≤ ⌈T⌉ by linarith)
  let s : Finset ℤ := {⌊x⌋,⌊x⌋+1}
  have hs : s ⊆ cells T := by
    intro i hi
    simp only [s, mem_insert, mem_singleton] at hi
    rw [cells,mem_Icc]
    omega
  have he : (∑ j ∈ s, bell (x-j)) = 1 := by
    rw [show s = _ from (rfl : s = {⌊x⌋,⌊x⌋+1}),sum_pair (by omega)]
    push_cast
    rw [← sub_sub]
    exact bell_shift (by linarith) (by linarith)
  refine (sum_subset hs ?_).symm.trans he
  intro j hj hn
  simp only [s,mem_insert,mem_singleton,not_or] at hn
  rcases show j < ⌊x⌋ ∨ ⌊x⌋+1 < j by omega with hl|hl
  · have : (j:ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast hl
    exact bell_right (by linarith)
  have : (⌊x⌋:ℝ)+2 ≤ j := by exact_mod_cast (show ⌊x⌋ + 2 ≤ j by omega)
  exact bell_left (by linarith)
end Osc
end
end PartUnity

section PartScarce
noncomputable section
namespace Osc
open Finset

def shiftArg (h d j : ℝ) := d - j/h*Real.log 2
def cap (h d u j : ℝ) := ‖coef u (shiftArg h d j)‖
def bucket (h : ℝ) (j : ℤ) := ⌊1000*(j:ℝ)/h⌋

lemma log2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
lemma log2_lo : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
variable {s : Finset ℤ} {h d u j k M δ : ℝ}

lemma shift_dist (hh : 0 < h) (d j k : ℝ) :
    |shiftArg h d j - shiftArg h d k| = |j-k|/h*Real.log 2 := by
  rw [shiftArg,shiftArg,sub_sub_sub_cancel_left,← sub_mul,← sub_div,abs_mul,abs_div,abs_of_pos hh,
    abs_sub_comm k j,abs_of_nonneg (by linarith [log2_lo] : 0 ≤ Real.log 2)]

lemma shift_small (hh : 0 < h) (d j k : ℝ) :
    |shiftArg h d j - shiftArg h d k| ≤ |j-k|/h := by
  rw [shift_dist hh];exact mul_le_of_le_one_right (by positivity) log2_hi

lemma cap_lip (hh : 0 < h) (d u j k : ℝ) : |cap h d u j-cap h d u k| ≤ 20*(|j-k|/h) :=
  (abs_norm_sub_norm_le _ _).trans ((coef_lip _ _ _).trans
    (mul_le_mul_of_nonneg_left (shift_small hh _ _ _) (by norm_num)))

lemma bucket_near (hh : 0 < h) {a b : ℤ} (he : bucket h a = bucket h b) :
    |(a:ℝ)-b|/h ≤ 1/1000 := by
  have ha := Int.floor_le (1000*(a:ℝ)/h)
  have hb := Int.floor_le (1000*(b:ℝ)/h)
  have hc := Int.lt_floor_add_one (1000*(a:ℝ)/h)
  have hd := Int.lt_floor_add_one (1000*(b:ℝ)/h)
  unfold bucket at he
  rw [he] at ha hc
  rw [← abs_of_pos hh,← abs_div,abs_le]
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

lemma cap_gap (hh : 0 < h) {a b : ℤ} (ha : cap h d u a ≤ δ) (hb : cap h d u b ≤ δ)
    (he : bucket h a = bucket h b) : |(a:ℝ)-b| ≤ 1280*δ*h := by
  have ht := sublevel ((shift_small hh d a b).trans (bucket_near hh he)) ha hb
  rw [shift_dist hh] at ht
  apply (div_le_iff₀ hh).mp
  linarith only [ht,mul_le_mul_of_nonneg_left log2_lo (show 0 ≤ |(a:ℝ)-b|/h by positivity)]

lemma card_diam (hM : 0 ≤ M) (hd : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ M) :
    (s.card:ℝ) ≤ M+1 := by
  rcases s.eq_empty_or_nonempty with he | he
  · rw [he,card_empty,Nat.cast_zero];linarith
  have hs : s ⊆ Icc (s.min' he) (s.max' he) :=
    fun i hi => mem_Icc.mpr ⟨s.min'_le i hi,s.le_max' i hi⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg] <;> try push_cast
  · linarith [(abs_le.mp (hd _ (s.max'_mem he) _ (s.min'_mem he))).2]
  have := s.min'_le _ (s.max'_mem he)
  omega

lemma bucket_size (hh : 0 < h) {a : ℤ} (ha : |(a:ℝ)| ≤ 20*h) :
    |(bucket h a:ℝ)| ≤ 20001 := by
  have hl := Int.floor_le (1000*(a:ℝ)/h)
  have hu := Int.lt_floor_add_one (1000*(a:ℝ)/h)
  have hn : |1000*(a:ℝ)/h| ≤ 20000 := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000)]
    linarith
  unfold bucket;rw [abs_le];constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2]

lemma cap_count (hh : 0 < h) (hδ : 0 ≤ δ) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ 20*h)
    (hc : ∀ i ∈ s, cap h d u i ≤ δ) :
    (s.card:ℝ) ≤ 40003*(1280*δ*h+1) := by
  have ht : ((s.image (bucket h)).card:ℝ) ≤ 40003 := by
    apply (card_diam (M := 40002) (by norm_num) ?_).trans_eq (by norm_num)
    intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact (abs_sub _ _).trans ((add_le_add (bucket_size hh (hs a ha))
      (bucket_size hh (hs b hb))).trans_eq (by norm_num))
  rw [card_eq_sum_card_fiberwise (s := s) (f := bucket h) (t := s.image (bucket h))
    (fun _ hi => mem_image_of_mem _ hi),Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ s.image (bucket h), (1280*δ*h+1) := by
      refine sum_le_sum fun i hi => card_diam (by positivity) ?_
      intro a ha b hb
      rcases mem_filter.mp ha with ⟨ha,ha'⟩
      rcases mem_filter.mp hb with ⟨hb,hb'⟩
      exact cap_gap hh (hc _ ha) (hc _ hb) (ha'.trans hb'.symm)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
end Osc
end
end PartScarce

section PartGap
noncomputable section
namespace Osc

def oddAt (i : ℕ) := 2*i+1
def loc (h : ℝ) (r : ℕ) := Real.log r / h
def knot (h : ℝ) (i : ℕ) := loc h (oddAt i)
def freq (h : ℝ) (r : ℕ) := 1 - loc h r

lemma oddAt_pos (i : ℕ) : 0 < oddAt i := by unfold oddAt;omega
lemma oddAt_strict : StrictMono oddAt := by intro i j h; unfold oddAt; omega
lemma oddAt_odd (i : ℕ) : Odd (oddAt i) := ⟨i,rfl⟩
lemma oddAt_cast (i : ℕ) : (oddAt (i+1):ℝ) = (oddAt i:ℝ)+2 := by
  unfold oddAt;push_cast;ring

variable {h : ℝ}

lemma knot_mono (hh : 0 < h) : Monotone (knot h) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ hh.le
  exact Real.log_le_log (Nat.cast_pos.mpr (oddAt_pos i))
    (Nat.cast_le.mpr (oddAt_strict.monotone hij))

lemma knot_step (hh : 0 < h) (i : ℕ) :
    2/(oddAt i+2:ℝ)/h ≤ knot h (i+1)-knot h i ∧
    knot h (i+1)-knot h i ≤ 2/(oddAt i:ℝ)/h := by
  have hx : 0 < (oddAt i:ℝ) := Nat.cast_pos.mpr (oddAt_pos i)
  have hy : 0 < (oddAt i:ℝ)+2 := by positivity
  simp only [knot,loc,oddAt_cast,← sub_div]
  constructor
  · apply div_le_div_of_nonneg_right _ hh.le
    have he := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne',show (oddAt i:ℝ)/(oddAt i+2) - 1 =
      -(2/(oddAt i+2:ℝ)) by field_simp;ring] at he
    linarith
  apply div_le_div_of_nonneg_right _ hh.le
  have he := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne',show ((oddAt i:ℝ)+2)/oddAt i-1=2/oddAt i by field_simp;ring] at he
  exact he

lemma knot_weight (hh : 0 < h) (i : ℕ) (hi : h ≤ oddAt i) :
    let d := knot h (i+1)-knot h i
    0 ≤ d ∧ h*d ≤ 2/h ∧ |2/(oddAt i:ℝ)/h-d| ≤ 2/h*d := by
  have hx := hh.trans_le hi
  obtain ⟨hl,hu⟩ := knot_step hh i
  have hn := sub_nonneg.mpr (knot_mono hh (Nat.le_succ i))
  refine ⟨hn,?_,?_⟩
  · rw [mul_comm]
    apply (mul_le_mul_of_nonneg_right hu hh.le).trans
    rw [div_mul_cancel₀ _ hh.ne']
    exact div_le_div_of_nonneg_left (by norm_num) hh hi
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  have he := mul_le_mul_of_nonneg_left hl
    (show (0:ℝ) ≤ 1 + 2/oddAt i by positivity)
  have h₀ : (1+2/(oddAt i:ℝ))*(2/(oddAt i+2)/h) = 2/oddAt i/h := by
    have : 0 < (oddAt i:ℝ)+2 := by positivity
    field_simp
  rw [h₀,add_mul,one_mul] at he
  exact (sub_le_iff_le_add'.mpr he).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) hh hi) hn)
end Osc
end
end PartGap

section PartSegment
noncomputable section
namespace Osc
open Complex MeasureTheory

def interval : Set ℝ := Set.Icc 0 1

def Runs (f g : ℝ → ℂ) := ∀ x, HasDerivAt f (g x) x

variable {f g h : ℝ → ℂ} {x y d B : ℝ}

lemma Runs.ct (hf : Runs f g) : Continuous f :=
  continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)

lemma Runs.lip (hf : Runs f g) (hb : ∀ t ∈ interval, ‖g t‖ ≤ B)
    (hx : x ∈ interval) (hy : y ∈ interval) : ‖f x - f y‖ ≤ B * |x-y| :=
  (convex_Icc (0:ℝ) 1 (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hf t).differentiableAt)
    (fun t ht => by rw [(hf t).deriv]; exact hb t ht) hy hx

lemma reach (hx : x ∈ interval) (hd : 0 ≤ d) (hs : d ≤ 1/2) :
    ∃ y ∈ interval, |y-x| = d := by
  obtain ⟨h₁,h₂⟩ := hx
  by_cases hx' : x ≤ 1/2
  · exact ⟨x+d,⟨by linarith,by linarith⟩,by rw [add_sub_cancel_left,abs_of_nonneg hd]⟩
  exact ⟨x-d,⟨by linarith,by linarith⟩,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hd]⟩

lemma Runs.diff (hf : Runs f g) (hg : Runs g h) (hb : ∀ t ∈ interval, ‖h t‖ ≤ B)
    (hx : x ∈ interval) (hy : y ∈ interval) :
    ‖f y-f x-(y-x:ℝ)*g x‖ ≤ B * |y-x|^2 := by
  let F (t : ℝ) := f t - ((t:ℂ)-x)*g x
  have hd (t : ℝ) : HasDerivAt F (g t - g x) t := by
    simpa [F] using! (hf t).sub (((hasDerivAt_id' t).ofReal_comp.sub_const (x:ℂ)).mul_const (g x))
  let S := Set.Icc (min x y) (max x y)
  have hs : S ⊆ interval := Set.Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  have he (t : ℝ) (ht : t ∈ S) : ‖deriv F t‖ ≤ B*|y-x| := by
    rw [(hd t).deriv]
    have hn : |t-x| ≤ |y-x| := by
      rcases le_total x y with hxy|hxy
      · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        simp only [S,min_eq_left hxy,max_eq_right hxy,Set.mem_Icc] at ht
        rw [abs_le];constructor <;> linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      simp only [S,min_eq_right hxy,max_eq_left hxy,Set.mem_Icc] at ht
      rw [abs_le];constructor <;> linarith
    exact (hg.lip hb (hs ht) hx).trans (mul_le_mul_of_nonneg_left hn ((norm_nonneg _).trans (hb x hx)))
  have hh := (convex_Icc (min x y) (max x y) (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) he
    (show x ∈ S from ⟨min_le_left _ _,le_max_left _ _⟩)
    (show y ∈ S from ⟨min_le_right _ _,le_max_right _ _⟩)
  rw [ofReal_sub,show f y - f x - ((y:ℂ)-x)*g x = F y-F x by unfold F;ring,pow_two,← mul_assoc]
  exact hh
end Osc
end
end PartSegment
