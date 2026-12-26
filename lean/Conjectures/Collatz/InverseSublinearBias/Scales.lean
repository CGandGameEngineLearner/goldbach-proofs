import Conjectures.Collatz.InverseSublinearBias.Pairs
import Mathlib.Data.Nat.Log

noncomputable section
open Finset
namespace SubBias

/-- 把三的幂用二的幂放大到同一尺度。 -/
def turn (d : ℕ) := Nat.clog 2 (3^d)
def ratio (a b : ℕ) : ℝ := 2^a/3^b
def scale (d : ℕ) := ratio (turn d) d

variable {a b d i j k n l : ℕ}

lemma turn_mono (h : i ≤ j) : turn i ≤ turn j :=
  Nat.clog_mono_right _ (Nat.pow_le_pow_right (by decide) h)

lemma turn_le (d : ℕ) : turn d ≤ 2*d := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _

lemma scale_lo (d : ℕ) : 1 ≤ scale d := by
  apply (one_le_div (by positivity : 0 < (3:ℝ)^d)).mpr
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (3^d)

lemma scale_hi (d : ℕ) : scale d < 2 := by
  apply (div_lt_iff₀ (by positivity : 0 < (3:ℝ)^d)).mpr
  by_cases h : turn d = 0
  · rw [h,pow_zero]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=d)]
  have e : 2^(turn d-1) < 3^d :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by change turn d-1 < turn d; omega)
  have f : (2:ℝ)^(turn d-1) < 3^d := by exact_mod_cast e
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ turn d),pow_succ']
  exact mul_lt_mul_of_pos_left f (by norm_num)

lemma ratio_ne (a : ℕ) (hb : 0 < b) : ratio a b ≠ 1 := by
  intro h
  have e := (div_eq_one_iff_eq (by positivity : (3:ℝ)^b ≠ 0)).mp h
  have t : (2:ℤ)^a = 3^b := by exact_mod_cast e
  have u : (3:ℤ)^b ∣ 1 := (cop32 b a).dvd_of_dvd_mul_left
    (by rw [mul_one,t])
  have g := dvd_trans (dvd_pow_self (3:ℤ) hb.ne') u
  exact (by decide : ¬(3:ℤ) ∣ 1) g

lemma ratio_shift (h : i ≤ j) :
    ratio (turn j-turn i) (j-i) = scale j/scale i := by
  unfold scale ratio
  rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (turn_mono h),
    pow_sub₀ _ (by norm_num : (3:ℝ) ≠ 0) h]
  field_simp

lemma close_scales (hn : 0 < n) : ∃ i j, i < j ∧ |scale j - scale i| < 1/(n:ℝ) := by
  let f := fun i => ⌊(scale i-1)*n⌋₊
  have hmap : ∀ i ∈ range (n+1), f i ∈ range n := by
    intro i _
    have hh := scale_lo i
    exact mem_range.mpr ((Nat.floor_lt (mul_nonneg (sub_nonneg.mpr hh)
      (Nat.cast_nonneg n))).mpr (by nlinarith [scale_hi i,show (0:ℝ)<n by positivity]))
  have hc : (range n).card < (range (n+1)).card := by simp
  obtain ⟨i,_,j,_,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hmap
  have hlo (t : ℕ) : (f t:ℝ) ≤ (scale t-1)*n :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr (scale_lo t)) (by positivity))
  have hhi (t : ℕ) : (scale t - 1)*n < (f t:ℝ)+1 := Nat.lt_floor_add_one _
  have u := hlo i
  have v := hhi i
  rw [he] at u v
  have h : |scale j-scale i| < 1/(n:ℝ) := by
    rw [lt_div_iff₀ (by positivity),← abs_of_pos (by positivity : (0:ℝ)<n),
      ← abs_mul,abs_lt]
    constructor <;> linarith only [u,v,hlo j,hhi j]
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact ⟨i,j,h',h⟩
  exact ⟨j,i,h',by rw [abs_sub_comm]; exact h⟩

/-- l 给出两种尺度之间出现明显相位差的位置。 -/
def Shift (a b l : ℕ) : Prop :=
  0 < b ∧ 1/8 ≤ 2^l*|ratio a b-1| ∧ 2^l*|ratio a b-1| ≤ 1/4

lemma shift_large (n : ℕ) : ∃ a b l, n < l ∧ Shift a b l := by
  obtain ⟨i,j,hij,h⟩ := close_scales (by positivity : 0 < 8*2^n)
  let a := turn j-turn i
  let b := j-i
  have hb : 0 < b := by unfold b; omega
  have hp : 0 < |ratio a b-1| := abs_pos.mpr (sub_ne_zero.mpr (ratio_ne a hb))
  have e : ratio a b = scale j / scale i := ratio_shift hij.le
  have ht : |ratio a b-1| < 1/(8*2^n) := by
    have hi : 0 < scale i := zero_lt_one.trans_le (scale_lo i)
    rw [e,div_sub_one hi.ne',abs_div,abs_of_pos hi]
    push_cast at h
    exact (div_le_self (abs_nonneg _) (scale_lo i)).trans_lt h
  have hm : (2:ℝ)^n*|ratio a b-1| < 1/8 := by
    linarith only [(lt_div_iff₀ (by positivity : (0:ℝ)<8*2^n)).mp ht]
  have hu := one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)
  have hx : |2*(ratio a b-1)| = 2*|ratio a b-1| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨l,hl⟩ := tick_exists (show 0 < |2*(ratio a b-1)| by rw [hx]; positivity)
    (by rw [hx]; nlinarith)
  unfold Tick at hl
  rw [hx] at hl
  refine ⟨a,b,l,?_,hb,by linarith,by linarith⟩
  by_contra! hn
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hp.le
  linarith

lemma Shift.range (hs : Shift a b l) : 3/4 ≤ ratio a b ∧ ratio a b ≤ 5/4 := by
  have he := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (n:=l)
    (by norm_num : (1:ℝ) ≤ 2))).trans hs.2.2
  rw [abs_le] at he
  constructor <;> linarith

lemma Shift.align (hs : Shift a b l) (d : ℕ) :
    turn (d+b) ≤ turn d + a + 2 ∧ turn d + a ≤ turn (d+b) + 2 := by
  have e : ratio (turn d+a) (d+b) = scale d * ratio a b := by
    rw [scale,ratio,ratio,ratio,pow_add,pow_add,mul_div_mul_comm]
  have h1 : 3/4 ≤ ratio (turn d+a) (d+b) := by
    rw [e]
    exact hs.range.1.trans (le_mul_of_one_le_left (by linarith [hs.range.1]) (scale_lo _))
  have h2 : ratio (turn d+a) (d+b) ≤ 2*(5/4) := by
    rw [e]
    exact mul_le_mul (scale_hi _).le hs.range.2 (by linarith [hs.range.1]) (by norm_num)
  have hp : (0:ℝ) < 3^(d+b) := by positivity
  have u := (div_lt_iff₀ hp).mp (scale_hi (d+b))
  have v := (le_div_iff₀ hp).mp (scale_lo (d+b))
  have g := (le_div_iff₀ hp).mp h1
  have f := (div_le_iff₀ hp).mp h2
  constructor
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    rw [pow_add _ (turn d+a)]
    linarith only [u,g,hp]
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    rw [pow_add _ (turn (d+b))]
    linarith only [v,f,hp]

def Spaced (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T, i < j → i+5 ≤ j
def Suitable (T : Finset ℕ) (B : ℕ) :=
  Spaced T ∧ ∀ l ∈ T, ∃ a b, b ≤ B ∧ Shift a b l

lemma shifts_many (J : ℕ) : ∃ T : Finset ℕ, ∃ B, T.card = J ∧ Suitable T B := by
  induction J with
  | zero => exact ⟨∅,0,by simp,by simp [Suitable,Spaced]⟩
  | succ J ih =>
    obtain ⟨T,B,hc,hg,he⟩ := ih
    obtain ⟨a,b,l,hl,hs⟩ := shift_large (T.sup id+5)
    have hu : ∀ i ∈ T, i+5 < l := fun i hi =>
      lt_of_le_of_lt (Nat.add_le_add_right (le_sup (f:=id) hi) _) hl
    have hn : l ∉ T := by intro h; have := hu l h; omega
    refine ⟨insert l T,B+b,by rw [card_insert_of_notMem hn,hc],?_,?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hj with rfl | hjT
      · rcases mem_insert.mp hi with rfl | hi
        · omega
        exact (hu i hi).le
      rcases mem_insert.mp hi with rfl | hi
      · have := hu j hjT; omega
      exact hg i hi j hjT hij
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨a,b,by omega,hs⟩
      obtain ⟨c,d,hd,hs'⟩ := he i hi
      exact ⟨c,d,by omega,hs'⟩

def Hit (v : ℝ) (t d l : ℕ) : Prop :=
  ∃ n, n ≤ turn d+l+2 ∧ turn d+l ≤ n+2 ∧ Far largeGap (2^(t+n)*(v/3^d))

lemma hit_pair {v : ℝ} {t : ℕ} (ht : Tick v t) (hs : Shift a b l) (d : ℕ) :
    Hit v t d l ∨ Hit v t (d+b) l := by
  let x := (2:ℝ)^t*v*scale d
  have e : |x| = 2^t*|v| * scale d := by
    have hd := zero_lt_one.trans_le (scale_lo d)
    rw [show x=2^t*v*scale d by rfl,abs_mul,abs_of_pos hd,abs_mul,
      abs_of_pos (by positivity : (0:ℝ)<2^t)]
  have lo : 1/4 ≤ |x| := (ht.1.trans
    (le_mul_of_one_le_right (by positivity) (scale_lo _))).trans_eq e.symm
  have up : |x| ≤ 1 := by
    rw [e]
    exact (mul_le_mul ht.2 (scale_hi _).le (by linarith [scale_lo d])
      (by norm_num)).trans (by norm_num)
  have hh : |2^l*x-2^l*x*ratio a b| = |x| * (2^l*|ratio a b-1|) := by
    rw [abs_sub_comm,show 2^l*x*ratio a b-2^l*x=x*(2^l*(ratio a b-1)) by ring,
      abs_mul x,abs_mul ((2:ℝ)^l),abs_of_pos (by positivity : (0:ℝ) < 2^l)]
  have h1 : 2*largeGap ≤ |2^l*x-2^l*x*ratio a b| := by
    rw [hh]
    exact le_trans (by norm_num [largeGap]) (mul_le_mul lo hs.2.1 (by positivity) (by norm_num))
  have h2 : |2^l*x-2^l*x*ratio a b| ≤ 1/2 := by
    rw [hh]
    exact (mul_le_mul up hs.2.2 (by positivity) zero_le_one).trans (by norm_num)
  rcases far_pair h1 h2 with h|h
  · left
    refine ⟨turn d+l,by omega,by omega,?_⟩
    rw [show (2:ℝ)^(t+(turn d+l))*(v/3^d) = 2^l*x by unfold x scale ratio; ring]
    exact h
  · right
    have h3 := hs.align d
    refine ⟨turn d+l+a,by omega,by omega,?_⟩
    rw [show (2:ℝ)^(t+(turn d+l+a))*(v/3^(d+b)) = 2^l*x*ratio a b by
      unfold x scale ratio; ring]
    exact h

end SubBias
