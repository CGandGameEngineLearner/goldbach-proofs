import Conjectures.Collatz.InverseSublinearBias.Fee

noncomputable section
open Finset
namespace SubBias

/-- 同组频率共用一个上界。系数保留位置选择的数目。 -/
def cap (r h : ℕ) (y : ℝ) : ℝ :=
  (range (3^r)).sup' (nonempty_range_iff.mpr (by positivity))
    (fun b => ‖coeff r h (root r y b)‖)

def ways (r h : ℕ) : ℝ := if h = 0 then 0 else ((h-1).choose (r-1):ℝ)
def prob (p : ℝ) (r h : ℕ) : ℝ := wt p r h * ways r h

def branch (r h : ℕ) (x : ℝ) (a : ℕ) := 2^h * root r x a

def row (r h : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ a ∈ range (3^r), cap r h (root r x a) * f (branch r h x a)

/-- 对长度作有限截断，所有常数都将与截断 n 无关。 -/
def kernel (p : ℝ) (r n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ h ∈ range (n+1), wt p r h * row r h f x

def U (p : ℝ) (r n : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j+1 => kernel p r n (U p r n j)

/-- 分组坐标是原频率的三的 r 次幂倍，正交估计使用它的两倍。 -/
def Level (m : ℕ) (x : ℝ) : Prop :=
  (∃ a : ℤ, 2*x*3^m = a) ∧ ∀ b : ℤ, 2*x ≠ b

variable {r h n j m : ℕ} {p x : ℝ}

lemma cap_attain (r h : ℕ) (y : ℝ) :
    ∃ b ∈ range (3^r), cap r h y = ‖coeff r h (root r y b)‖ :=
  exists_mem_eq_sup' (nonempty_range_iff.mpr (by positivity)) _

lemma cap_ge (r h : ℕ) (y : ℝ) {b : ℕ} (hb : b ∈ range (3^r)) :
    ‖coeff r h (root r y b)‖ ≤ cap r h y :=
  le_sup' (fun i => ‖coeff r h (root r y i)‖) hb

lemma cap_nonneg (r h : ℕ) (y : ℝ) : 0 ≤ cap r h y := by
  obtain ⟨_,_,e⟩ := cap_attain r h y
  rw [e]; positivity

lemma ways_nonneg (r h : ℕ) : 0 ≤ ways r h := by
  unfold ways
  split <;> positivity

lemma prob_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (r h : ℕ) : 0 ≤ prob p r h :=
  mul_nonneg (wt_nonneg hp hq ..) (ways_nonneg ..)

lemma coeff_norm (r h : ℕ) (y : ℝ) :
    ‖coeff r h y‖ = if h = 0 then 0 else ‖amplitude r h (-2*y)‖ := by
  unfold coeff
  split <;> simp only [norm_zero,norm_mul,ep_norm,one_mul]

lemma cap_le (r h : ℕ) (y : ℝ) : cap r h y ≤ ways r h := by
  obtain ⟨b,_,e⟩ := cap_attain r h y
  rw [e,coeff_norm,ways]
  split
  · exact le_rfl
  unfold amplitude
  exact (norm_sum_le _ _).trans_eq (by simp [ep_norm,card_powersetCard])

lemma row_nonneg (r h : ℕ) {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) (x : ℝ) :
    0 ≤ row r h f x :=
  sum_nonneg fun _ _ => mul_nonneg (cap_nonneg ..) (hf _)

lemma kernel_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) (x : ℝ) :
    0 ≤ kernel p r n f x :=
  sum_nonneg fun _ _ => mul_nonneg (wt_nonneg hp hq ..) (row_nonneg _ _ hf _)

lemma U_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (r n j : ℕ) (x : ℝ) : 0 ≤ U p r n j x := by
  induction j generalizing x with
  | zero => rw [U]; exact zero_le_one
  | succ j ih => exact kernel_nonneg hp hq ih x

lemma sum_permute {M : Type} [AddCommMonoid M] (r h : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (3^r), f (2^h*i % 3^r) = ∑ i ∈ range (3^r), f i := by
  let g (i : ℕ) := 2^h*i % 3^r
  have inj : Set.InjOn g (↑(range (3^r))) := by
    intro a ha b hb he
    have cop : Nat.Coprime (3^r) (2^h) := Nat.Coprime.pow r h (by decide)
    have e : a ≡ b [MOD 3^r] := Nat.ModEq.cancel_left_of_coprime cop (show
      2^h*a ≡ 2^h*b [MOD 3^r] from he)
    exact e.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have eq : (range (3^r)).image g = range (3^r) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    · rw [card_image_of_injOn inj]
  exact (sum_image (f:=f) inj).symm.trans (congrArg (fun s => ∑ j ∈ s, f j) eq)

lemma root_wave (r h : ℕ) (y : ℝ) (i : ℕ) :
    wave (2^h*root r y i) = wave (root r (2^h*y) (2^h*i % 3^r)) := by
  have e : 2^h*root r y i =
      root r (2^h*y) (2^h*i % 3^r) + (↑(2^h*i / 3^r : ℕ):ℝ) := by
    have t : (↑(2^h*i % 3^r:ℕ):ℝ) + 3^r * (↑(2^h*i / 3^r:ℕ):ℝ) = 2^h*i := by
      exact_mod_cast Nat.mod_add_div (2^h*i) (3^r)
    unfold root
    field_simp
    linarith
  rw [e]
  have ht := wave_mod (root r (2^h*y) (2^h*i % 3^r)) ((2^h*i / 3^r : ℕ):ℤ)
  simpa only [Int.cast_natCast] using ht

end SubBias
