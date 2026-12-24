import Mathlib

/-!
An independent proof for spiders of arbitrary arm lengths, with a common stability estimate.

Motivating question and related existence results:
* Fox, Himwich, Mani and Zhou, arXiv:2402.08418, tournament anti-Sidorenko trees.
* He, Mani, Nie, Tung and Wei, arXiv:2512.11222, pruning and caterpillars.
* Chen, Clemen and Noel, arXiv:2605.14138, Theorem 1.7 for three legs.
* Chen and Lin, arXiv:2609.14655, skew operators for paths.

The proof works directly on finite probability spaces. Each tail points outward.
The initial edge signs depend only on the arm indices and lengths, before any host.
-/

/-!
Finite weighted skew kernels. No atom is required to have positive mass.
The estimates are stated for the square of the seminorm, so that no
quotient by the null space is needed.
-/
namespace Spiders
open Finset
noncomputable section

variable {W : Type} [Fintype W]

structure Host (W : Type) [Fintype W] where
  w : W → ℝ
  pos : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1
  k : W → W → ℝ
  skew : ∀ x y, k x y = -k y x
  small : ∀ x y, |k x y| ≤ 1

namespace Host
variable (T : Host W)

def avg : (W → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, T.w x * f x
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

@[simp] theorem avg_const (c : ℝ) : T.avg (fun _ => c) = c := by
  change ∑ x, T.w x * c = c
  rw [← sum_mul, T.mass, one_mul]

@[simp] theorem avg_one : T.avg 1 = 1 := T.avg_const 1

theorem avg_le {f g : W → ℝ} (h : ∀ i, f i ≤ g i) : T.avg f ≤ T.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (T.pos i)

theorem avg_pos {f : W → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ T.avg f := by
  rw [← T.avg_const 0]
  exact T.avg_le h

theorem avg_swap (f : W → W → ℝ) :
    T.avg (fun x => T.avg (f x)) = T.avg (fun y => T.avg fun x => f x y) := by
  simp only [avg, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem avg_add (f g : W → ℝ) :
    T.avg (fun x => f x + g x) = T.avg f + T.avg g := map_add T.avg _ _

theorem avg_sub (f g : W → ℝ) :
    T.avg (fun x => f x - g x) = T.avg f - T.avg g := map_sub T.avg _ _

theorem avg_mul (c : ℝ) (f : W → ℝ) :
    T.avg (fun x => c * f x) = c * T.avg f := map_smul T.avg c f

theorem avg_mul' (f : W → ℝ) (c : ℝ) :
    T.avg (fun x => f x * c) = T.avg f * c := by
  simp_rw [mul_comm _ c]
  exact T.avg_mul c f

def act : (W → ℝ) →ₗ[ℝ] (W → ℝ) where
  toFun f x := T.avg fun y => T.k x y * f y
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, mul_add, avg_add]
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm (T.k x _ ) c,
      avg_mul]

def height := T.act 1

theorem act_eval (f : W → ℝ) (x : W) : T.act f x = T.avg fun y => T.k x y * f y := rfl

theorem height_eval (x : W) : T.height x = T.avg (T.k x) := by
  simp [height, act_eval]

def dot (f g : W → ℝ) : ℝ := T.avg (fun x => f x * g x)
def sq (f : W → ℝ) : ℝ := T.dot f f
def loss := T.sq T.height

theorem dot_symm (f g : W → ℝ) : T.dot f g = T.dot g f := by
  simp only [dot, mul_comm]

theorem dot_add (f g h : W → ℝ) : T.dot (f+g) h = T.dot f h + T.dot g h := by
  simp only [dot, Pi.add_apply, add_mul, avg_add]

theorem dot_sub (f g h : W → ℝ) : T.dot (f-g) h = T.dot f h - T.dot g h := by
  simp only [dot, Pi.sub_apply, sub_mul, avg_sub]

theorem dot_zero (f : W → ℝ) : T.dot 0 f = 0 := by simp [dot]

theorem dot_act (f g : W → ℝ) : T.dot (T.act f) g = -T.dot f (T.act g) := by
  simp only [dot, act_eval]
  simp_rw [← T.avg_mul', ← T.avg_mul]
  rw [T.avg_swap (fun x y => T.k x y * f y * g x), ← map_neg]
  congr 1
  ext x
  simp only [Pi.neg_apply, ← map_neg]
  congr 1
  ext y
  rw [Pi.neg_apply, T.skew y x]
  ring

theorem dot_diag (f : W → ℝ) : T.dot (T.act f) f = 0 := by
  linarith [T.dot_act f f, T.dot_symm f (T.act f)]

theorem dot_height (f : W → ℝ) : T.avg (T.act f) = -T.dot f T.height := by
  have h : T.dot (T.act f) 1 = T.avg (T.act f) := by simp [dot]
  exact h.symm.trans (T.dot_act f 1)

theorem avg_height : T.avg T.height = 0 := by
  simpa only [dot, Pi.one_apply, mul_one, height] using T.dot_diag 1

theorem sq_eq (f : W → ℝ) : T.sq f = T.avg (fun x => f x ^ 2) := by
  simp only [sq, dot, pow_two]

theorem sq_pos (f : W → ℝ) : 0 ≤ T.sq f := by
  rw [T.sq_eq]
  exact T.avg_pos fun x => sq_nonneg _

theorem loss_pos : 0 ≤ T.loss := T.sq_pos _

theorem sq_add (f g : W → ℝ) :
    T.sq (f+g) = T.sq f + 2 * T.dot f g + T.sq g := by
  unfold sq
  rw [T.dot_add, T.dot_symm f, T.dot_symm g (f+g), T.dot_add, T.dot_add, T.dot_symm g f]
  ring

theorem abs_act (f : W → ℝ) (x : W) : (T.act f x)^2 ≤ T.sq f := by
  let c := T.act f x
  have h : 0 ≤ T.avg (fun y => f y ^ 2 - (2*c)*(T.k x y * f y) + c^2) := by
    apply T.avg_pos
    intro y
    have hs := T.small x y
    have ht : (T.k x y)^2 ≤ 1 := by nlinarith [sq_abs (T.k x y), abs_nonneg (T.k x y)]
    nlinarith [sq_nonneg (f y - c * T.k x y), mul_le_mul_of_nonneg_left ht (sq_nonneg c)]
  rw [T.avg_add, T.avg_sub, T.avg_mul, T.avg_const, ← T.sq_eq, ← T.act_eval] at h
  dsimp [c] at h
  linarith

theorem act_energy (f g : W → ℝ) (c : ℝ) :
    0 ≤ 2 * T.sq g * T.sq f - 2 * (T.dot g f)^2 - 4*c*T.dot g (T.act f) + c^2 := by
  have local_est (x : W) :
      0 ≤ g x ^ 2 * T.sq f + f x ^ 2 * T.sq g - (2*(g x*f x)) * T.dot g f -
        2*c*(g x*T.act f x - f x*T.act g x) + c^2 := by
    have h : 0 ≤ T.avg (fun y => g x ^ 2 * f y ^ 2 + f x ^ 2 * g y ^ 2 -
        (2*(g x*f x)) * (g y*f y) -
        2*c*(g x*(T.k x y * f y) - f x*(T.k x y * g y)) + c^2) := by
      apply T.avg_pos
      intro y
      have hs := T.small x y
      have ht : (T.k x y)^2 ≤ 1 := by
        nlinarith [sq_abs (T.k x y), abs_nonneg (T.k x y)]
      linarith only [sq_nonneg (g x*f y - f x*g y - c * T.k x y),
        mul_le_mul_of_nonneg_left ht (sq_nonneg c)]
    rw [T.avg_add, T.avg_const, T.avg_sub, T.avg_sub, T.avg_add,
      T.avg_mul, T.avg_mul, T.avg_mul, T.avg_mul, T.avg_sub,
      T.avg_mul, T.avg_mul, ← T.sq_eq, ← T.sq_eq, ← T.act_eval, ← T.act_eval] at h
    exact h
  have h := T.avg_pos local_est
  rw [T.avg_add, T.avg_const, T.avg_sub, T.avg_sub, T.avg_add,
    T.avg_mul', T.avg_mul', T.avg_mul', T.avg_mul, T.avg_mul, T.avg_sub,
    ← T.sq_eq, ← T.sq_eq] at h
  change 0 ≤ T.sq g * T.sq f + T.sq f * T.sq g - 2*T.dot g f * T.dot g f -
    2*c*(T.dot g (T.act f) - T.dot f (T.act g)) + c^2 at h
  rw [T.dot_symm f (T.act g), T.dot_act] at h
  linarith only [h]

theorem sq_act (f : W → ℝ) : T.sq (T.act f) ≤ T.sq f / 2 := by
  have h := T.act_energy f (T.act f) (2 * T.sq (T.act f))
  rw [T.dot_diag] at h
  change 0 ≤ _ - _ - _ * T.sq (T.act f) + _ at h
  nlinarith [T.sq_pos f]

theorem height_small (x : W) : |T.height x| ≤ 1 := by
  have h := T.abs_act 1 x
  change T.height x ^ 2 ≤ T.sq 1 at h
  have h1 : T.sq 1 = 1 := by simp [sq, dot]
  nlinarith [sq_abs (T.height x)]

theorem loss_le : T.loss ≤ 1/3 := by
  have htri (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
      0 ≤ 1+a*b+b*c+c*a := by
    obtain ⟨ha,ha'⟩ := abs_le.mp ha
    obtain ⟨hb,hb'⟩ := abs_le.mp hb
    obtain ⟨hc,hc'⟩ := abs_le.mp hc
    have mul3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
        0 ≤ x*y*z := mul_nonneg (mul_nonneg hx hy) hz
    linarith only [mul3 (x:=1+a) (y:=1+b) (z:=1+c) (by linarith) (by linarith) (by linarith),
      mul3 (x:=1-a) (y:=1-b) (z:=1-c) (by linarith) (by linarith) (by linarith)]
  have loc (x : W) : 0 ≤ 1 + 2*T.act T.height x - T.height x ^ 2 := by
    have h (y : W) : 0 ≤ 1 + T.k x y * T.height y +
        T.avg (fun z => T.k y z * T.k z x) - T.height x * T.k x y := by
      have h := T.avg_pos (fun z => htri _ _ _ (T.small x y) (T.small y z) (T.small z x))
      rw [T.avg_add,T.avg_add,T.avg_add,T.avg_const,T.avg_mul,T.avg_mul'] at h
      have hn : T.avg (fun z => T.k z x) = -T.height x := by
        rw [T.height_eval, ← map_neg]
        exact congrArg T.avg (funext fun z => T.skew z x)
      rw [hn, ← T.height_eval, neg_mul, ← sub_eq_add_neg] at h
      exact h
    have hs : T.avg (fun y => T.avg (fun z => T.k y z * T.k z x)) = T.act T.height x := by
      rw [T.avg_swap (fun y z => T.k y z * T.k z x), T.act_eval]
      congr 1
      ext z
      simp_rw [T.skew _ x]
      rw [T.avg_mul']
      have hn : T.avg (fun y => T.k y z) = -T.height z := by
        rw [T.height_eval, ← map_neg]
        exact congrArg T.avg (funext fun y => T.skew y z)
      rw [hn]
      ring
    have h' := T.avg_pos h
    rw [T.avg_sub, T.avg_add, T.avg_add, T.avg_const, hs, T.avg_mul, ← T.act_eval,
      ← T.height_eval] at h'
    linarith
  have h := T.avg_pos loc
  rw [T.avg_sub, T.avg_add, T.avg_const, T.avg_mul, T.dot_height, ← T.sq_eq] at h
  change 0 ≤ 1 + 2 * (-T.loss) - T.loss at h
  linarith

def step (s : ℝ) (f : W → ℝ) (x : W) : ℝ := T.avg f + s * T.act f x

theorem step_eq (s : ℝ) (f : W → ℝ) (x : W) :
    T.step s f x = ∑ y, T.w y * ((1 + s*T.k x y)*f y) := by
  change _ = T.avg (fun y => (1 + s*T.k x y)*f y)
  simp only [step, act_eval, add_mul, one_mul, mul_assoc, avg_add, T.avg_mul s]

theorem step_mono {s : ℝ} (hs : |s| ≤ 1) {f g : W → ℝ} (h : f ≤ g) :
    T.step s f ≤ T.step s g := by
  intro x
  rw [T.step_eq, T.step_eq]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h y) ?_) (T.pos y)
  have hb : |s*T.k x y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by simpa using T.small x y)
  linarith [(abs_le.mp hb).1]

theorem step_nonneg {s : ℝ} (hs : |s| ≤ 1) {f : W → ℝ} (h : 0 ≤ f) :
    0 ≤ T.step s f := by
  have hz : T.step s 0 = 0 := by ext x; simp [step]
  exact hz.ge.trans (T.step_mono hs h)

theorem step_one (s : ℝ) (x : W) : T.step s 1 x = 1 + s*T.height x := by
  simp [step, height]

theorem step_sub (s : ℝ) (f g : W → ℝ) (x : W) :
    T.step s (f-g) x = T.step s f x - T.step s g x := by
  simp only [step, map_sub, Pi.sub_apply, mul_sub]
  ring

theorem step_scale (s c : ℝ) (f : W → ℝ) (x : W) :
    T.step s (c • f) x = c * T.step s f x := by
  simp only [step, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

def path (n : ℕ) : W → ℝ := (T.step 1)^[n] 1

theorem path_zero : T.path 0 = 1 := rfl

theorem path_succ (n : ℕ) : T.path (n+1) = T.step 1 (T.path n) :=
  Function.iterate_succ_apply' _ _ _

theorem path_pos (n : ℕ) : 0 ≤ T.path n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [path_succ]
    exact T.step_nonneg (by simp) ih

end Host
end
end Spiders

/-!
Any selection of powers has a uniform energy bound. The sign of its
quadratic form can be fixed before the host or initial function is chosen.
-/
namespace Spiders
open Finset
noncomputable section

variable {W : Type} [Fintype W]

namespace Host
variable (T : Host W)

def dropBit (s : Finset ℕ) := s.preimage Nat.succ Nat.succ_injective.injOn

@[simp] theorem mem_dropBit {s : Finset ℕ} {i : ℕ} :
    i ∈ dropBit s ↔ i+1 ∈ s := mem_preimage

theorem drop_small {s : Finset ℕ} {n : ℕ} (h : s ⊆ range (n+1)) :
    dropBit s ⊆ range n := by
  intro i hi
  exact mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp (h (mem_dropBit.mp hi))))

@[simp] theorem drop_range (n : ℕ) : dropBit (range (n+1)) = range n := by
  ext i
  simp

theorem bound_index (s : Finset ℕ) : ∃ n : ℕ, s ⊆ range n :=
  ⟨s.sup id + 1, fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))⟩

def pick (s : Finset ℕ) (v : W → ℝ) := if 0 ∈ s then v else 0

def mix (s : Finset ℕ) (v : W → ℝ) := ∑ i ∈ s, T.act^[i] v

theorem mix_zero (v : W → ℝ) : T.mix ∅ v = 0 := by simp [mix]

theorem mix_step (s : Finset ℕ) (v : W → ℝ) :
    T.mix s v = pick s v + T.mix (dropBit s) (T.act v) := by
  have h : (dropBit s).image Nat.succ = s.erase 0 := by
    ext i
    cases i with
    | zero => simp
    | succ i => simp
  have eq : T.mix (dropBit s) (T.act v) = T.mix (s.erase 0) v := by
    rw [← h, mix, mix, sum_image Nat.succ_injective.injOn]
    rfl
  rw [eq]
  by_cases hs : 0 ∈ s
  · unfold mix
    rw [← add_sum_erase _ _ hs]
    simp [pick, hs]
  simp [pick, hs]

theorem mix_act (s : Finset ℕ) (v : W → ℝ) :
    T.mix s (T.act v) = T.act (T.mix s v) := by
  rw [mix, mix, map_sum]
  apply sum_congr rfl
  intro i _
  exact (Function.iterate_succ_apply' T.act i v)

theorem mix_range (n : ℕ) (v : W → ℝ) :
    T.mix (range (n+1)) v = v + T.act (T.mix (range n) v) := by
  rw [mix_step, drop_range, mix_act]
  simp [pick]

theorem dot_step (s : Finset ℕ) (v : W → ℝ) :
    T.dot (T.mix s v) v = (if 0 ∈ s then T.sq v else 0) -
      T.dot (T.mix (dropBit (dropBit s)) (T.act v)) (T.act v) := by
  rw [T.mix_step s, mix_step (s:=dropBit s), T.mix_act (dropBit (dropBit s)),
    dot_add, dot_add, dot_act]
  have e : T.dot (pick (dropBit s) (T.act v)) v = 0 := by
    unfold pick
    split
    · exact T.dot_diag _
    exact T.dot_zero _
  rw [e]
  by_cases h : 0 ∈ s <;> simp [h,pick,sq,dot_zero,sub_eq_add_neg]

theorem dot_range (n : ℕ) (v : W → ℝ) :
    (if n = 0 then 0 else T.sq v / 2) ≤ T.dot (T.mix (range n) v) v ∧
      T.dot (T.mix (range n) v) v ≤ T.sq v := by
  induction n using Nat.twoStepInduction generalizing v with
  | zero => simp [mix_zero, dot_zero, sq_pos]
  | one =>
    rw [mix_range]
    simp [mix_zero]
    change T.sq v / 2 ≤ T.sq v ∧ T.sq v ≤ T.sq v
    constructor <;> linarith [T.sq_pos v]
  | more n ih _ =>
    have h := ih (T.act v)
    rw [dot_step, drop_range, drop_range, ite_eq_left (mem_range.mpr (by omega)),
      ite_eq_right (by omega)]
    have h0 : 0 ≤ T.dot (T.mix (range n) (T.act v)) (T.act v) := by
      refine le_trans ?_ h.1
      split <;> linarith [T.sq_pos (T.act v)]
    constructor <;> linarith [h.2,T.sq_act v]

theorem dot_mask (s : Finset ℕ) (v : W → ℝ) :
    -(2/3)*T.sq v ≤ T.dot (T.mix s v) v ∧
    T.dot (T.mix s v) v ≤ (4/3)*T.sq v := by
  obtain ⟨n,hn⟩ := bound_index s
  induction n using Nat.twoStepInduction generalizing s v with
  | zero =>
    have h0 : s = ∅ := by simpa using hn
    rw [h0, mix_zero, dot_zero]
    constructor <;> linarith [T.sq_pos v]
  | one =>
    have h0 : dropBit s = ∅ := by simpa using drop_small hn
    rw [mix_step, h0, mix_zero, add_zero]
    unfold pick
    split
    · change _ ≤ T.sq v ∧ T.sq v ≤ _
      constructor <;> linarith [T.sq_pos v]
    rw [dot_zero]
    constructor <;> linarith [T.sq_pos v]
  | more n ih _ =>
    have h := ih _ (T.act v) (drop_small (drop_small hn))
    rw [dot_step]
    split <;> constructor <;> linarith [h.1,h.2,T.sq_act v,T.sq_pos v]

/-- The sign is determined by the first even power selected. -/
theorem uniform_dot (s : Finset ℕ) :
    ∃ r : ℝ, |r| = 1 ∧ ∀ {V : Type} [Fintype V] (U : Host V) (v : V → ℝ),
      0 ≤ r * U.dot (U.mix s v) v := by
  obtain ⟨n,hn⟩ := bound_index s
  induction n using Nat.twoStepInduction generalizing s with
  | zero =>
    have h0 : s = ∅ := by simpa using hn
    exact ⟨1,abs_one,fun U v => by simp [h0,mix_zero,dot_zero]⟩
  | one =>
    have h0 : dropBit s = ∅ := by simpa using drop_small hn
    refine ⟨1,abs_one,?_⟩
    intro V inst U v
    rw [one_mul, mix_step, h0, mix_zero, add_zero]
    unfold pick
    split
    · exact U.sq_pos _
    exact (U.dot_zero v).ge
  | more n ih _ =>
    by_cases h : 0 ∈ s
    · refine ⟨1,abs_one,?_⟩
      intro V inst U v
      rw [one_mul, dot_step, ite_eq_left h]
      linarith [(U.dot_mask (dropBit (dropBit s)) (U.act v)).2, U.sq_act v, U.sq_pos v]
    obtain ⟨r,hr,hs⟩ := ih _ (drop_small (drop_small hn))
    refine ⟨-r, by rwa [abs_neg], ?_⟩
    intro V inst U v
    rw [dot_step, ite_eq_right h, zero_sub, neg_mul_neg]
    exact hs U (U.act v)

theorem uniform_avg (s : Finset ℕ) :
    ∃ r : ℝ, |r| = 1 ∧ ∀ {V : Type} [Fintype V] (U : Host V),
      r * U.avg (U.mix s U.height) ≤ 0 := by
  obtain ⟨r,hr,hs⟩ := uniform_dot (dropBit s)
  refine ⟨r,hr,?_⟩
  intro V inst U
  have he : U.avg (pick s U.height) = 0 := by
    unfold pick
    split <;> simp [avg_height]
  rw [mix_step, mix_act, map_add, he, dot_height]
  linarith [hs U U.height]

theorem sq_triangle (v w : W → ℝ) :
    T.sq (v+w) ≤ (4/3)*T.sq v + 4*T.sq w := by
  have h : 0 ≤ T.avg (fun x => (v x)^2 - 6*(v x*w x) + 9*(w x)^2) := by
    apply T.avg_pos
    intro x
    linarith [sq_nonneg (v x - 3*w x)]
  rw [avg_add, avg_sub, T.avg_mul 6, T.avg_mul 9, ← T.sq_eq, ← T.sq_eq] at h
  rw [sq_add]
  change 0 ≤ T.sq v - 6*T.dot v w + 9*T.sq w at h
  linarith

theorem two_even (s t : Finset ℕ) (v : W → ℝ) :
    T.sq (pick s v + pick t (T.act (T.act v))) ≤ T.sq v := by
  have h : T.dot v (T.act (T.act v)) = -T.sq (T.act v) := by
    rw [dot_symm, dot_act]; rfl
  have he : T.sq 0 = 0 := T.dot_zero 0
  unfold pick
  split <;> split <;> try simp only [add_zero,zero_add,he]
  · rw [sq_add,h]
    linarith [T.sq_act (T.act v), T.sq_pos (T.act v)]
  · exact le_rfl
  · linarith [T.sq_act (T.act v), T.sq_act v, T.sq_pos v]
  · exact T.sq_pos _

theorem four_terms (a b c d : Finset ℕ) (v : W → ℝ) :
    T.sq (pick a v + pick b (T.act v) + pick c (T.act (T.act v)) +
      pick d (T.act (T.act (T.act v)))) ≤ (3/2)*T.sq v := by
  have ho : T.dot (pick b (T.act v) + pick d (T.act (T.act (T.act v))))
      (pick a v + pick c (T.act (T.act v))) = 0 := by
    have z (x y : W → ℝ) (i j : Finset ℕ) (h : T.dot x y = 0) :
        T.dot (pick i x) (pick j y) = 0 := by
      unfold pick
      split <;> split <;> simp [dot_zero,h,show T.dot x 0 = 0 by simp [dot]]
    have ha : T.dot (T.act v) (T.act (T.act v)) = 0 :=
      (T.dot_symm _ _).trans (T.dot_diag _)
    have hb : T.dot (T.act (T.act (T.act v))) v = 0 := by rw [dot_act, dot_diag,neg_zero]
    have dz (x y u : W → ℝ) : T.dot x (y+u) = T.dot x y + T.dot x u := by
      rw [T.dot_symm x, dot_add,T.dot_symm x,T.dot_symm x]
    rw [dot_add,dz,dz,z _ _ _ _ (T.dot_diag v),z _ _ _ _ ha,
      z _ _ _ _ hb,z _ _ _ _ (T.dot_diag (T.act (T.act v)))]
    norm_num
  rw [show pick a v + pick b (T.act v) + pick c (T.act (T.act v)) +
        pick d (T.act (T.act (T.act v))) =
      (pick b (T.act v) + pick d (T.act (T.act (T.act v)))) +
        (pick a v + pick c (T.act (T.act v))) by abel, sq_add, ho]
  linarith [T.two_even a c v, T.two_even b d (T.act v), T.sq_act v]

theorem sq_mask (s : Finset ℕ) (v : W → ℝ) :
    T.sq (T.mix s v) ≤ (8/3)*T.sq v := by
  obtain ⟨n,h⟩ : ∃ n : ℕ, s ⊆ range (4*n) := by
    obtain ⟨n,hn⟩ := bound_index s
    exact ⟨n,hn.trans (range_mono (by omega))⟩
  induction n generalizing s v with
  | zero =>
    have he : s = ∅ := by simpa using h
    rw [he,mix_zero,sq,dot_zero]
    linarith [T.sq_pos v]
  | succ n ih =>
    rw [Nat.mul_succ] at h
    have hr := ih _ (T.act (T.act (T.act (T.act v))))
      (drop_small (drop_small (drop_small (drop_small h))))
    rw [mix_step, mix_step, mix_step, mix_step, ← add_assoc, ← add_assoc, ← add_assoc]
    refine (T.sq_triangle _ _).trans ?_
    have h4 := T.four_terms s (dropBit s) (dropBit (dropBit s))
      (dropBit (dropBit (dropBit s))) v
    linarith [T.sq_act v,T.sq_act (T.act v),T.sq_act (T.act (T.act v)),
      T.sq_act (T.act (T.act (T.act v)))]

theorem sq_skip (s : Finset ℕ) (hs : 0 ∉ s) :
    T.sq (T.mix s T.height) ≤ (4/3)*T.loss := by
  rw [mix_step, show pick s T.height = 0 by simp [pick,hs], zero_add]
  unfold loss
  linarith [T.sq_mask (dropBit s) (T.act T.height), T.sq_act T.height]

theorem mix_le (s : Finset ℕ) (x : W) : |T.mix s T.height x| ≤ 2 := by
  rw [mix_step,mix_act,Pi.add_apply]
  have h : |T.act (T.mix (dropBit s) T.height) x| ≤ 1 := by
    have hh := T.sq_mask (dropBit s) T.height
    change _ ≤ (8/3)*T.loss at hh
    nlinarith [sq_abs (T.act (T.mix (dropBit s) T.height) x),T.abs_act (T.mix (dropBit s) T.height) x,
      T.loss_le]
  have h1 : |pick s T.height x| ≤ 1 := by
    unfold pick
    split
    · exact T.height_small _
    simp
  exact (abs_add_le _ _).trans (by linarith)

theorem sq_hole (s : Finset ℕ) (n : ℕ) (h0 : 0 ∈ s) (h1 : 1 ∉ s)
    (ht : dropBit (dropBit s) = range (n+1)) :
    T.sq (T.mix s T.height) ≤ 7/6 * T.loss := by
  let v := T.height
  have ha : T.dot v (T.mix (range (n+1)) (T.act (T.act v))) ≤ -T.sq (T.act v) / 2 := by
    rw [T.mix_act _ (T.act v),dot_symm,dot_act]
    have h := (T.dot_range (n+1) (T.act v)).1
    rw [ite_eq_right (Nat.succ_ne_zero n)] at h
    linarith
  have hb := T.sq_mask (range (n+1)) (T.act (T.act v))
  change T.sq (T.mix s v) ≤ 7/6 * T.sq v
  rw [mix_step, mix_step, ht, show pick s v = v by simp [pick,h0],
    show pick (dropBit s) (T.act v) = 0 by simp [pick,h1],zero_add,sq_add]
  linarith [T.sq_act v,T.sq_act (T.act v)]

end Host
end
end Spiders

/-!
A positive step forgets the initial condition in its constant component.
We retain this component as a uniform allowance in each long arm.
-/
namespace Spiders
open Finset
noncomputable section

variable {W : Type} [Fintype W]

namespace Host
variable (T : Host W)

def tail (n : ℕ) : W → ℝ := T.mix (range n) T.height

theorem tail_zero : T.tail 0 = 0 := by simp [tail,mix_zero]

theorem tail_succ (n : ℕ) : T.tail (n+1) = T.height + T.act (T.tail n) :=
  T.mix_range n T.height

theorem avg_tail (n : ℕ) : T.avg (T.tail n) ≤ 0 := by
  cases n with
  | zero => simp [tail_zero]
  | succ n =>
    have h := (T.dot_range n T.height).1
    rw [tail_succ,map_add,avg_height,dot_height,tail]
    split at h <;> linarith [T.sq_pos T.height]

theorem avg_tail_long {n : ℕ} (hn : 2 ≤ n) :
    T.avg (T.tail n) ≤ -T.loss / 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := (T.dot_range (j+1) T.height).1
  rw [ite_eq_right (Nat.succ_ne_zero _)] at h
  rw [tail_succ,map_add,avg_height,dot_height,tail,loss]
  linarith

theorem avg_tail_two : T.avg (T.tail 2) = -T.loss := by
  rw [tail_succ, map_add, avg_height, dot_height, tail_succ, tail_zero, map_zero, add_zero, zero_add]
  rfl

def cost (n : ℕ) (s : ℝ) : W → ℝ :=
  1 + s • T.tail (n+1) - T.step s (T.path n)

theorem cost_eval (n : ℕ) (s : ℝ) (x : W) :
    T.cost n s x = 1 + s * T.tail (n+1) x - T.step s (T.path n) x := rfl

theorem cost_zero (s : ℝ) : T.cost 0 s = 0 := by
  ext x
  simp [cost_eval, path_zero, tail_succ, tail_zero, step_one]

theorem cost_succ (n : ℕ) (s : ℝ) (x : W) :
    T.cost (n+1) s x = -T.avg (T.tail (n+1)) + T.step s (T.cost n 1) x := by
  rw [cost_eval, tail_succ (n:=n+1), path_succ]
  simp only [cost, step, Pi.add_apply, map_sub, map_add, map_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, avg_one, height]
  ring

theorem cost_pos (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) : 0 ≤ T.cost n s := by
  induction n generalizing s with
  | zero => rw [cost_zero]
  | succ n ih =>
    intro x
    rw [cost_succ]
    exact add_nonneg (neg_nonneg.mpr (T.avg_tail _))
      (T.step_nonneg hs (ih (by simp)) x)

theorem avg_path (n : ℕ) : T.avg (T.path n) ≤ 1 := by
  cases n with
  | zero => simp [path_zero]
  | succ n =>
    have h : T.path (n+1) ≤ 1 + T.tail (n+1) := by
      intro x
      have hx : 0 ≤ T.cost n 1 x := T.cost_pos n (by simp) x
      rw [cost_eval, one_mul] at hx
      rw [path_succ]
      exact sub_nonneg.mp hx
    have hu := T.avg_le h
    rw [map_add,avg_one] at hu
    linarith [T.avg_tail (n+1)]

theorem cost_two {s : ℝ} (hs : |s| ≤ 1) (x : W) : T.loss ≤ T.cost 2 s x := by
  rw [cost_succ,avg_tail_two,neg_neg]
  exact le_add_of_nonneg_right (T.step_nonneg hs (T.cost_pos 1 (by simp)) x)

theorem cost_long {s : ℝ} (hs : |s| ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    (T.loss / 2) • (1 : W → ℝ) ≤ T.cost n s := by
  cases n with
  | zero => omega
  | succ n =>
    intro x
    rw [cost_succ, Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    have h : 0 ≤ T.step s (T.cost n 1) x := T.step_nonneg hs (T.cost_pos n (by simp)) x
    linarith [T.avg_tail_long hn]

theorem cost_point {s : ℝ} (hs : |s| ≤ 1) {n : ℕ} (hn : 2 ≤ n) (x : W) :
    T.loss/2 ≤ T.cost n s x := by
  simpa using T.cost_long hs hn x

theorem cost_three {s : ℝ} (hs : |s| ≤ 1) {n : ℕ} (hn : 3 ≤ n) :
    (T.loss / 2) • (1 + T.step s 1) ≤ T.cost n s := by
  cases n with
  | zero => omega
  | succ n =>
    intro x
    have h := T.step_mono hs (T.cost_long (s:=1) (by simp) (n:=n) (by omega)) x
    rw [T.step_scale] at h
    rw [cost_succ, Pi.smul_apply,Pi.add_apply, Pi.one_apply, smul_eq_mul]
    linarith [T.avg_tail_long (n:=n+1) (by omega)]

theorem cost_four {s : ℝ} (hs : |s| ≤ 1) {n : ℕ} (hn : 4 ≤ n) (x : W) :
    T.loss / 2 * (1 + T.step s (1 + T.step 1 1) x) ≤ T.cost n s x := by
  cases n with
  | zero => omega
  | succ n =>
    have h := T.step_mono hs (T.cost_three (s:=1) (by simp) (n:=n) (by omega)) x
    rw [T.step_scale] at h
    rw [cost_succ]
    linarith [T.avg_tail_long (n:=n+1) (by omega)]

theorem cost_pair_heavy {s : ℝ} (hs : |s| ≤ 1) {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    (x : W) : 3*T.loss ≤ T.cost m s x + T.cost n (-s) x := by
  have h := T.cost_four hs hm x
  have g := T.cost_four (s:=-s) (by rwa [abs_neg]) hn x
  have he : T.avg (1 + T.step 1 1) = 2 := by
    have hu : T.step 1 1 = 1 + T.height := by ext y; simp [step_one]
    rw [hu, map_add, map_add, avg_one, avg_height]
    norm_num
  unfold step at h g he
  rw [he] at h g
  linarith

theorem cost_pair {s : ℝ} (hs : |s| ≤ 1) {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : W) : 2*T.loss ≤ T.cost m s x + T.cost n (-s) x := by
  have h := T.cost_three hs hm x
  have g := T.cost_three (s:=-s) (by rwa [abs_neg]) hn x
  simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply,smul_eq_mul,step_one] at h g
  linarith

theorem cost_pair_light {s : ℝ} (hs : |s| ≤ 1) {m n : ℕ} (hm : n < m) (hn : 2 ≤ n)
    (x : W) : 3/2*T.loss ≤ T.cost m s x + T.cost n (-s) x := by
  by_cases hj : n = 2
  · subst n
    linarith [T.cost_two (s:=-s) (by rwa [abs_neg]) x, T.cost_point hs (n:=m) (by omega) x]
  linarith [T.cost_pair hs (show 3 ≤ m by omega) (show 3 ≤ n by omega) x,T.loss_pos]

theorem cost_three_legs {s : ℝ} (hs : |s| ≤ 1) {m n j : ℕ}
    (hm : n < m) (hn : j < n) (hj : 2 ≤ j) (x : W) :
    3*T.loss ≤ T.cost m s x + (T.cost n (-s) x + T.cost j s x) := by
  by_cases ht : j = 2
  · subst j
    linarith [T.cost_pair hs (show 3 ≤ m by omega) (show 3 ≤ n by omega) x, T.cost_two hs x]
  have h : 0 ≤ T.cost j s x := T.cost_pos j hs x
  linarith [T.cost_pair_heavy hs (show 4 ≤ m by omega) (show 4 ≤ n by omega) x]

theorem path_long {n : ℕ} (hn : 2 ≤ n) : T.avg (T.path n) ≤ 1 - T.loss/2 := by
  cases n with
  | zero => omega
  | succ n =>
    have h : T.path (n+1) ≤ 1 + T.tail (n+1) := by
      intro x
      have hx : 0 ≤ T.cost n 1 x := T.cost_pos n (by simp) x
      rw [cost_eval, one_mul] at hx
      rw [path_succ]
      exact sub_nonneg.mp hx
    have hu := T.avg_le h
    rw [map_add,avg_one] at hu
    linarith [T.avg_tail_long hn]

def limit := 1 - T.loss ^ 2 / 100

theorem limit_le : T.limit ≤ 1 := by
  unfold limit
  linarith [sq_nonneg T.loss]

theorem limit_lower : 1 - T.loss/100 ≤ T.limit := by
  unfold limit
  nlinarith [T.loss_pos, T.loss_le]

theorem opposite (n : ℕ) (x : W) :
    T.step 1 (T.path n) x * T.step (-1) (T.path n) x ≤ 1 - (T.act (T.path n) x)^2 := by
  have h : 0 ≤ T.avg (T.path n) := T.avg_pos (fun y => T.path_pos n y)
  unfold step
  nlinarith [T.avg_path n]

theorem opposite_le (n : ℕ) (x : W) :
    T.step 1 (T.path n) x * T.step (-1) (T.path n) x ≤ 1 := by
  linarith [T.opposite n x,sq_nonneg (T.act (T.path n) x)]

theorem path_one : T.path 1 = 1 + T.height := by
  rw [path_succ, path_zero]
  ext x
  simp [step_one]

theorem signed_leaf (s : ℝ) : T.avg (T.step s 1) = 1 := by
  have h : T.step s 1 = fun x => 1 + s*T.height x := funext (T.step_one s)
  rw [h, avg_add, avg_const, avg_mul, avg_height]
  ring

theorem weighted_gap {b f : W → ℝ} (hb : 0 ≤ b) (hm : T.avg b = 1)
    (he : T.avg (fun x => b x * f x) ≤ -T.loss) :
    T.avg (fun x => b x * (1-(f x)^2)) ≤ T.limit := by
  have h := T.avg_le (f:=fun x => b x * (1-(f x)^2))
    (g:=fun x => (1+T.loss^2)*b x + (2*T.loss)*(b x*f x)) (fun x => by
      linarith only [mul_nonneg (show 0 ≤ b x from hb x) (sq_nonneg (f x+T.loss))])
  rw [avg_add,T.avg_mul (1+_),T.avg_mul (2*_ ),hm] at h
  unfold limit
  nlinarith [T.loss_pos]

theorem opposite_avg (n : ℕ) {r : ℝ} (hr : r = 0 ∨ r = -1) :
    T.avg (fun x => T.step r 1 x *
      (T.step 1 (T.path n) x * T.step (-1) (T.path n) x)) ≤ T.limit := by
  have hp : 0 ≤ T.step r 1 := T.step_nonneg (by rcases hr with rfl|rfl <;> simp) zero_le_one
  have h := T.avg_le (fun x =>
    mul_le_mul_of_nonneg_left (T.opposite n x) (show 0 ≤ T.step r 1 x from hp x))
  have he (v : W → ℝ) :
      T.avg (fun x => T.step r 1 x * T.act v x) =
      -T.dot v T.height + r * T.dot T.height (T.act v) := by
    simp only [step_one, add_mul,one_mul,mul_assoc, avg_add, T.avg_mul r, dot_height]
    rfl
  match n with
  | 0 =>
    apply le_trans h
    rcases hr with rfl|rfl
    · simp only [step_one,zero_mul,add_zero,one_mul,avg_sub,avg_const,← sq_eq,path_zero]
      change 1 - T.loss ≤ T.limit
      linarith [T.limit_lower,T.loss_pos]
    apply T.weighted_gap hp (T.signed_leaf _)
    rw [he,path_zero,show T.dot 1 T.height = 0 by simpa [dot] using T.avg_height]
    change -0 + -1*T.loss ≤ -T.loss
    linarith
  | 1 =>
    refine h.trans (T.weighted_gap hp (T.signed_leaf _) ?_)
    have hu : T.dot 1 T.height = 0 := by simpa [dot] using T.avg_height
    rw [he,path_one,dot_add,hu,map_add,T.dot_symm T.height (T.act 1 + _),dot_add,
      show T.act 1 = T.height from rfl,dot_diag]
    change -(0 + T.loss) + r * (T.loss + 0) ≤ -T.loss
    rcases hr with rfl|rfl <;> linarith [T.loss_pos]
  | j+2 =>
    have hu := T.avg_le (f:=fun x => T.step r 1 x *
        (T.step 1 (T.path (j+2)) x * T.step (-1) (T.path (j+2)) x))
      (g:=fun x => T.step r 1 x * T.avg (T.path (j+2))) (fun x => by
        apply mul_le_mul_of_nonneg_left _ (hp x)
        have h0 : 0 ≤ T.avg (T.path (j+2)) := T.avg_pos (fun y => T.path_pos _ y)
        unfold step
        nlinarith [sq_nonneg (T.act (T.path (j+2)) x), T.avg_path (j+2)])
    rw [avg_mul',signed_leaf,one_mul] at hu
    linarith [T.path_long (n:=j+2) (by omega),T.limit_lower,T.loss_pos]

theorem short_pair :
    T.avg (fun x => T.step 1 (T.path 1) x * T.step (-1) (T.path 0) x) ≤ T.limit := by
  have he (x : W) :
      T.step 1 (T.path 1) x * T.step (-1) (T.path 0) x =
      1 - T.height x ^ 2 + T.act T.height x - T.act T.height x * T.height x := by
    rw [path_zero,step_one,path_one]
    unfold step
    rw [map_add,map_add,avg_height,avg_one,Pi.add_apply,show T.act 1 = T.height from rfl]
    ring
  simp_rw [he]
  rw [avg_sub, avg_add, avg_sub, avg_const, ← sq_eq, dot_height]
  change 1 - T.loss + -T.loss - T.dot (T.act T.height) T.height ≤ T.limit
  rw [dot_diag]
  linarith [T.loss_pos,T.limit_lower]

end Host
end
end Spiders

/-!
Convert one variance estimate into a product bound, with slack for stability.
For two or three factors the elementary symmetric inequalities are sharper.
-/
namespace Spiders
open Finset
noncomputable section

variable {W : Type} [Fintype W]

namespace Host
variable (T : Host W)

theorem exp_small {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1+x+18/25*x^2 := by
  have h := (abs_le.mp (Real.exp_bound hx (n:=4) (by decide))).2
  norm_num [sum_range_succ, Nat.factorial, even_two, show |x| ^ 4 = x ^ 4 by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at h
  have hx2 : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
  linarith only [h, sq_nonneg x, mul_le_mul_of_nonneg_left hx2 (sq_nonneg x),
    mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (sq_nonneg x)]

theorem exp_quad {x : ℝ} (hx : |x| ≤ 2) :
    Real.exp x ≤ 1 + x + 11/10*x^2 := by
  have hh := exp_small (x:=x/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  have hs := pow_le_pow_left₀ (Real.exp_pos _).le hh 2
  rw [pow_two (Real.exp _), ← Real.exp_add, add_halves] at hs
  have hx2 : x^2 ≤ 4 := by nlinarith [sq_abs x,abs_nonneg x]
  linarith only [hs, sq_nonneg x, mul_le_mul_of_nonneg_left hx2 (sq_nonneg x),
    mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (sq_nonneg x)]

theorem exp_budget {f p : W → ℝ} (c v : ℝ)
    (hc : c ≤ 3) (hv : 11/10*v + 1/30 ≤ c)
    (h : ∀ x, f x ≤ Real.exp (p x - c*T.loss)) (hp : ∀ x, |p x| ≤ 2)
    (hm : T.avg p ≤ 0) (hs : T.sq p ≤ v*T.loss) : T.avg f ≤ T.limit := by
  have he : T.avg f * Real.exp (c*T.loss) ≤ 1 + T.avg p + 11/10*T.sq p := by
    have hx := T.avg_le (fun x =>
      (show f x * Real.exp (c*T.loss) ≤ 1 + p x + 11/10*(p x)^2 from by
        have hl := h x
        rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hl
        exact hl.trans (exp_quad (hp x))))
    rw [avg_mul',avg_add,avg_add,avg_const,avg_mul,← sq_eq] at hx
    exact hx
  apply le_trans _ T.limit_lower
  apply le_of_mul_le_mul_right _ (Real.exp_pos (c*T.loss))
  have h0 : 0 ≤ 1 - T.loss/100 := by linarith [T.loss_le]
  have h1 : c*T.loss ≤ 1 := by nlinarith [T.loss_le,T.loss_pos]
  have h2 : v*T.loss*(11/10) + T.loss/30 ≤ c*T.loss := by
    linarith [mul_le_mul_of_nonneg_right hv T.loss_pos]
  have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*T.loss)) h0
  linarith only [h3,he,h1,h2,hs,hm,T.loss_pos,mul_le_mul_of_nonneg_left h1 T.loss_pos]

theorem gm3 {a b c z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b+c ≤ 3*z) : a*(b*c) ≤ z^3 := by
  have h1 := mul_nonneg (sq_nonneg (a+b-2*c))
    (show 0 ≤ 4*(a+b)+c by linarith)
  have h2 := mul_nonneg hc (sq_nonneg (a-b))
  have h3 := pow_le_pow_left₀ (show 0 ≤ a+b+c by linarith) h 3
  linarith only [h1,h2,h3]

theorem gm2 {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 2*z) :
    a*b ≤ z^2 := by
  linarith only [sq_nonneg (a-b), pow_le_pow_left₀ (add_nonneg ha hb) h 2]

theorem triple_scalar {c v d : ℝ}
    (hd : 0 ≤ d) (h1 : d ≤ 1/3)
    (hc : (c = 1/2 ∧ v = 7/6) ∨ (c = 3/2 ∧ v = 8/3)) :
    (1-c*d/3)^3 + ((1-c*d/3)/3 + 2/27)*(v*d) ≤ 1 - d/100 := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    linarith only [hd,pow_nonneg hd 3,mul_le_mul_of_nonneg_left h1 hd]

theorem triple_budget {f p : W → ℝ} (c v : ℝ)
    (hc : (c = 1/2 ∧ v = 7/6) ∨ (c = 3/2 ∧ v = 8/3))
    (h : ∀ x, f x ≤ (1-c*T.loss/3 + p x/3)^3)
    (hp : ∀ x, |p x| ≤ 2) (hm : T.avg p ≤ 0) (hs : T.sq p ≤ v*T.loss) :
    T.avg f ≤ T.limit := by
  let a := 1-c*T.loss/3
  have h0 : 0 ≤ a := by
    dsimp [a]
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith [T.loss_le]
  have hu (x : W) : f x ≤ a^3 + a^2 * p x + (a/3+2/27)*(p x)^2 := by
    have hx : f x ≤ (a + p x/3)^3 := h x
    linarith only [hx,mul_le_mul_of_nonneg_right (abs_le.mp (hp x)).2 (sq_nonneg (p x))]
  have he := T.avg_le hu
  rw [avg_add,avg_add,avg_const,avg_mul,avg_mul,← sq_eq] at he
  refine le_trans ?_ T.limit_lower
  apply le_trans _ (triple_scalar T.loss_pos T.loss_le hc)
  change T.avg f ≤ a^3 + (a/3+2/27)*(v*T.loss)
  linarith only [he,mul_le_mul_of_nonneg_left hm (sq_nonneg a),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ a/3+2/27 by linarith)]

theorem pair_budget {f p : W → ℝ}
    (h : ∀ x, f x ≤ (1-T.loss/4 + p x/2)^2)
    (hm : T.avg p ≤ 0) (hs : T.sq p ≤ (4/3)*T.loss) :
    T.avg f ≤ T.limit := by
  let a := 1-T.loss/4
  have hu (x : W) : f x ≤ a^2 + a * p x + (1/4)*(p x)^2 := by
    have hx : f x ≤ (a + p x/2)^2 := h x
    linarith only [hx]
  have he := T.avg_le hu
  rw [avg_add,avg_add,avg_const,avg_mul,avg_mul,← sq_eq] at he
  have h0 : 0 ≤ a := by dsimp [a]; linarith [T.loss_le]
  have hp := mul_le_mul_of_nonneg_left hm h0
  dsimp [a] at he hp
  nlinarith [T.loss_le,T.loss_pos,T.limit_lower]

def tilt (s : Finset ℕ) (r : ℝ) : W → ℝ := fun x => r*T.mix s T.height x

theorem tilt_le (s : Finset ℕ) {r : ℝ} (hr : |r| = 1) (x : W) : |T.tilt s r x| ≤ 2 := by
  rw [tilt, abs_mul, hr, one_mul]
  exact T.mix_le s x

theorem tilt_sq (s : Finset ℕ) {r : ℝ} (hr : |r| = 1) :
    T.sq (T.tilt s r) = T.sq (T.mix s T.height) := by
  rw [sq_eq,sq_eq]
  have he : r^2 = 1 := by rw [← sq_abs,hr,one_pow]
  simp only [tilt,mul_pow,he,one_mul]

theorem tilt_avg (s : Finset ℕ) (r : ℝ) :
    T.avg (T.tilt s r) = r*T.avg (T.mix s T.height) := T.avg_mul r _

def spectrum : List ℕ → Finset ℕ
  | [] => ∅
  | a :: l => range (a+1) \ spectrum l

theorem spec_lt {l : List ℕ} {a : ℕ} (h : ∀ b ∈ l, a > b) : spectrum l ⊆ range (a+1) := by
  cases l with
  | nil => simp [spectrum]
  | cons b l =>
    have hb := h b List.mem_cons_self
    exact (sdiff_subset).trans (range_mono (by omega : b+1 ≤ a+1))

theorem spec_even (l : List ℕ) : 0 ∈ spectrum l ↔ Odd l.length := by
  induction l with
  | nil => simp [spectrum]
  | cons a l ih => simp [spectrum,ih,Nat.odd_add_one]

theorem tilt_cons {l : List ℕ} {a : ℕ} (h : ∀ b ∈ l, a > b) (r : ℝ) (x : W) :
    T.tilt (spectrum (a::l)) r x =
      r*T.tail (a+1) x + T.tilt (spectrum l) (-r) x := by
  have hu : T.mix (spectrum (a::l)) T.height + T.mix (spectrum l) T.height =
      T.tail (a+1) := sum_sdiff (spec_lt h)
  have he := congrFun hu x
  rw [Pi.add_apply] at he
  unfold tilt
  rw [← he]
  ring

def alt (r : ℝ) : List ℕ → ℕ → ℝ
  | [], _ => r
  | a :: l, n => if n = a then r else alt (-r) l n

def fees (T : Host W) (r : ℝ) : List ℕ → W → ℝ
  | [] => 0
  | a :: l => T.cost a r + fees T (-r) l

def stack (T : Host W) (r : ℝ) : List ℕ → W → ℝ
  | [] => 1
  | a :: l => T.step r (T.path a) * stack T (-r) l

theorem alt_sign {r : ℝ} (hr : |r| = 1) (l : List ℕ) (n : ℕ) :
    |alt r l n| = 1 := by
  induction l generalizing r with
  | nil => exact hr
  | cons a l ih =>
    rw [alt]
    split
    · exact hr
    exact ih (by rwa [abs_neg])

theorem stack_list (r : ℝ) {l : List ℕ} (hl : l.Pairwise (· > ·)) (x : W) :
    T.stack r l x = (l.map (fun n => T.step (alt r l n) (T.path n) x)).prod := by
  induction l generalizing r with
  | nil => simp [stack]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    rw [stack, Pi.mul_apply, ih (-r) hl, List.map_cons,List.prod_cons,
      show alt r (a::l) a = r by simp [alt]]
    congr 2
    exact List.map_congr_left (fun n hn => by simp [alt,(ha n hn).ne])

theorem fees_pos {r : ℝ} (hr : |r| = 1) (l : List ℕ) : 0 ≤ T.fees r l := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [fees]
    exact add_nonneg (T.cost_pos a hr.le) (ih (by rwa [abs_neg]))

theorem stack_exp {r : ℝ} (hr : |r| = 1) {l : List ℕ} (hl : l.Pairwise (· > ·)) (x : W) :
    T.stack r l x ≤ Real.exp (T.tilt (spectrum l) r x - T.fees r l x) := by
  induction l generalizing r with
  | nil => simp [stack, tilt, spectrum, mix_zero, fees]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    have splitCost (a b c d : ℝ) : a+b-(c+d) = (a-c)+(b-d) := by ring
    rw [stack, Pi.mul_apply, T.tilt_cons ha, fees, Pi.add_apply, splitCost, Real.exp_add]
    have he := Real.add_one_le_exp (r*T.tail (a+1) x - T.cost a r x)
    apply le_trans (mul_le_mul_of_nonneg_left (ih (by rwa [abs_neg]) hl)
      (show 0 ≤ T.step r (T.path a) x from T.step_nonneg hr.le (T.path_pos a) x))
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [cost_eval] at he ⊢
    linarith

theorem fees_big {r : ℝ} (hr : |r| = 1) {l : List ℕ} (hl : l.Pairwise (· > ·))
    (h : 5 ≤ l.length) (x : W) : 3*T.loss ≤ T.fees r l x := by
  match l with
  | a::b::c::d::e::t =>
    simp only [List.pairwise_cons,List.forall_mem_cons] at hl
    have ha : a > b := hl.1.1
    have hb : b > c := hl.2.1.1
    have hc : c > d := hl.2.2.1.1
    have hd : d > e := hl.2.2.2.1.1
    have ht : 0 ≤ T.fees (-r) (d::e::t) x := T.fees_pos (by rwa [abs_neg]) _ x
    rw [fees,fees,fees,neg_neg,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    linarith [T.cost_three_legs hr.le ha hb (by omega) x]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at h

end Host
end
end Spiders

/-!
For unequal arms use alternating signs in decreasing length order.
All signs are fixed before quantifying over the host.
-/
namespace Spiders
open Finset
noncomputable section

variable {W : Type} [Fintype W]

namespace Host
variable (T : Host W)

theorem many {l : List ℕ} (hl : l.Pairwise (· > ·)) (hn : 5 ≤ l.length)
    {r : ℝ} (hr : |r| = 1) (hm : T.avg (T.tilt (spectrum l) r) ≤ 0) :
    T.avg (T.stack r l) ≤ T.limit := by
  refine T.exp_budget 3 (8/3) le_rfl (by norm_num) ?_ (T.tilt_le _ hr) hm ?_
  · intro x
    exact (T.stack_exp hr hl x).trans
      (Real.exp_le_exp.mpr (sub_le_sub_left (T.fees_big hr hl hn x) _))
  rw [tilt_sq _ _ hr]
  exact T.sq_mask _ _

theorem four {a b c d : ℕ} (hl : [a,b,c,d].Pairwise (· > ·))
    {r : ℝ} (hr : |r| = 1) (hm : T.avg (T.tilt (spectrum [a,b,c,d]) r) ≤ 0) :
    T.avg (T.stack r [a,b,c,d]) ≤ T.limit := by
  refine T.exp_budget (3/2) (4/3) (by norm_num) (by norm_num) ?_ (T.tilt_le _ hr) hm ?_
  · intro x
    apply (T.stack_exp hr hl x).trans
    apply Real.exp_le_exp.mpr
    apply sub_le_sub_left
    simp only [List.pairwise_cons,List.forall_mem_cons] at hl
    have ha : a > b := hl.1.1
    have hb : b > c := hl.2.1.1
    have hc : c > d := hl.2.2.1.1
    have ht : 0 ≤ T.fees r [c,d] x := T.fees_pos hr _ x
    rw [fees,fees,neg_neg,Pi.add_apply,Pi.add_apply]
    linarith [T.cost_pair_light hr.le ha (by omega) x]
  rw [tilt_sq _ _ hr]
  apply T.sq_skip
  rw [spec_even]
  simp only [List.length_cons,List.length_nil]
  decide

theorem three_bound {a b c : ℕ} (hl : [a,b,c].Pairwise (· > ·))
    {r : ℝ} (hr : |r| = 1) (x : W) (u : ℝ)
    (hu : u*T.loss ≤ T.cost a r x + T.cost b (-r) x) :
    T.stack r [a,b,c] x ≤ (1-u*T.loss/3 + T.tilt (spectrum [a,b,c]) r x/3)^3 := by
  obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
  obtain ⟨hb,hl⟩ := List.pairwise_cons.mp hl
  obtain ⟨hc,_⟩ := List.pairwise_cons.mp hl
  simp only [stack,Pi.mul_apply,mul_one,neg_neg]
  refine gm3 (T.step_nonneg hr.le (T.path_pos a) x)
    (T.step_nonneg (by rw [abs_neg,hr]) (T.path_pos b) x)
    (T.step_nonneg hr.le (T.path_pos c) x) ?_
  rw [T.tilt_cons ha,T.tilt_cons hb,T.tilt_cons hc,neg_neg]
  have hz : T.tilt (spectrum []) (-r) x = 0 := by simp [tilt,spectrum,mix_zero]
  have h0 : 0 ≤ T.cost c r x := T.cost_pos c hr.le x
  rw [cost_eval,cost_eval] at hu
  rw [cost_eval] at h0
  linarith

theorem three {a b c : ℕ} (hl : [a,b,c].Pairwise (· > ·))
    {r : ℝ} (hr : |r| = 1) (hm : T.avg (T.tilt (spectrum [a,b,c]) r) ≤ 0) :
    T.avg (T.stack r [a,b,c]) ≤ T.limit := by
  have ha := hl
  simp only [List.pairwise_cons,List.forall_mem_cons] at ha
  have hab : a > b := ha.1.1
  have hbc : b > c := ha.2.1.1
  by_cases hj : 2 ≤ b
  · refine T.triple_budget (3/2) (8/3) (Or.inr ⟨rfl,rfl⟩)
      (fun x => T.three_bound hl hr x _ (T.cost_pair_light hr.le hab hj x))
      (T.tilt_le _ hr) hm ?_
    rw [tilt_sq _ _ hr]
    exact T.sq_mask _ _
  have hb : b = 1 := by omega
  have hc : c = 0 := by omega
  subst b c
  refine T.triple_budget (1/2) (7/6) (Or.inl ⟨rfl,rfl⟩) ?_ (T.tilt_le _ hr) hm ?_
  · intro x
    apply T.three_bound hl hr
    have hh : 0 ≤ T.cost 1 (-r) x := T.cost_pos _ (by rw [abs_neg,hr]) x
    linarith [T.cost_point hr.le (n:=a) (by omega) x]
  rw [T.tilt_sq _ hr]
  apply T.sq_hole _ (a-2)
  · simp [spectrum]
  · simp [spectrum]
  ext i
  simp only [mem_dropBit, spectrum,mem_sdiff,mem_range, notMem_empty]
  omega

theorem two {a b : ℕ} (hl : [a,b].Pairwise (· > ·)) (ha : 2 ≤ a)
    {r : ℝ} (hr : |r| = 1) (hm : T.avg (T.tilt (spectrum [a,b]) r) ≤ 0) :
    T.avg (T.stack r [a,b]) ≤ T.limit := by
  refine T.pair_budget ?_ hm ?_
  · intro x
    obtain ⟨hu,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨hv,_⟩ := List.pairwise_cons.mp hl
    simp only [stack,Pi.mul_apply,mul_one]
    refine gm2 (T.step_nonneg hr.le (T.path_pos a) x)
      (T.step_nonneg (by rw [abs_neg,hr]) (T.path_pos b) x) ?_
    rw [T.tilt_cons hu,T.tilt_cons hv,neg_neg]
    have hz : T.tilt (spectrum []) r x = 0 := by simp [tilt,spectrum,mix_zero]
    have h1 := T.cost_point hr.le ha x
    have h0 : 0 ≤ T.cost b (-r) x := T.cost_pos b (by rw [abs_neg,hr]) x
    rw [cost_eval] at h0 h1
    linarith
  rw [T.tilt_sq _ hr]
  apply T.sq_skip
  rw [spec_even]
  simp only [List.length_cons,List.length_nil]
  decide

def longList (l : List ℕ) : Prop := 2 ≤ l.length ∨ ∃ n ∈ l, 0 < n

theorem distinct (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    ∃ r : ℝ, |r| = 1 ∧ ∀ {V : Type} [Fintype V] (U : Host V),
      U.avg (U.stack r l) ≤ 1 ∧ (longList l → U.avg (U.stack r l) ≤ U.limit) := by
  by_cases h0 : l = []
  · subst l
    refine ⟨1,abs_one,?_⟩
    intro V inst U
    simp [stack,longList]
  by_cases h1 : ∃ a, l = [a]
  · obtain ⟨a,rfl⟩ := h1
    refine ⟨1,abs_one,?_⟩
    intro V inst U
    rw [show U.stack 1 [a] = U.path (a+1) by simp [stack, path_succ]]
    refine ⟨U.avg_path _, ?_⟩
    intro h
    simp [longList] at h
    linarith [U.path_long (n:=a+1) (by omega), U.limit_lower,U.loss_pos]
  by_cases h2 : l = [1,0]
  · subst l
    refine ⟨1,abs_one,?_⟩
    intro V inst U
    have h : U.avg (U.stack 1 [1,0]) ≤ U.limit := by
      simp only [stack,mul_one]
      exact U.short_pair
    exact ⟨h.trans U.limit_le,fun _ => h⟩
  obtain ⟨r,hr,hs⟩ := uniform_avg (spectrum l)
  refine ⟨r,hr,?_⟩
  intro V inst U
  have hm : U.avg (U.tilt (spectrum l) r) ≤ 0 := (U.tilt_avg _ _).le.trans (hs U)
  suffices h : U.avg (U.stack r l) ≤ U.limit from ⟨h.trans U.limit_le,fun _ => h⟩
  match l with
  | [] => contradiction
  | [a] => exact (h1 ⟨a,rfl⟩).elim
  | [a,b] =>
    apply U.two hl _ hr hm
    simp at hl h2
    omega
  | [a,b,c] => exact U.three hl hr hm
  | [a,b,c,d] => exact U.four hl hr hm
  | a::b::c::d::e::t => exact U.many hl (by simp) hr hm

end Host
end
end Spiders

/-!
The weighted tournament anti-Sidorenko inequality for arbitrary subdivisions
of stars. An arm consists of one free initial edge and a directed tail.
Its parameter is the length of the tail, which can be zero.
-/
namespace Spiders
open Finset
noncomputable section

variable {W : Type} [Fintype W]

namespace Host
variable (T : Host W)

variable {ι : Type}

def legs (I : Finset ι) (l : ι → ℕ) (s : ι → ℝ) (x : W) :=
  ∏ i ∈ I, T.step (s i) (T.path (l i)) x

def substantial (I : Finset ι) (l : ι → ℕ) := 2 ≤ I.card ∨ ∃ i ∈ I, 0 < l i

def suitable (I : Finset ι) (l : ι → ℕ) (s : ι → ℝ) : Prop :=
  (∀ i, |s i| = 1) ∧ ∀ {V : Type} [Fintype V] (U : Host V),
    U.avg (U.legs I l s) ≤ 1 ∧ (substantial I l → U.avg (U.legs I l s) ≤ U.limit)

theorem lengths_distinct (I : Finset ι) (l : ι → ℕ) (hi : Set.InjOn l I) :
    ∃ s, suitable I l s := by
  let L := (I.image l).sort (· ≥ ·)
  have hl : L.Pairwise (· > ·) := List.sortedGT_iff_pairwise.mp (sortedGT_sort _)
  obtain ⟨r,hr,hs⟩ := distinct L hl
  refine ⟨fun i => alt r L (l i), fun i => alt_sign hr L (l i), ?_⟩
  intro V inst U
  have he : U.legs I l (fun i => alt r L (l i)) = U.stack r L := by
    ext x
    rw [U.stack_list _ hl]
    let f (n : ℕ) := U.step (alt r L n) (U.path n) x
    rw [← List.prod_toFinset f (show L.Nodup from sort_nodup _ _)]
    dsimp only [L]
    rw [sort_toFinset,prod_image hi]
    rfl
  rw [he]
  refine ⟨(hs U).1, fun h => (hs U).2 ?_⟩
  rcases h with h | ⟨i,hi,hp⟩
  · left
    simpa [L,card_image_of_injOn hi] using h
  right
  exact ⟨l i,(mem_sort _).mpr (mem_image_of_mem l hi),hp⟩

theorem legs_pos (I : Finset ι) (l : ι → ℕ) {s : ι → ℝ} (hs : ∀ i, |s i| = 1) (x : W) :
    0 ≤ T.legs I l s x :=
  prod_nonneg fun i _ => T.step_nonneg (hs i).le (T.path_pos (l i)) x

theorem short_legs (I : Finset ι) (l : ι → ℕ) (ht : ¬substantial I l) :
    ∃ r : ℝ, (r = 0 ∨ r = -1) ∧ ∀ {V : Type} [Fintype V] (U : Host V),
        U.legs I l (fun _ => -1) = U.step r 1 := by
  by_cases h : I = ∅
  · refine ⟨0,Or.inl rfl,?_⟩
    intro V inst U
    ext x
    simp [h,legs,step_one]
  have hc : I.card = 1 := by
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have hle : ¬2 ≤ I.card := fun hx => ht (Or.inl hx)
    omega
  obtain ⟨i,rfl⟩ := card_eq_one.mp hc
  have hi : l i = 0 :=
    Nat.eq_zero_of_not_pos (fun hp => ht (Or.inr ⟨i,mem_singleton_self i,hp⟩))
  refine ⟨-1,Or.inr rfl,?_⟩
  intro V inst U
  ext x
  simp [legs,hi,path_zero]

theorem add_twins [DecidableEq ι] (I : Finset ι) (l : ι → ℕ) (a b : ι)
    (ha : a ∉ I) (hb : b ∉ I) (hne : a ≠ b) (he : l a = l b)
    (s : ι → ℝ) (hs : ∀ i, |s i| = 1)
    (hc : ∀ {V : Type} [Fintype V] (U : Host V),
      U.avg (fun x => U.legs I l s x *
        (U.step 1 (U.path (l a)) x * U.step (-1) (U.path (l a)) x)) ≤ U.limit) :
    ∃ u, suitable (insert a (insert b I)) l u := by
  let u := fun i => if i = a then (1:ℝ) else if i = b then -1 else s i
  refine ⟨u,fun i => ?_,?_⟩
  · unfold u
    split
    · exact abs_one
    split
    · simp
    exact hs i
  intro V inst U
  suffices H : U.avg (U.legs (insert a (insert b I)) l u) ≤ U.limit from
    ⟨H.trans U.limit_le,fun _ => H⟩
  refine le_trans (U.avg_le ?_) (hc U)
  intro x
  have ht : U.legs I l u x = U.legs I l s x := by
    apply prod_congr rfl
    intro i hi
    simp [u,show i ≠ a from fun h => ha (h ▸ hi),show i ≠ b from fun h => hb (h ▸ hi)]
  unfold legs at ht ⊢
  rw [prod_insert (by simp [ha,hne]),prod_insert hb,ht,he,
    show u a = 1 by simp [u],show u b = -1 by simp [u,hne.symm]]
  exact le_of_eq (by ring)

theorem spider (I : Finset ι) (l : ι → ℕ) : ∃ s, suitable I l s := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hi : Set.InjOn l I
    · exact lengths_distinct I l hi
    unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨a,ha,b,hb,he,hne⟩ := hi
    change a ∈ I at ha
    change b ∈ I at hb
    let J := (I.erase a).erase b
    have ha' : a ∉ J := by simp [J]
    have hb' : b ∉ J := by simp [J]
    have eq : insert a (insert b J) = I := by
      rw [show insert b J = I.erase a from insert_erase (mem_erase.mpr ⟨hne.symm,hb⟩),
        insert_erase ha]
    have sub : J ⊂ I := ssubset_iff_of_subset ((erase_subset _ _).trans (erase_subset _ _))
      |>.mpr ⟨a,ha,ha'⟩
    rw [← eq]
    by_cases ht : substantial J l
    · obtain ⟨s,hs,hc⟩ := ih J sub
      refine add_twins J l a b ha' hb' hne he s hs ?_
      intro V inst U
      refine le_trans (U.avg_le ?_) ((hc U).2 ht)
      intro x
      exact mul_le_of_le_one_right (U.legs_pos J l hs x) (U.opposite_le _ x)
    obtain ⟨r,hr,h⟩ := short_legs J l ht
    refine add_twins J l a b ha' hb' hne he (fun _ => -1) (by simp) ?_
    intro V inst U
    rw [h U]
    exact U.opposite_avg (l a) hr

end Host
end
end Spiders

theorem Conjectures.MathEncyclopedia.SpiderStability : (by
  classical
  exact ∀ (ι : Type) [Fintype ι] (l : ι → ℕ),
    ∃ s : ι → ℝ, (∀ i, |s i| = 1) ∧
    ∀ (W : Type) [Fintype W] (w : W → ℝ), (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
    ∀ k : W → W → ℝ, (∀ x y, k x y = -k y x) → (∀ x y, |k x y| ≤ 1) →
    let U := fun (r : ℝ) (f : W → ℝ) (x : W) =>
      (∑ y, w y * f y) + r * ∑ y, w y * (k x y * f y)
    let δ := ∑ x, w x * (∑ y, w y * k x y)^2
    let D := ∑ x, w x * ∏ i, U (s i) ((U 1)^[l i] 1) x
    D ≤ 1 ∧ ((2 ≤ Fintype.card ι ∨ ∃ i, 0 < l i) → D ≤ 1 - δ^2/100)) := by
  intro ι _ l
  obtain ⟨s,hs,h⟩ := Spiders.Host.spider Finset.univ l
  refine ⟨s,hs,?_⟩
  intro W _ w hw hm k hk hb U δ D
  let T : Spiders.Host W := ⟨w,hw,hm,k,hk,hb⟩
  have hδ : T.loss = δ := by
    rw [Spiders.Host.loss,T.sq_eq]
    change T.avg _ = T.avg (fun x => (T.avg (T.k x))^2)
    simp only [T.height_eval]
  change D ≤ 1 ∧ _
  refine ⟨(h T).1, fun ht => ?_⟩
  rw [← hδ]
  exact (h T).2 (by simpa [Spiders.Host.substantial] using ht)
