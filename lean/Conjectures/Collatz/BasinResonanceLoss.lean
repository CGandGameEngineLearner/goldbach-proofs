import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

open Finset
noncomputable section
namespace Resonance

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def atT (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def q (h x : ℕ) := ∑ i ∈ range h, atT i x % 2
def first (x t k : ℕ) := atT k x = t ∧ ∀ j : ℕ, j < k → atT j x ≠ t
def tag (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0
def cnt (n : ℕ) (p : ℕ → Prop) :=
  (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (range n)).card

lemma tag_bounds (P : Prop) : 0 ≤ tag P ∧ tag P ≤ 1 := by
  unfold tag;split <;> norm_num
lemma sum_tag (n : ℕ) (p : ℕ → Prop) :
    (cnt n p : ℝ) = ∑ i ∈ range n, tag (p i) := by
  classical
  rw [cnt,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold tag
  split_ifs <;> simp

lemma after (j h x : ℕ) : atT (h+j) x = atT j (atT h x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

def reaches (x t : ℕ) := ∃ k, atT k x = t
def time (x t : ℕ) : ℕ := by
  classical
  exact if h : reaches x t then Nat.find (show ∃ k, atT k x = t from h) else 0
def score (z w : ℂ) (t x : ℕ) : ℂ := by
  classical
  exact if reaches x t then z^(time x t) * w^(q (time x t) x) else 0
def Jsum (z w : ℂ) (t X : ℕ) := ∑ i ∈ range X, score z w t (i+1)
lemma first_time {x t : ℕ} (h : reaches x t) : first x t (time x t) := by
  classical
  unfold time
  rw [dite_eq_left h]
  exact ⟨Nat.find_spec (show ∃ k, atT k x = t from h),
    fun _ u => Nat.find_min (show ∃ k, atT k x = t from h) u⟩

def angle (a : ℝ) := Complex.exp (a * Complex.I)

lemma mag (x : ℝ) : ‖angle x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_pow (a : ℝ) (n : ℕ) : angle ((n:ℝ)*a) = (angle a)^n := by
  unfold angle
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

def F (t X : ℕ) : ℝ := cnt X fun i => reaches (i+1) t
def low (S : Finset ℕ) (h : ℕ) : ℝ := (S.filter (fun x => x ≤ 2^h)).card
def roots (S : Finset ℕ) :=
  (S.filter (fun y => ¬ ∃ x ∈ S, T x = y)).card
def thin := ∃ r C : ℝ, 1 < r ∧ r < 2 ∧ 0 < C ∧ ∀ S : Finset ℕ,
  (∀ x ∈ S, 0 < x) → roots S ≤ 1 → ∀ h : ℕ,
   low S h ≤ C * r^h + (h:ℝ)*((h:ℝ)+1)

lemma step_pos {x : ℕ} (h : 0 < x) : 0 < T x := by unfold T;split <;> omega
lemma pos {x : ℕ} (h : 0 < x) (k : ℕ) : 0 < atT k x := by
  induction k with
  | zero => exact h
  | succ k ih => exact step_pos ih

def visits (k x : ℕ) := (range k).image (fun i => atT i x)

lemma single_root (k x : ℕ) : roots (visits k x) ≤ 1 := by
  classical
  let S := visits k x
  have h : S.filter (fun y => ¬ ∃ z ∈ S, T z = y) ⊆ {x} := by
    intro y hy
    obtain ⟨h,n⟩ := mem_filter.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    cases i with
    | zero => exact mem_singleton.mpr rfl
    | succ i =>
      exact (n ⟨atT i x,mem_image.mpr ⟨i,mem_range.mpr
        (Nat.lt_of_succ_lt (mem_range.mp hi)),rfl⟩,rfl⟩).elim
  exact (card_le_card h).trans (card_singleton x).le

lemma inject {k t x : ℕ} (f : first x t k) :
    Set.InjOn (fun i => atT i x) (range k) := by
  have e (i j : ℕ) (hi : i < j) (hj : j < k) (w : atT i x = atT j x) : False := by
    apply f.2 (i+(k-j)) (by omega)
    rw [after,w,← after,Nat.add_sub_of_le hj.le,f.1]
  intro i hi j hj eq
  by_contra n
  rcases lt_or_gt_of_ne n with v|v
  · exact e i j v (mem_range.mp hj) eq
  · exact e j i v (mem_range.mp hi) eq.symm

def cost (x k : ℕ) := ∑ i ∈ range k, 1 / (atT i x : ℝ)
lemma visit_sum {x t k : ℕ} (f : first x t k) :
    cost x k = ∑ y ∈ visits k x, 1 / (y:ℝ) := by
  unfold cost visits
  rw [sum_image (inject f)]

lemma by_height (S : Finset ℕ) (hs : ∀ x ∈ S, 0 < x) :
    ∃ H : ℕ, ∑ y ∈ S, 1/(y:ℝ) ≤ ∑ h ∈ range H, 2 * low S h / (2:ℝ)^h := by
  let j := fun y : ℕ => Nat.log 2 y + 1
  let H := S.sup j + 1
  let f := fun y h : ℕ => if y ≤ 2^h then 2/(2:ℝ)^h else 0
  have key (y : ℕ) (hy : y ∈ S) : 1 / (y:ℝ) ≤ ∑ h ∈ range H, f y h := by
    have h₁ := hs y hy
    have h₂ : y ≤ 2^(j y) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) y).le
    have h₃ : 2^(j y) ≤ 2*y := by
      unfold j
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 h₁.ne')
    have mem : j y ∈ range H := mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=j) hy))
    apply le_trans _ (single_le_sum (f:=f y) (fun h _ => by unfold f;split <;> positivity) mem)
    dsimp only [f]
    rw [ite_eq_left h₂,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast h₃
  refine ⟨H,(sum_le_sum key).trans ?_⟩
  rw [sum_comm]
  refine sum_le_sum fun h _ => ?_
  unfold f low
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Resonance
end

open Finset
noncomputable section
namespace Resonance

def reserve (r C : ℝ) (n : ℕ) :=
  (4*C*r^n/(2-r) + 4*(n:ℝ)^2 + 12*n + 16) / 2^n

lemma tail (r C : ℝ) (hr : 1 < r) (h : r < 2) (hc : 0 < C) (n : ℕ) :
    0 < reserve r C n := by
  have a := sub_pos.mpr h
  have b := zero_lt_one.trans hr
  unfold reserve
  positivity

lemma telesc (r C : ℝ) (h : r < 2) (n : ℕ) :
    2 * (C * r^n + (n:ℝ)*((n:ℝ)+1)) / 2^n = reserve r C n - reserve r C (n+1) := by
  have u : 0 < 2-r := sub_pos.mpr h
  unfold reserve
  rw [pow_succ,pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma total (s : thin) : ∃ A : ℝ, 0 < A ∧ ∀ x t k : ℕ, 0 < x → first x t k → cost x k ≤ A := by
  obtain ⟨r,C,hr,h,hc,z⟩ := s
  refine ⟨reserve r C 0,tail r C hr h hc _,fun x t k hx f => ?_⟩
  have a : ∀ y ∈ visits k x, 0 < y := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact pos hx i
  have b := z _ a (single_root k x)
  obtain ⟨H,w⟩ := by_height _ a
  rw [visit_sum f]
  apply w.trans
  have bd : ∑ i ∈ range H, 2 * low (visits k x) i / (2:ℝ)^i ≤
      reserve r C 0 - reserve r C H := by
    rw [← sum_range_sub' (reserve r C)]
    refine sum_le_sum fun i _ => ?_
    rw [← telesc r C h]
    gcongr
    exact b i
  exact bd.trans (sub_le_self _ (tail r C hr h hc _).le)

def defect (x k : ℕ) := (k:ℝ)*Real.log 2 - (q k x:ℝ)*Real.log 3 +
  Real.log (atT k x) - Real.log x
def term (y : ℕ) := Real.log 2 - ((y % 2:ℕ):ℝ)*Real.log 3 +
  Real.log (T y) - Real.log y

lemma term_bd {y : ℕ} (h : 0 < y) : 0 ≤ term y ∧ term y ≤ 1 / (y:ℝ) := by
  have a : (0:ℝ) < y := Nat.cast_pos.mpr h
  have b : (0:ℝ) < T y := Nat.cast_pos.mpr (step_pos h)
  unfold term
  by_cases e : y % 2 = 0
  · have v : (2:ℝ)*T y = y := by exact_mod_cast (by unfold T;split <;> omega : 2*T y = y)
    rw [e,Nat.cast_zero,zero_mul,sub_zero,← Real.log_mul (by norm_num) b.ne',v,sub_self]
    constructor <;> positivity
  have e' : y % 2 = 1 := by omega
  have v : (2:ℝ)*T y = 3*y+1 := by exact_mod_cast (by unfold T;split <;> omega : 2*T y = 3*y+1)
  have h₂ : (0:ℝ) < 3*y := by positivity
  have ratio : Real.log 2 - Real.log 3 + Real.log (T y) - Real.log y =
      Real.log (1+1/(3*(y:ℝ))) := by
    rw [show 1+1/(3*(y:ℝ)) = (2*T y)/(3*y:ℝ) by rw [v];field_simp,
      Real.log_div (by positivity) h₂.ne',Real.log_mul (by norm_num) b.ne',
      Real.log_mul (by norm_num) a.ne']
    ring
  rw [e',Nat.cast_one,one_mul,ratio]
  refine ⟨Real.log_nonneg (by linarith only [one_div_pos.mpr h₂]),?_⟩
  have r := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+1/(3*y:ℝ))
  have q := one_div_le_one_div_of_le a (by linarith only [a] : (y:ℝ) ≤ 3*y)
  linarith only [r,q]

lemma defect_bounds {x : ℕ} (hx : 0 < x) (k : ℕ) :
    0 ≤ defect x k ∧ defect x k ≤ cost x k := by
  induction k with
  | zero => simp [defect,atT,q,cost]
  | succ k ih =>
    have e : defect x (k+1) = defect x k + term (atT k x) := by
      unfold defect term q
      rw [sum_range_succ,show atT (k+1) x = T (atT k x) from rfl]
      push_cast
      ring
    have w := term_bd (pos hx k)
    rw [e,cost,sum_range_succ]
    unfold cost at ih
    constructor <;> linarith only [ih,w]

end Resonance
end

open Finset
noncomputable section
namespace Resonance

def gap (X i : ℕ) := Real.log X - Real.log i
def primitive (X i : ℕ) := (i:ℝ)*((gap X i)^2 + 2*gap X i + 2)
lemma gap_nn {X i : ℕ} (hi : 0 < i) (le : i ≤ X) : 0 ≤ gap X i :=
  sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr le))

lemma inc (X i : ℕ) (hi : i < X) :
    (gap X (i+1))^2 ≤ primitive X (i+1) - primitive X i := by
  have d := gap_nn (Nat.succ_pos i) hi
  by_cases e : i = 0
  · subst i
    unfold primitive
    norm_num at d ⊢
    linarith only [d]
  have ip : (0:ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
  have le : 1 ≤ (i+1:ℝ)/i := (one_le_div ip).mpr (by linarith)
  let s := Real.log ((i+1:ℝ)/i)
  have sp : 0 ≤ s := Real.log_nonneg le
  have h₁ : (i:ℝ)*s ≤ 1 := by
    have h := (le_div_iff₀ ip).mp
      (show s+1 ≤ ((i:ℝ)+1)/i by
        have z := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le le)
        unfold s;linarith only [z])
    linarith only [h]
  have h₂ : (i:ℝ)*(2*s+s^2) ≤ 2 := by
    have u : Real.exp s = ((i:ℝ)+1)/i := Real.exp_log (zero_lt_one.trans_le le)
    have w := Real.quadratic_le_exp_of_nonneg sp
    rw [u,le_div_iff₀ ip] at w
    linarith only [w]
  have r : gap X i = gap X (i+1) + s := by
    unfold gap s
    rw [Nat.cast_add,Nat.cast_one,Real.log_div (by positivity) ip.ne']
    ring
  have z := mul_le_mul_of_nonneg_left h₁ d
  unfold primitive
  rw [r,Nat.cast_add,Nat.cast_one]
  linarith only [z,h₂]

lemma moment (X : ℕ) : ∑ i ∈ range X, (gap X (i+1))^2 ≤ 2*(X:ℝ) := by
  have h := sum_le_sum (s:=range X) (fun i hi => inc X i (mem_range.mp hi))
  rw [sum_range_sub] at h
  have u : primitive X 0 = 0 := by simp [primitive]
  have v : primitive X X = 2*X := by simp [primitive,gap,mul_comm]
  rwa [v,u,sub_zero] at h

def shift (k x t X : ℕ) :=
  (k:ℝ)*Real.log 2 - (q k x:ℝ)*Real.log 3 - (Real.log X-Real.log t)
lemma shift_sq {x k t X : ℕ} {A : ℝ} (hx : 0 < x) (le : x ≤ X)
    (f : first x t k) (bd : cost x k ≤ A) :
    (shift k x t X)^2 ≤ A^2 + (gap X x)^2 := by
  have w : shift k x t X = defect x k - gap X x := by
    unfold shift defect gap
    rw [f.1]
    ring
  rw [w]
  have u := defect_bounds hx k
  have j := sq_le_sq₀ u.1 (u.1.trans (u.2.trans bd)) |>.mpr (u.2.trans bd)
  linarith only [j,mul_nonneg u.1 (gap_nn hx le)]

end Resonance
end

open Finset
noncomputable section
namespace Resonance

def rot (a : ℝ) (t X : ℕ) := angle (-a*(Real.log X-Real.log t))

lemma angle_sum (a b : ℝ) : angle a * angle b = angle (a+b) := by
  unfold angle
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

lemma align (a : ℝ) (x k t X : ℕ) :
    rot a t X * (angle (a*Real.log 2)^k * angle (-(a*Real.log 3))^(q k x)) =
      angle (a*shift k x t X) := by
  rw [rot,← phase_pow,← phase_pow,angle_sum,angle_sum]
  unfold shift
  congr 1
  ring

lemma each (a A : ℝ) (t X x : ℕ) (hx : 0 < x) (h : x ≤ X)
    (b : ∀ k, first x t k → cost x k ≤ A) :
    tag (reaches x t) - a^2/2 * (A^2+(gap X x)^2) ≤
      (rot a t X * score (angle (a*Real.log 2)) (angle (-(a*Real.log 3))) t x).re := by
  by_cases e : reaches x t
  · have f := first_time e
    have p := shift_sq hx h f (b _ f)
    rw [tag,ite_eq_left e,score,ite_eq_left e,align,angle,Complex.exp_ofReal_mul_I_re]
    have j := Real.one_sub_sq_div_two_le_cos (x:=a*shift (time x t) x t X)
    linarith only [j,mul_le_mul_of_nonneg_left p (sq_nonneg a)]
  · rw [tag,ite_eq_right e,score,ite_eq_right e,mul_zero,Complex.zero_re]
    exact sub_le_self _ (by positivity)

theorem lower (s : thin) : ∃ B : ℝ, 0 < B ∧ ∀ (a : ℝ) (t X : ℕ), 0 < t →
    F t X - B*a^2*X ≤
    ‖Jsum (angle (a*Real.log 2)) (angle (-(a*Real.log 3))) t X‖ := by
  obtain ⟨A,_,b⟩ := total s
  refine ⟨(A^2+2)/2,by positivity,fun a t X _ => ?_⟩
  let z := angle (a*Real.log 2)
  let w := angle (-(a*Real.log 3))
  have v : ∑ i ∈ range X, (tag (reaches (i+1) t) - a^2/2 * (A^2+(gap X (i+1))^2)) ≤
      ∑ i ∈ range X, (rot a t X * score z w t (i+1)).re := by
    exact sum_le_sum fun i hi => each _ _ _ _ _ (by omega) (mem_range.mp hi)
      (fun k f => b _ _ k (by omega) f)
  have fc : F t X = ∑ i ∈ range X, tag (reaches (i+1) t) := sum_tag _ _
  rw [sum_sub_distrib,← fc,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← Complex.re_sum,← mul_sum] at v
  have j := (Complex.re_le_norm _).trans (le_of_eq
    (show ‖rot a t X * Jsum z w t X‖ = ‖Jsum z w t X‖ by
      rw [norm_mul,rot,mag,one_mul]))
  apply le_trans _ (v.trans j)
  linarith only [mul_le_mul_of_nonneg_left (moment X) (sq_nonneg a)]

end Resonance
end

theorem Conjectures.Collatz.BasinResonanceLoss : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let angle : ℝ → ℂ := fun a => Complex.exp ((a : ℂ) * Complex.I); let u : ℕ → ℕ → ℕ := fun x t => if h : R x t then Nat.find (show ∃ k : ℕ, Tn k x = t from h) else 0; let J : ℂ → ℂ → ℕ → ℕ → ℂ := fun z w t X => ∑ i ∈ Finset.range X, if R (i + 1) t then z ^ (u (i + 1) t) * w ^ (q (u (i + 1) t) (i + 1)) else 0; (∃ r C : ℝ, 1 < r ∧ r < 2 ∧ 0 < C ∧ ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → (S.filter (fun y => ¬ ∃ x ∈ S, T x = y)).card ≤ 1 → ∀ h : ℕ, ((S.filter (fun x => x ≤ 2 ^ h)).card : ℝ) ≤ C * r ^ h + (h : ℝ) * ((h : ℝ) + 1)) → ∃ B : ℝ, 0 < B ∧ ∀ (a : ℝ) (t X : ℕ), 0 < t → F t X - B * a ^ 2 * X ≤ ‖J (angle (a * Real.log 2)) (angle (-(a * Real.log 3))) t X‖)) := by
  classical
  intro T Tn cnt R F q angle u J
  exact Resonance.lower
