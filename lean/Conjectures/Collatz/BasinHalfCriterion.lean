import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace BasinTests

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def atT (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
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

def basin (t x : ℕ) := ∃ k : ℕ, atT k x = t
def meet (x y : ℕ) := ∃ k, atT k x = atT k y
def ret (t p : ℕ) := 0 < p ∧ ∃ a : ℕ, atT (a+p) t = atT a t
def per (t p : ℕ) := (p = 0 ∧ ∀ d, ¬ret t d) ∨ (ret t p ∧ ∀ d < p, ¬ret t d)

lemma ret_from {t x u : ℕ} (ht : atT u x = t) (d : ℕ) : ret x d ↔ ret t d := by
  constructor
  · rintro ⟨v,a,e⟩
    refine ⟨v,a,?_⟩
    have h := congrArg (atT u) e
    rw [← after,← after,Nat.add_comm (a+d) u,Nat.add_comm a u,after (a+d) u,after a u,ht] at h
    exact h
  · rintro ⟨v,a,e⟩
    exact ⟨v,u+a,by rw [Nat.add_assoc,after (a+d),after a u x,ht,e]⟩

lemma per_from {t p x u : ℕ} (hp : per t p) (ht : atT u x = t) : per x p := by
  simp only [per,ret_from ht]
  exact hp

lemma choose_period (t : ℕ) : ∃ p b, per t p ∧ atT (b+p) t = atT b t := by
  classical
  by_cases e : ∃ p, ret t p
  · obtain ⟨b,hb⟩ := (Nat.find_spec e).2
    exact ⟨Nat.find e,b,Or.inr ⟨Nat.find_spec e,fun _ h => Nat.find_min e h⟩,hb⟩
  · exact ⟨0,0, Or.inl ⟨rfl,fun d h => e ⟨d,h⟩⟩,rfl⟩


def good (t : ℕ) := 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0
def F (t X : ℕ) : ℝ := cnt X fun i => basin t (i+1)
lemma nxt_pos {x : ℕ} (h : 0 < x) : 0 < T x := by unfold T;split <;> omega
lemma pos {x : ℕ} (h : 0 < x) (k : ℕ) : 0 < atT k x := by
  induction k with
  | zero => exact h
  | succ k ih => exact nxt_pos ih

lemma no_fix {x : ℕ} (h : 0 < x) : T x ≠ x := by unfold T;split <;> omega
lemma min_cycle {x p : ℕ} (hx : 0 < x) (hp : per x p) : p = 0 ∨ 2 ≤ p := by
  rcases hp with h|⟨⟨h,a,e⟩,_⟩
  · exact Or.inl h.1
  · by_cases z : p = 1
    · subst p
      exact (no_fix (pos hx a) e).elim
    · omega

lemma unit_odd (x : ℕ) (h : 0 < x) (u : x % 3 ≠ 0) : ∃ j, good (atT j x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases v : x % 2 = 1
    · exact ⟨0,h,v,u⟩
    have e : T x = x/2 := by unfold T;split <;> omega
    have nv : T x % 3 ≠ 0 := by rw [e]; omega
    obtain ⟨k,w⟩ := ih (T x) (by rw [e];omega) (nxt_pos h) nv
    exact ⟨1+k,by rw [after];exact w⟩

lemma to_good (x : ℕ) (h : 0 < x) : ∃ j, good (atT j x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases v : x % 2 = 0
    · have e : T x = x/2 := by unfold T;rw [ite_eq_left v]
      obtain ⟨k,w⟩ := ih (T x) (by rw [e];omega) (nxt_pos h)
      exact ⟨1+k,by rw [after];exact w⟩
    have nv : T x % 3 ≠ 0 := by unfold T;split <;> omega
    obtain ⟨k,w⟩ := unit_odd (T x) (nxt_pos h) nv
    exact ⟨1+k,by rw [after];exact w⟩

end BasinTests
end

open Finset
noncomputable section
namespace BasinTests

def joins (x y : ℕ) := ∃ i j, atT i x = atT j y
def U (x X : ℕ) : ℝ := cnt X fun i => meet x (i+1)
def W (x X : ℕ) : ℝ := cnt X fun i => joins x (i+1)
def H (X : ℕ) := ∑ i ∈ range X, U (i+1) X
def allHit := ∀ x : ℕ, 0 < x → basin 1 x
def upperFreq := ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ, 0 < X ∧ N ≤ X ∧ (1/2-ε)*(X:ℝ)^2 ≤ H X
def uniform := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p →
    |U x X - (if p = 0 then 0 else W x X/(p:ℝ))| ≤ ε*X
def dense := ∀ t, good t → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c*X ≤ F t X

lemma join_rev {x y : ℕ} : joins x y → joins y x :=
  fun ⟨i,j,h⟩ => ⟨j,i,h.symm⟩
lemma join_trans {x y z : ℕ} (a : joins x y) (b : joins y z) : joins x z := by
  obtain ⟨i,j,e⟩ := a
  obtain ⟨k,l,f⟩ := b
  exact ⟨i+k,l+j,by rw [after k i,after j l,e,← f,← after,← after,Nat.add_comm j k]⟩
lemma join_hit {x t : ℕ} : basin t x → joins x t := fun ⟨i,hi⟩ => ⟨i,0,hi⟩

lemma to_one {x : ℕ} (e : joins x 1) : basin 1 x := by
  obtain ⟨i,j,h⟩ := e
  have ret₁ (k : ℕ) : atT (2*k) 1 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,after 2,ih];rfl
  exact ⟨i+j,by rw [after j i,h,← after,← two_mul,ret₁]⟩

lemma disjoint {x t : ℕ} (a : ¬ joins x t) (X : ℕ) : W x X + F t X ≤ X := by
  have h : W x X + F t X ≤ ∑ _i ∈ range X, (1:ℝ) := by
    rw [W,F,sum_tag,sum_tag,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases e : joins x (i+1)
    · have hp : ¬basin t (i+1) := fun z => a (join_trans e (join_hit z))
      unfold tag
      rw [ite_eq_left e,ite_eq_right hp,add_zero]
    · unfold tag
      rw [ite_eq_right e,zero_add]
      exact (tag_bounds _).2
  simpa using h

lemma other {x y : ℕ} (a : ¬basin 1 x) :
    ¬joins (atT y x) 1 := by
  intro z
  exact a (to_one (join_trans (show joins x (atT y x) from ⟨y,0,rfl⟩) z))

lemma lower_gap (d : dense) (w : ¬allHit) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X ≥ N, ∀ x, W x X + c*X ≤ X := by
  unfold allHit at w
  push Not at w
  obtain ⟨x,hx,fail⟩ := w
  obtain ⟨i,hi⟩ := to_good x hx
  obtain ⟨a,ha,n,hn⟩ := d _ hi
  obtain ⟨b,hb,m,hm⟩ := d 1 (by unfold good;decide)
  refine ⟨min a b,by positivity,n+m,fun X hX y => ?_⟩
  by_cases e : joins y 1
  · have z : ¬ joins y (atT i x) := fun f => other (y:=i) fail (join_trans (join_rev f) e)
    have e₁ := mul_le_mul_of_nonneg_right (min_le_left a b) (Nat.cast_nonneg X)
    linarith only [e₁,hn X (by omega),disjoint z X]
  · have e₁ := mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg X)
    linarith only [e₁,hm X (by omega),disjoint e X]

lemma half {x p : ℕ} (hx : 0 < x) (h : per x p) (X : ℕ) :
    (if p = 0 then 0 else W x X/(p:ℝ)) ≤ W x X/2 := by
  have hn : 0 ≤ W x X := Nat.cast_nonneg _
  rcases min_cycle hx h with z|z
  · rw [ite_eq_left z];positivity
  · rw [ite_eq_right (by omega : p ≠ 0)]
    exact div_le_div_of_nonneg_left hn (by norm_num) (by exact_mod_cast z)

lemma direct (u : uniform) (d : dense) (hf : upperFreq) : allHit := by
  by_contra w
  obtain ⟨c,hc,n,hn⟩ := lower_gap d w
  obtain ⟨m,hm⟩ := u (c/8) (by positivity)
  obtain ⟨X,hX,h,hp⟩ := hf (c/8) (by positivity) (n+m)
  have s : H X ≤ ∑ _i ∈ range X, ((1/2-3*c/8)*X) := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨p,a,e,_⟩ := choose_period (i+1)
    have j := (abs_le.mp (hm X (i+1) p (by omega) (by omega) e)).2
    linarith only [j,half (by omega) e X,hn X (by omega) (i+1)]
  rw [sum_const,card_range,nsmul_eq_mul] at s
  linarith only [s,hp,show 0 < c*(X:ℝ)^2 by positivity]

end BasinTests
end

open Finset
noncomputable section
namespace BasinTests

lemma one_per : per 1 2 := by
  refine Or.inr ⟨⟨by decide,0,rfl⟩,?_⟩
  rintro d hd ⟨v,a,e⟩
  have eq : d = 1 := by omega
  rw [eq] at e
  exact no_fix (pos (by decide : 0 < 1) a) e

lemma full (a : allHit) {x : ℕ} (hx : 0 < x) (X : ℕ) : W x X = (X:ℝ) := by
  rw [W,sum_tag]
  have e (i : ℕ) : tag (joins x (i+1)) = 1 := by
    unfold tag
    exact ite_eq_left (join_trans (join_hit (a x hx)) (join_rev (join_hit (a (i+1) (by omega)))))
  simp only [e, sum_const,card_range,nsmul_eq_mul,mul_one]

lemma converse (u : uniform) (a : allHit) : upperFreq := by
  intro ε he N
  obtain ⟨M,hM⟩ := u ε he
  let X := M+N+1
  refine ⟨X,by unfold X;omega,by unfold X;omega,?_⟩
  have e : ∑ _i ∈ range X, ((1/2-ε)*X) ≤ H X := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨k,hk⟩ := a (i+1) (by omega)
    have w := (abs_le.mp (hM X (i+1) 2 (by unfold X;omega) (by omega)
      (per_from one_per hk))).1
    rw [ite_eq_right (by decide : (2:ℕ) ≠ 0),full a (by omega),Nat.cast_ofNat] at w
    linarith only [w]
  rw [sum_const,card_range,nsmul_eq_mul] at e
  linarith only [e]

theorem result (u : uniform) (d : dense) : upperFreq ↔ allHit :=
  ⟨direct u d,converse u⟩

end BasinTests
end

theorem Conjectures.Collatz.BasinHalfCriterion : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let S : ℕ → ℕ → Prop := fun x y => ∃ k : ℕ, Tn k x = Tn k y; let J : ℕ → ℕ → Prop := fun x y => ∃ i j : ℕ, Tn i x = Tn j y; let U : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => S x (i + 1)) : ℝ); let W : ℕ → ℕ → ℝ := fun x X => (cnt X (fun i => J x (i + 1)) : ℝ); let ret : ℕ → ℕ → Prop := fun t p => 0 < p ∧ ∃ a : ℕ, Tn (a + p) t = Tn a t; let per : ℕ → ℕ → Prop := fun t p => (p = 0 ∧ ∀ d : ℕ, ¬ ret t d) ∨ (ret t p ∧ ∀ d : ℕ, d < p → ¬ ret t d); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let good : ℕ → Prop := fun t => 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0; let H : ℕ → ℝ := fun X => ∑ i ∈ Finset.range X, U (i + 1) X; (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X x p : ℕ, N ≤ X → 0 < x → per x p → |U x X - (if p = 0 then 0 else W x X / (p : ℝ))| ≤ ε * X) → (∀ t : ℕ, good t → (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X)) → ((∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ, 0 < X ∧ N ≤ X ∧ (1 / 2 - ε) * (X : ℝ) ^ 2 ≤ H X) ↔ (∀ x : ℕ, 0 < x → R x 1)))) := by
  classical
  intro T Tn cnt S J U W ret per R F good H
  exact BasinTests.result
