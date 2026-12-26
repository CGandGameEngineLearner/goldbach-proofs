import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace Dilation

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def atT (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def q (h x : ℕ) := ∑ i ∈ range h, atT i x % 2
def first (x t k : ℕ) := atT k x = t ∧ ∀ j : ℕ, j < k → atT j x ≠ t
def inCell (t m r s x : ℕ) :=
  ∃ k : ℕ, first x t k ∧ k % m = r % m ∧ q k x % m = s % m
def tag (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0
def mark (t m r s x : ℕ) := tag (inCell t m r s x)
def bad (h x : ℕ) := tag (atT h x ≠ atT h (x+1) ∨ q h x ≠ q h (x+1))
def init (t h x : ℕ) := tag (x ≤ t*2^h)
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

lemma first_split (t x h j : ℕ) (clean : ∀ k < h, atT k x ≠ t) :
    first x t (h+j) ↔ first (atT h x) t j := by
  unfold first
  rw [after]
  constructor
  · exact fun u => ⟨u.1,fun i hi => by rw [← after];exact u.2 _ (by omega)⟩
  · intro u
    refine ⟨u.1,fun i hi => ?_⟩
    rcases lt_or_ge i h with e|e
    · exact clean _ e
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le e
      rw [after]
      exact u.2 _ (by omega)

lemma q_add (h j x : ℕ) : q (h+j) x = q h x + q j (atT h x) := by
  unfold q
  rw [sum_range_add]
  simp only [after]

lemma schedule (t m r s x h : ℕ) (clean : ∀ k < h, atT k x ≠ t) :
    inCell t m r s x ↔ ∃ j, first (atT h x) t j ∧
      (h+j) % m=r % m ∧ (q h x + q j (atT h x)) % m=s % m := by
  constructor
  · rintro ⟨k,hk,u,v⟩
    have he : h ≤ k := le_of_not_gt fun z => clean k z hk.1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [q_add] at v
    exact ⟨j,(first_split _ _ _ _ clean).mp hk,u,v⟩
  · rintro ⟨j,hj,u,v⟩
    exact ⟨h+j,(first_split _ _ _ _ clean).mpr hj,u,by rw [q_add];exact v⟩

lemma same_rem (x y k m : ℕ) : (k+x) % m=(k+y) % m ↔ x % m=y % m := by
  change k+x ≡ k+y [MOD m] ↔ x ≡ y [MOD m]
  exact ⟨Nat.ModEq.add_left_cancel' k, Nat.ModEq.add_left k⟩

lemma first_step (t m r s x : ℕ) (hx : t < x) :
    mark t m (r+1) (s+x % 2) x = mark t m r s (T x) := by
  have cl : ∀ k < 1, atT k x ≠ t := by
    intro k hk
    have : k = 0 := by omega
    subst k
    exact hx.ne'
  unfold mark
  rw [schedule _ _ _ _ _ 1 cl]
  change tag (∃ j, first (T x) t j ∧ (1+j) % m=(r+1) % m ∧
      (x % 2+q j (T x)) % m=(s+x % 2) % m) = _
  rw [Nat.add_comm r 1,Nat.add_comm s (x % 2)]
  simp only [same_rem,inCell]

lemma floor_bound (k x : ℕ) : x ≤ atT k x * 2^k := by
  induction k with
  | zero => simp [atT]
  | succ k ih =>
    have h : atT k x ≤ atT (k+1) x * 2 := by
      change atT k x ≤ T (atT k x) * 2
      unfold T
      split <;> omega
    rw [pow_succ',← mul_assoc]
    exact ih.trans (Nat.mul_le_mul_right _ h)

lemma clean_above (t h x : ℕ) (hx : t*2^h < x) : ∀ k < h, atT k x ≠ t := by
  intro k hk he
  have e := floor_bound k x
  rw [he] at e
  exact hx.not_ge (e.trans (Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide) hk.le)))

lemma stable (t h m r s x : ℕ) (hx : t*2^h < x)
    (u : atT h x = atT h (x+1)) (v : q h x = q h (x+1)) :
    mark t m r s x = mark t m r s (x+1) := by
  unfold mark
  rw [schedule _ _ _ _ _ _ (clean_above t h _ hx),
    schedule _ _ _ _ (x+1) _ (clean_above t h _ (by omega)),u,v]

end Dilation
end

open Finset
noncomputable section
namespace Dilation

def edge (h x : ℕ) := atT h x ≠ atT h (x+1) ∨ q h x ≠ q h (x+1)

lemma bad_nn (h x : ℕ) : 0 ≤ bad h x := (tag_bounds _).1
lemma init_nn (t h x : ℕ) : 0 ≤ init t h x := (tag_bounds _).1
lemma mark_b (t m r s x : ℕ) : 0 ≤ mark t m r s x ∧ mark t m r s x ≤ 1 := tag_bounds _
lemma early {t h x : ℕ} (e : x ≤ t*2^h) : init t h x = 1 := by
  unfold init tag; exact ite_eq_left e
lemma different {h x : ℕ} (e : edge h x) : bad h x = 1 := by
  unfold bad tag;exact ite_eq_left e
lemma stable' (t h m r s x : ℕ) (hx : t*2^h < x) (v : ¬ edge h x) :
    mark t m r s x = mark t m r s (x+1) := by
  unfold edge at v
  push Not at v
  exact stable t h m r s x hx v.1 v.2

lemma even (t h m r s i : ℕ) (e : t*2^h < 2*i+2) :
    mark t m (r+1) s (2*i+2) = mark t m r s (i+1) := by
  have u := Nat.mul_le_mul_left t (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=h))
  have p := first_step t m r s (2*i+2) (by omega)
  rw [show (2*i+2) % 2=0 by omega,Nat.add_zero,show T (2*i+2)=i+1 by unfold T;split <;> omega] at p
  exact p

lemma middle (t h m r s i : ℕ) (e : t*2^h < 2*i+1) (v : ¬ edge h (2*i+1)) :
    mark t m r s (3*i+2) = mark t m r (s+1) (i+1) := by
  have u := Nat.mul_le_mul_left t (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=h))
  have p := first_step t m r s (2*i+1) (by omega)
  rw [show (2*i+1) % 2=1 by omega,show T (2*i+1)=3*i+2 by unfold T;split <;> omega] at p
  rw [← p,stable' _ _ _ _ _ _ e v]
  exact even t h m r (s+1) i (by omega)

lemma both (t h m r s i : ℕ) :
    |mark t m (r+1) s (2*i+1) + mark t m (r+1) s (2*i+2) - 2*mark t m r s (i+1)| ≤
    init t h (2*i+1) + bad h (2*i+1) + (init t h (2*i+2) + bad h (2*i+2)) := by
  have e : |mark t m (r+1) s (2*i+2) - mark t m r s (i+1)| ≤
      init t h (2*i+2) + bad h (2*i+2) := by
    rcases le_or_gt (2*i+2) (t*2^h) with he|he
    · rw [early he,abs_le]
      have a := mark_b t m (r+1) s (2*i+2)
      have b := mark_b t m r s (i+1)
      constructor <;> linarith only [a,b,bad_nn h (2*i+2)]
    · rw [even _ _ _ _ _ _ he,sub_self,abs_zero]
      exact add_nonneg (init_nn _ _ _) (bad_nn _ _)
  have o : |mark t m (r+1) s (2*i+1) - mark t m r s (i+1)| ≤
      init t h (2*i+1) + bad h (2*i+1) := by
    have a := mark_b t m (r+1) s (2*i+1)
    have b := mark_b t m r s (i+1)
    rcases le_or_gt (2*i+1) (t*2^h) with he|he
    · rw [early he,abs_le]
      constructor <;> linarith only [a,b,bad_nn h (2*i+1)]
    by_cases v : edge h (2*i+1)
    · rw [different v,abs_le]
      constructor <;> linarith only [a,b,init_nn t h (2*i+1)]
    rw [stable' _ _ _ _ _ _ he v,even t h m r s i (by omega),sub_self,abs_zero]
    exact add_nonneg (init_nn _ _ _) (bad_nn _ _)
  rw [abs_le] at e o ⊢
  constructor <;> linarith only [e,o]

lemma neighbor (t h m r s x : ℕ) (e : t*2^h < x) :
    |mark t m r s x - mark t m r s (x+1)| ≤ bad h x := by
  by_cases v : edge h x
  · rw [different v,abs_le]
    constructor <;> linarith only [mark_b t m r s x,mark_b t m r s (x+1)]
  rw [stable' _ _ _ _ _ _ e v,sub_self,abs_zero]
  exact bad_nn _ _

lemma three (t h m r s i : ℕ) :
    |mark t m r s (3*i+1) + mark t m r s (3*i+2) + mark t m r s (3*i+3) -
      3*mark t m r (s+1) (i+1)| ≤
    3*(init t h (2*i+1) + bad h (2*i+1) + (init t h (2*i+2) + bad h (2*i+2))) +
      (bad h (3*i+1) + bad h (3*i+2) + bad h (3*i+3)) := by
  have a := mark_b t m r s (3*i+1)
  have b := mark_b t m r s (3*i+2)
  have c := mark_b t m r s (3*i+3)
  have d := mark_b t m r (s+1) (i+1)
  have h0 := init_nn t h (2*i+1)
  have h1 := init_nn t h (2*i+2)
  have v0 := bad_nn h (2*i+1)
  have v1 := bad_nn h (2*i+2)
  have e0 := bad_nn h (3*i+1)
  have e1 := bad_nn h (3*i+2)
  have e2 := bad_nn h (3*i+3)
  rw [abs_le]
  rcases le_or_gt (2*i+1) (t*2^h) with he|he
  · have eq := early he
    constructor <;> linarith
  by_cases v : edge h (2*i+1)
  · have eq := different v
    constructor <;> linarith
  have u := middle t h m r s i he v
  have x := neighbor t h m r s (3*i+1) (by omega)
  have y := neighbor t h m r s (3*i+2) (by omega)
  rw [abs_le] at x y
  constructor <;> linarith

end Dilation
end

open Finset
noncomputable section
namespace Dilation

def tally (f : ℕ → ℝ) (N : ℕ) := ∑ i ∈ range N, f (i+1)

lemma add_two (f : ℕ → ℝ) (X : ℕ) :
    tally f (2*(X+1)) = tally f (2*X) + f (2*X+1) + f (2*X+2) := by
  unfold tally
  rw [Nat.mul_succ, sum_range_succ,sum_range_succ]

lemma add_three (f : ℕ → ℝ) (X : ℕ) :
    tally f (3*(X+1)) = tally f (3*X) + f (3*X+1) + f (3*X+2) + f (3*X+3) := by
  unfold tally
  rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ]

lemma add_one (f : ℕ → ℝ) (X : ℕ) :
    tally f (X+1) = tally f X + f (X+1) := sum_range_succ _ _

lemma init_cap (t h X : ℕ) : tally (init t h) X ≤ (t:ℝ) * 2^h := by
  have e : tally (init t h) X = (cnt X (fun i => i+1 ≤ t*2^h):ℝ) := (sum_tag _ _).symm
  rw [e]
  have w : cnt X (fun i => i+1 ≤ t*2^h) ≤ t*2^h := by
    refine (card_le_card (t:=range (t*2^h)) ?_).trans (card_range _).le
    intro i hi
    change i ∈ @Finset.filter ℕ (fun j => j + 1 ≤ t * 2 ^ h)
      (fun j => Classical.propDecidable (j+1 ≤ t*2^h)) (range X) at hi
    have h₀ := (@Finset.mem_filter ℕ (fun j => j + 1 ≤ t * 2 ^ h)
      (fun j => Classical.propDecidable (j+1 ≤ t*2^h)) (range X) i).mp hi
    exact mem_range.mpr h₀.2
  exact_mod_cast w

def price (t h X : ℕ) := tally (init t h) (2*X) + tally (bad h) (2*X)

lemma double_sum (t h m r s X : ℕ) :
    |tally (mark t m (r+1) s) (2*X) - 2*tally (mark t m r s) X| ≤ price t h X := by
  induction X with
  | zero => simp [price,tally]
  | succ X ih =>
    have e := both t h m r s X
    rw [abs_le] at e ih ⊢
    unfold price at ih ⊢
    rw [add_two,add_one,add_two,add_two]
    constructor <;> linarith only [e,ih]

lemma triple_sum (t h m r s X : ℕ) :
    |tally (mark t m r s) (3*X) - 3*tally (mark t m r (s+1)) X| ≤
    3*price t h X + tally (bad h) (3*X) := by
  induction X with
  | zero => simp [price,tally]
  | succ X ih =>
    have e := three t h m r s X
    rw [abs_le] at e ih ⊢
    unfold price at ih ⊢
    rw [add_three,add_one,add_two,add_two,add_three]
    constructor <;> linarith only [e,ih]

def A (t X m r s : ℕ) := cnt X fun i => inCell t m r s (i+1)
def V (h X : ℕ) := cnt X fun i => edge h (i+1)

lemma counted (t X m r s : ℕ) : (A t X m r s : ℝ) = tally (mark t m r s) X :=
  sum_tag _ _
lemma defects (h X : ℕ) : (V h X : ℝ) = tally (bad h) X := sum_tag _ _

theorem dilation (t X h m r s : ℕ) :
    |(A t (2*X) m (r+1) s : ℝ) - 2*(A t X m r s : ℝ)| ≤ (t:ℝ)*2^h + V h (2*X) ∧
    |(A t (3*X) m r s : ℝ) - 3*(A t X m r (s+1) : ℝ)| ≤
      3*((t:ℝ)*2^h + V h (2*X)) + V h (3*X) := by
  simp only [counted,defects]
  have e := init_cap t h (2*X)
  have u := double_sum t h m r s X
  have v := triple_sum t h m r s X
  unfold price at u v
  constructor <;> linarith only [e,u,v]

end Dilation
end

theorem Conjectures.Collatz.BasinClockDilation : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let V : ℕ → ℕ → ℕ := fun h X => cnt X (fun i => Tn h (i + 1) ≠ Tn h (i + 2) ∨ q h (i + 1) ≠ q h (i + 2)); let fstHit : ℕ → ℕ → ℕ → Prop := fun x t k => Tn k x = t ∧ ∀ j : ℕ, j < k → Tn j x ≠ t; let A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun t X m r s => cnt X (fun i => ∃ k : ℕ, fstHit (i + 1) t k ∧ k % m = r % m ∧ q k (i + 1) % m = s % m); ∀ t X h m r s : ℕ, 0 < t → 0 < m → |(A t (2 * X) m (r + 1) s : ℝ) - 2 * (A t X m r s : ℝ)| ≤ (t : ℝ) * 2 ^ h + V h (2 * X) ∧ |(A t (3 * X) m r s : ℝ) - 3 * (A t X m r (s + 1) : ℝ)| ≤ 3 * ((t : ℝ) * 2 ^ h + V h (2 * X)) + V h (3 * X))) := by
  classical
  intro T Tn cnt q V fstHit A t X h m r s _ _
  exact Dilation.dilation t X h m r s
