import Mathlib
import Conjectures.PaperProblems.FractionalCoverPairs

/-!
# A summable two-domination profile

This is a strengthening of the regular-graph benchmark in Theorem 1.1
of S. Fang and AI Assistant, Quartile Bounds for Two-Domination and
Rings of Regular Graphs, version 2 (26 December 2026). We bound even the
suprema over all graphs of given minimum degree, with residual demands.
It was developed while studying Written on the Wall II, 389a. This
removes an obstruction without settling unrestricted degree mixing.
For previous minimum degree bounds see Bujtás and Jaskó, arXiv:1612.08301.
For the convention on vector domination see Cicalese, Milanič and
Vaccaro, arXiv:1012.1529.

We compress random sets while preserving each capped demand. A
comparison between repair events with one and with many marks lets
us recover a saving from the same sample. We use the family and
fractional price lemmas of FractionalCoverPairs. A graph of copies
then transfers the bound to variable demands.
-/

/-!
# Independent sampling on a finite set

The expectation is a polynomial on the whole real line. Probabilistic
inequalities are only used with the argument in the closed unit interval.
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

/-- Real-valued indicator of a proposition. -/
def bit (a : Prop) : ℝ := if a then 1 else 0

@[simp] theorem bit_true {a : Prop} (h : a) : bit a = 1 := ite_eq_left h
@[simp] theorem bit_false {a : Prop} (h : ¬ a) : bit a = 0 := ite_eq_right h

theorem bit_nn (a : Prop) : 0 ≤ bit a := by unfold bit; split <;> norm_num
theorem bit_le (a : Prop) : bit a ≤ 1 := by unfold bit; split <;> norm_num
theorem bit_imp {a b : Prop} (h : a → b) : bit a ≤ bit b := by
  by_cases e : a
  · rw [bit_true e, bit_true (h e)]
  rw [bit_false e]
  exact bit_nn b

theorem bit_and (a b : Prop) : bit (a ∧ b) = bit a * bit b := by
  by_cases e : a <;> simp [e]

theorem sum_bit {I : Type*} (T : Finset I) (Q : I → Prop) [DecidablePred Q] :
    ∑ i ∈ T, bit (Q i) = ((T.filter Q).card : ℝ) := by
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : Q i <;> simp [e]

def samp (X : Finset V) (p : ℝ) (f : Finset V → ℝ) :=
  ∑ S ∈ X.powerset, p ^ S.card * (1-p) ^ (X.card - S.card) * f S

variable {f g : Finset V → ℝ}

theorem samp_congr (h : ∀ S ⊆ X, f S = g S) : samp X p f = samp X p g :=
  sum_congr rfl (fun S m => by rw [h S (mem_powerset.mp m)])

theorem samp_mono (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ S ⊆ X, f S ≤ g S) : samp X p f ≤ samp X p g := by
  have a := hp.1
  have b := sub_nonneg.mpr hp.2
  exact sum_le_sum (fun S m =>
    mul_le_mul_of_nonneg_left (h S (mem_powerset.mp m)) (by positivity))

@[simp] theorem samp_empty : samp ∅ p f = f ∅ := by simp [samp]

theorem samp_insert (a : x ∉ X) (p : ℝ) (f : Finset V → ℝ) :
    samp (insert x X) p f = (1-p)*samp X p f + p*samp X p (fun S => f (insert x S)) := by
  unfold samp
  rw [sum_powerset_insert a,card_insert_of_notMem a,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun S m => ?_
    have h := card_le_card (mem_powerset.mp m)
    rw [show X.card + 1 - S.card = X.card - S.card + 1 by omega,pow_succ]
    ring
  · refine sum_congr rfl fun S m => ?_
    have h : x ∉ S := fun e => a (mem_powerset.mp m e)
    rw [card_insert_of_notMem h,Nat.add_sub_add_right,pow_succ]
    ring

@[simp] theorem samp_const (X : Finset V) (p a : ℝ) :
    samp X p (fun _ => a) = a := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x T m ih =>
    rw [samp_insert m]
    rw [ih]
    ring

theorem samp_nonneg (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : ∀ S ⊆ X, 0 ≤ f S) :
    0 ≤ samp X p f := by
  simpa using samp_mono (X := X) (f := fun _ => 0) hp h

theorem samp_add (X : Finset V) (p : ℝ) (f g : Finset V → ℝ) :
    samp X p (fun S => f S + g S) = samp X p f + samp X p g := by
  simp only [samp,mul_add,sum_add_distrib]

theorem samp_sub (X : Finset V) (p : ℝ) (f g : Finset V → ℝ) :
    samp X p (fun S => f S - g S) = samp X p f - samp X p g := by
  simp only [samp,mul_sub,sum_sub_distrib]

theorem samp_mul (X : Finset V) (p r : ℝ) (f : Finset V → ℝ) :
    samp X p (fun S => r * f S) = r * samp X p f := by
  simp only [samp,mul_sum,mul_left_comm r]

theorem samp_sum {I : Type*} (X : Finset V) (p : ℝ) (J : Finset I)
    (f : I → Finset V → ℝ) :
    samp X p (fun S => ∑ i ∈ J, f i S) = ∑ i ∈ J, samp X p (f i) := by
  simp only [samp,mul_sum]
  rw [sum_comm]

theorem samp_split (h : Disjoint X Y) (p : ℝ) (f : Finset V → ℝ) :
    samp (X ∪ Y) p f = samp X p (fun S => samp Y p (fun T => f (S ∪ T))) := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x A e ih =>
    obtain ⟨a,b⟩ := disjoint_insert_left.mp h
    rw [insert_union,samp_insert (show x ∉ A ∪ Y by simp [e,a]),samp_insert e,
      ih b, ih b]
    simp only [insert_union]

theorem samp_restrict (a : Y ⊆ X) (h : ∀ S ⊆ X, f S = f (S ∩ Y)) :
    samp X p f = samp Y p f := by
  let A := X \ Y
  have d : Disjoint Y A := disjoint_sdiff_self_left.symm
  have w : Y ∪ A = X := union_sdiff_of_subset a
  conv_lhs => rw [← w, samp_split d]
  refine samp_congr fun S m => ?_
  rw [← samp_const A p (f S)]
  refine samp_congr fun T t => ?_
  have r : S ∪ T ⊆ X := w ▸ union_subset_union m t
  rw [h _ r,union_inter_distrib_right,inter_eq_left.mpr m,
    disjoint_iff_inter_eq_empty.mp (d.symm.mono_left t),union_empty]

theorem samp_harris (hp : p ∈ Set.Icc (0 : ℝ) 1) (hf : Monotone f) (hg : Monotone g) :
    samp X p f * samp X p g ≤ samp X p (fun S => f S * g S) := by
  induction X using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert x A a ih =>
    have h := hp.1
    have k := sub_nonneg.mpr hp.2
    let F : Finset V → ℝ := fun S => f (insert x S)
    let G : Finset V → ℝ := fun S => g (insert x S)
    have l : Monotone F := fun _ _ e => hf (insert_subset_insert x e)
    have r : Monotone G := fun _ _ e => hg (insert_subset_insert x e)
    have u : samp A p f ≤ samp A p F := samp_mono hp fun S _ => hf (subset_insert _ _)
    have v : samp A p g ≤ samp A p G := samp_mono hp fun S _ => hg (subset_insert _ _)
    rw [samp_insert a, samp_insert a, samp_insert a]
    change ((1-p)*samp A p f + p*samp A p F) * ((1-p)*samp A p g + p*samp A p G) ≤
      (1-p)*samp A p (fun S => f S * g S) + p*samp A p (fun S => F S * G S)
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (ih hf hg) k)
      (mul_le_mul_of_nonneg_left (ih l r) h))
    linarith only [mul_nonneg (mul_nonneg h k)
      (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v))]

/-- The gain from adding one position. -/
def rise (f : Finset V → ℝ) (x : V) (S : Finset V) := f (insert x S) - f S

theorem samp_slope (X : Finset V) (p : ℝ) (f : Finset V → ℝ) :
    HasDerivAt (fun t => samp X t f) (∑ i ∈ X, samp (X.erase i) p (rise f i)) p := by
  induction X using Finset.induction_on generalizing f with
  | empty => simpa using hasDerivAt_const p (f ∅)
  | @insert x A e ih =>
    let F : Finset V → ℝ := fun S => f (insert x S)
    have a := ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).mul (ih f)
    have b := (hasDerivAt_id' p).mul (ih F)
    simp only [samp_insert e]
    convert (a.add b) using 1
    rw [sum_insert e,erase_insert e]
    have eq (i) (m : i ∈ A) :
        samp ((insert x A).erase i) p (rise f i) =
          (1-p)*samp (A.erase i) p (rise f i) + p*samp (A.erase i) p (rise F i) := by
      have n : i ≠ x := fun q => e (q ▸ m)
      rw [erase_insert_of_ne n.symm,samp_insert (show x ∉ A.erase i from fun a => e (mem_erase.mp a).2)]
      simp only [rise,F,insert_comm i x]
      rfl
    rw [sum_congr rfl eq,sum_add_distrib,← mul_sum,← mul_sum,show rise f x = fun S =>
      F S - f S from rfl,samp_sub]
    simp only [Pi.sub_apply]
    ring

theorem samp_at (a : x ∈ X) (p : ℝ) (f : Finset V → ℝ) :
    samp X p f = (1-p)*samp (X.erase x) p f +
      p*samp (X.erase x) p (fun S => f (insert x S)) := by
  simpa only [insert_erase a] using samp_insert (notMem_erase x X) p f

theorem samp_absent (a : x ∈ X) (p : ℝ) (f : Finset V → ℝ) :
    samp X p (fun S => bit (x ∉ S) * f S) = (1-p)*samp (X.erase x) p f := by
  rw [samp_at a]
  simp only [mem_insert_self,not_true_eq_false,bit_false (not_false),zero_mul,samp_const,
    mul_zero,add_zero]
  congr 1
  refine samp_congr fun S m => ?_
  rw [bit_true (show x ∉ S from fun h => notMem_erase x X (m h)), one_mul]

theorem samp_present (a : x ∈ X) (p : ℝ) (f : Finset V → ℝ) :
    samp X p (fun S => bit (x ∈ S) * f (S.erase x)) = p*samp (X.erase x) p f := by
  rw [samp_at a]
  have n : ∀ S ⊆ X.erase x, x ∉ S := fun _ m h => notMem_erase x X (m h)
  have z : samp (X.erase x) p (fun S => bit (x ∈ S) * f (S.erase x)) = 0 := by
    rw [← samp_const (X.erase x) p 0]
    exact samp_congr fun S m => by simp [n S m]
  rw [z,mul_zero,zero_add]
  congr 1
  refine samp_congr fun S m => ?_
  simp [erase_insert (n S m)]

theorem samp_switch (a : x ∈ X) (p : ℝ) (f : Finset V → ℝ) :
    (1-p)*samp X p (fun S => bit (x ∈ S) * f (S.erase x)) =
      p*samp X p (fun S => bit (x ∉ S) * f S) := by
  rw [samp_present a,samp_absent a,mul_left_comm]

theorem samp_fubini (X Y : Finset V) (p t : ℝ) (F : Finset V → Finset V → ℝ) :
    samp X p (fun S => samp Y t (F S)) = samp Y t (fun T => samp X p (fun S => F S T)) := by
  simp only [samp,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

@[simp] theorem samp_zero (X : Finset V) (f : Finset V → ℝ) :
    samp X 0 f = f ∅ := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x T m ih => rw [samp_insert m,ih]; ring

end
end TwoDemand

/-!
# Two-success tails and their behavior on a smaller set
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

/-- Weight of the one-success words of length n. -/
def oneMass (n : ℕ) (p q : ℝ) := n * p * q^(n-1)

/-- Weight of the words with at least two successes. -/
def twoMass (n : ℕ) (p q : ℝ) := (p+q)^n - q^n - oneMass n p q

theorem one_next (n : ℕ) (p q : ℝ) :
    oneMass (n+1) p q = q * oneMass n p q + p * q^n := by
  cases n with
  | zero => simp [oneMass]
  | succ n =>
    simp only [oneMass, Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem two_next (n : ℕ) (p q : ℝ) :
    twoMass (n+1) p q = (p+q)*twoMass n p q + p * oneMass n p q := by
  rw [twoMass, one_next,twoMass,pow_succ,pow_succ]
  ring

/-- Marks pay one. Each absence contributes a factor r. -/
def tags (X : Finset V) (r : ℝ) (S : Finset V) :=
  ∏ i ∈ X, if i ∈ S then (1:ℝ) else r

theorem tags_insert (m : x ∉ X) (r : ℝ) (S : Finset V) :
    tags (insert x X) r S = (if x ∈ S then (1:ℝ) else r) * tags X r S := by
  rw [tags,prod_insert m,tags]

theorem tags_skip (m : x ∉ X) (r : ℝ) (S : Finset V) :
    tags X r (insert x S) = tags X r S := by
  refine prod_congr rfl fun j h => ?_
  have e : j ≠ x := by rintro rfl; contradiction
  simp [e]

theorem tag_step (m : x ∉ X) (p r : ℝ) (f : ℕ → ℝ) :
    samp (insert x X) p (fun S => tags (insert x X) r S * f S.card) =
      (1-p)*r*samp X p (fun S => tags X r S * f S.card) +
      p*samp X p (fun S => tags X r S * f (S.card+1)) := by
  rw [samp_insert m,mul_assoc (1-p) r,← samp_mul X p r]
  have n : ∀ S ⊆ X, x ∉ S := fun _ a h => m (a h)
  congr 2
  · exact samp_congr fun S a => by rw [tags_insert m,ite_eq_right (n S a),mul_assoc]
  · exact samp_congr fun S a => by
      rw [tags_insert m,ite_eq_left (mem_insert_self _ _),one_mul,tags_skip m,card_insert_of_notMem (n S a)]

theorem tag_zero (X : Finset V) (p r : ℝ) :
    samp X p (fun S => tags X r S * bit (S.card = 0)) = ((1-p)*r)^X.card := by
  induction X using Finset.induction_on with
  | empty => simp [tags]
  | @insert x A h ih =>
    rw [tag_step h p r (fun n => bit (n=0)),card_insert_of_notMem h,ih]
    simp [pow_succ,mul_comm]

theorem tag_one (X : Finset V) (p r : ℝ) :
    samp X p (fun S => tags X r S * bit (S.card = 1)) = oneMass X.card p ((1-p)*r) := by
  induction X using Finset.induction_on with
  | empty => simp [tags,oneMass]
  | @insert x A h ih =>
    rw [tag_step h p r (fun n => bit (n=1)),card_insert_of_notMem h,ih,one_next]
    simp only [Nat.add_eq_right,tag_zero]

theorem tag_two (X : Finset V) (p r : ℝ) :
    samp X p (fun S => tags X r S * bit (2 ≤ S.card)) = twoMass X.card p ((1-p)*r) := by
  induction X using Finset.induction_on with
  | empty => simp [tags,twoMass,oneMass]
  | @insert x A h ih =>
    have eq (n : ℕ) : bit (2 ≤ n+1) = bit (2 ≤ n) + bit (n=1) := by
      rcases n with _|_|n <;> simp [bit]
    rw [tag_step h p r (fun n => bit (2 ≤ n)),card_insert_of_notMem h,ih,two_next]
    simp only [eq,mul_add,samp_add,ih,tag_one]
    ring

@[simp] theorem tags_one (X S : Finset V) : tags X 1 S = 1 := by simp [tags]

theorem samp_no (X : Finset V) (p : ℝ) :
    samp X p (fun S => bit (S.card = 0)) = (1-p)^X.card := by
  simpa using tag_zero X p 1

theorem samp_one (X : Finset V) (p : ℝ) :
    samp X p (fun S => bit (S.card = 1)) = oneMass X.card p (1-p) := by
  simpa using tag_one X p 1

/-- Probability of at least two successes. -/
def win (n : ℕ) (p : ℝ) := twoMass n p (1-p)

theorem win_eq (n : ℕ) (p : ℝ) :
    win n p = 1 - (1-p)^n - oneMass n p (1-p) := by
  simp [win,twoMass]

theorem samp_two (X : Finset V) (p : ℝ) :
    samp X p (fun S => bit (2 ≤ S.card)) = win X.card p := by
  simpa [win] using tag_two X p 1

theorem win_next (n : ℕ) (p : ℝ) :
    win (n+1) p = win n p + p * oneMass n p (1-p) := by
  simp [win,two_next]

theorem win_growth (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Monotone (fun n => win n p) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [win_next]
  have := hp.1
  have := sub_nonneg.mpr hp.2
  unfold oneMass
  exact le_add_of_nonneg_right (by positivity)

@[simp] theorem win_zero (p : ℝ) : win 0 p = 0 := by simp [win_eq,oneMass]
@[simp] theorem win_one (p : ℝ) : win 1 p = 0 := by simp [win_eq,oneMass]
@[simp] theorem win_two (p : ℝ) : win 2 p = p^2 := by
  rw [show 2=1+1 from rfl,win_next,win_one]
  simp [oneMass,sq]

theorem win_nonneg (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ win n p := by
  simpa using win_growth hp (Nat.zero_le n)

theorem win_pos {n : ℕ} (h : 2 ≤ n) (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    0 < win n p := by
  have b : win 2 p ≤ win n p := win_growth (p := p) ⟨hp.1.le,hp.2⟩ h
  rw [win_two] at b
  exact lt_of_lt_of_le (sq_pos_of_pos hp.1) b

/-- Compare the two-hit tail for consecutive population sizes. -/
theorem win_step (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ((n:ℝ)+1)*(1-p)*win n p ≤ (n-1:ℝ)*win (n+1) p ∧
    (n-1:ℝ)*win (n+1) p ≤ ((n:ℝ)+1)*win n p := by
  have u := hp.1
  have v := sub_nonneg.mpr hp.2
  induction n with
  | zero => simp
  | succ n ih =>
    have e : win (n+1+1) p = win (n+1) p + p * oneMass (n+1) p (1-p) :=
      win_next _ _
    rw [e]
    rw [win_next n] at ih ⊢
    have l := mul_nonneg u (win_nonneg n hp)
    have r : 0 ≤ n * p^3 * (1-p)^(n-1) := by positivity
    have r' : 0 ≤ (n+1:ℝ) * (n * p^3 * (1-p)^(n-1)) := by positivity
    rw [one_next]
    have z : (n:ℝ) * (1-p)^n = n * (1-p)^(n-1) * (1-p) := by
      cases n <;> simp [pow_succ,mul_assoc]
    simp only [oneMass,Nat.cast_add,Nat.cast_one] at ih ⊢
    constructor
    · linarith only [ih.1,l,r,congrArg (fun y => p^2 * y) z]
    · linarith only [ih.2,r',congrArg (fun y => p^2 * y) z,
        congrArg (fun y => n*p^2 * y) z]

/-- Normalizing by ordered pairs leaves a ratio that falls by a factor
between 1-p and 1 for every extra position. -/
theorem win_range (hp : p ∈ Set.Icc (0:ℝ) 1) {m n : ℕ} (h : m ≤ n) :
    (1-p)^(n-m) * win m p * (n * (n-1) : ℝ) ≤ win n p * (m * (m-1) : ℝ) ∧
    win n p * (m * (m-1) : ℝ) ≤ win m p * (n * (n-1) : ℝ) := by
  have v := sub_nonneg.mpr hp.2
  rcases m with _ | _ | m
  · simp
  · simp
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have np : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have mp : 1 ≤ ((m+2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m)]
    have mn : 0 ≤ ((m+2 : ℕ) : ℝ) * (((m+2 : ℕ) : ℝ) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr mp)
    have a := sub_pos.mpr np
    have e := win_step hp n
    rw [Nat.succ_sub h,pow_succ]
    simp only [Nat.cast_succ,add_sub_cancel_right] at ih mn ⊢
    constructor
    · apply le_of_mul_le_mul_left _ a
      linarith only [mul_le_mul_of_nonneg_left ih.1
        (show 0 ≤ (1-p)*((n:ℝ)+1) by positivity),mul_le_mul_of_nonneg_right e.1 mn]
    · apply le_of_mul_le_mul_left _ a
      linarith only [mul_le_mul_of_nonneg_left ih.2
        (show 0 ≤ (n:ℝ)+1 by positivity),mul_le_mul_of_nonneg_right e.2 mn]

theorem win_block (a : B ⊆ X) (p : ℝ) :
    samp X p (fun S => bit (2 ≤ (S ∩ B).card)) = win B.card p := by
  rw [samp_restrict a (by intro S _; simp)]
  convert samp_two B p using 1
  exact samp_congr fun S m => by rw [inter_eq_left.mpr m]

theorem win_inside (a : B ⊆ X) (p : ℝ) :
    samp X p (fun S => bit (2 ≤ S.card ∧ S ⊆ B)) =
      (1-p)^(X.card-B.card)*win B.card p := by
  have d : Disjoint B (X \ B) := disjoint_sdiff_self_left.symm
  conv_lhs => rw [← union_sdiff_of_subset a, samp_split d]
  rw [← samp_two,← card_sdiff_of_subset a,← samp_mul]
  refine samp_congr fun S m => ?_
  rw [← samp_no,mul_comm,← samp_mul]
  refine samp_congr fun T k => ?_
  by_cases e : T = ∅
  · simp [e,m]
  obtain ⟨x,r⟩ := nonempty_iff_ne_empty.mpr e
  have t : ¬ S ∪ T ⊆ B := fun j => (mem_sdiff.mp (k r)).2 (j (mem_union_right S r))
  simp [t,e]

theorem one_inside (a : B ⊆ X) (p : ℝ) :
    samp X p (fun S => bit (S.card = 1 ∧ S ⊆ B)) =
      (B.card:ℝ)*p*(1-p)^(X.card-1) := by
  have d : Disjoint B (X \ B) := disjoint_sdiff_self_left.symm
  conv_lhs => rw [← union_sdiff_of_subset a,samp_split d]
  have e : (B.card:ℝ)*p*(1-p)^(X.card-1) =
      (1-p)^(X \ B).card * oneMass B.card p (1-p) := by
    rw [card_sdiff_of_subset a,oneMass]
    by_cases h : B.card = 0
    · simp [h]
    have := card_le_card a
    rw [show X.card-1 = X.card-B.card+(B.card-1) by omega,pow_add]
    ring
  rw [e,← samp_one,← samp_mul]
  refine samp_congr fun S m => ?_
  rw [← samp_no,mul_comm,← samp_mul]
  refine samp_congr fun T k => ?_
  by_cases e : T = ∅
  · simp [e,m]
  obtain ⟨x,r⟩ := nonempty_iff_ne_empty.mpr e
  have t : ¬ S ∪ T ⊆ B := fun j => (mem_sdiff.mp (k r)).2 (j (mem_union_right S r))
  simp [t,e]

theorem samp_avoid (a : B ⊆ X) (p : ℝ) :
    samp X p (fun S => bit (Disjoint S B)) = (1-p)^B.card := by
  rw [samp_restrict a (by intro S _; simp [disjoint_iff_inter_eq_empty]),← samp_no]
  exact samp_congr fun S m => by simp [disjoint_iff_inter_eq_empty,inter_eq_left.mpr m]

theorem win_avoid (a : B ⊆ X) (p : ℝ) :
    samp X p (fun S => bit (2 ≤ S.card ∧ Disjoint S B)) =
      (1-p)^B.card * win (X.card-B.card) p := by
  rw [← card_sdiff_of_subset a]
  have e := win_inside (show X \ B ⊆ X from sdiff_subset) p
  rw [show X.card-(X \ B).card = B.card by
    rw [card_sdiff_of_subset a,Nat.sub_sub_self (card_le_card a)]] at e
  rw [← e]
  refine samp_congr fun S m => ?_
  simp [subset_sdiff,m]

end
end TwoDemand

/-!
# A two-hit test with shared self marks
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

variable {f g : Finset V → ℝ} {r : ℝ}

/-- Replace one increasing test by its lower bound conditional on a bit,
retaining the exact test when that bit is on. -/
theorem split_one (hp : p ∈ Set.Icc (0:ℝ) 1) (a : i ∈ X)
    (hf : Monotone f) (hg : Monotone g) (g0 : ∀ S, 0 ≤ g S)
    (yes : ∀ S, i ∈ S → f S = 1)
    (no : r ≤ samp (X.erase i) p f) :
    samp X p (fun S => (if i ∈ S then 1 else r) * g S) ≤ samp X p (fun S => f S * g S) := by
  rw [samp_at a,samp_at a]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp.2)
    apply le_trans _ (samp_harris hp hf hg)
    apply le_trans _ (mul_le_mul_of_nonneg_right no (samp_nonneg hp fun S _ => g0 S))
    rw [← samp_mul]
    refine le_of_eq (samp_congr fun S m => ?_)
    rw [ite_eq_right (show i ∉ S from fun h => notMem_erase i X (m h))]
  · exact le_of_eq (congrArg (p * ·) (samp_congr fun S _ => by simp [yes]))

theorem split_many (hp : p ∈ Set.Icc (0:ℝ) 1) (a : B ⊆ X) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (F : V → Finset V → ℝ) (hf : ∀ i, Monotone (F i)) (f0 : ∀ i S, 0 ≤ F i S)
    (yes : ∀ i S, i ∈ S → F i S = 1) (no : ∀ i ∈ B, r ≤ samp (X.erase i) p (F i))
    (hg : Monotone g) (g0 : ∀ S, 0 ≤ g S) :
    samp X p (fun S => tags B r S * g S) ≤
      samp X p (fun S => (∏ i ∈ B, F i S) * g S) := by
  induction B using Finset.induction_on generalizing g with
  | empty => simp [tags]
  | @insert i A e ih =>
    obtain ⟨ix,ax⟩ := insert_subset_iff.mp a
    let G : Finset V → ℝ := fun S => (∏ j ∈ A, F j S) * g S
    have gn : ∀ S, 0 ≤ G S :=
      fun S => mul_nonneg (prod_nonneg fun j _ => f0 j S) (g0 S)
    have gm : Monotone G := by
      intro S T h
      exact mul_le_mul (prod_le_prod₀ (fun j _ => f0 j S) (fun j _ => hf j h)) (hg h)
        (g0 S) (prod_nonneg fun j _ => f0 j T)
    let w : Finset V → ℝ := fun S => if i ∈ S then 1 else r
    have wn : ∀ S, 0 ≤ w S := by intro S; unfold w; split; norm_num; exact hr.1
    have wm : Monotone w := by
      intro S T h
      by_cases m : i ∈ S
      · simp [w,m,h m]
      rw [show w S = r from ite_eq_right m]
      unfold w
      split
      · exact hr.2
      · exact le_rfl
    have first := ih ax (fun j m => no _ (mem_insert_of_mem m))
      (g := fun S => w S * g S) (fun S T h => mul_le_mul (wm h) (hg h) (g0 S) (wn T))
      (fun S => mul_nonneg (wn S) (g0 S))
    have last := split_one hp ix (hf i) gm gn (yes i) (no _ (mem_insert_self _ _))
    refine le_trans (le_trans ?_ first) (le_trans ?_ (le_trans last ?_))
    · exact le_of_eq (samp_congr fun S _ => by rw [tags_insert e]; unfold w; ring)
    · exact le_of_eq (samp_congr fun S _ => by unfold G w; ring)
    · exact le_of_eq (samp_congr fun S _ => by rw [prod_insert e]; unfold G; ring)

def guard (L : V → Finset V) (i : V) (S : Finset V) : Prop :=
  i ∈ S ∨ 2 ≤ (S ∩ L i).card

def safe (B : Finset V) (L : V → Finset V) (S : Finset V) : Prop :=
  2 ≤ (S ∩ B).card ∧ ∀ i ∈ B, guard L i S

def bonus (d : ℕ) (p : ℝ) :=
  twoMass d p ((1-p) * win (d-1) p)

theorem win_le (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) : win n p ≤ 1 := by
  have := hp.1
  have := sub_nonneg.mpr hp.2
  rw [win_eq,oneMass]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

/-- A lower bound for simultaneous two-hit tests. Neighbor i can pass
either by its own mark or by two marks in L i. Different sets L i are
allowed to overlap each other and the central neighborhood B. -/
theorem split_star (hp : p ∈ Set.Icc (0:ℝ) 1) (a : B ⊆ X)
    (L : V → Finset V) (sub : ∀ i ∈ B, L i ⊆ X.erase i)
    (cnt : ∀ i ∈ B, B.card-1 ≤ (L i).card) :
    bonus B.card p ≤ samp X p (fun S => bit (safe B L S)) := by
  let r := win (B.card-1) p
  let g := fun S : Finset V => bit (2 ≤ (S ∩ B).card)
  let F := fun i S => bit (guard L i S)
  have gm : Monotone g :=
    fun U W h => bit_imp fun k => k.trans (card_le_card (inter_subset_inter_right h))
  have hf (i : V) : Monotone (F i) :=
    fun U W h => bit_imp fun m =>
      Or.imp (fun k => h k) (fun k => k.trans (card_le_card (inter_subset_inter_right h))) m
  have yes (i : V) (S : Finset V) (m : i ∈ S) : F i S = 1 := bit_true (Or.inl m)
  have no (i : V) (m : i ∈ B) : r ≤ samp (X.erase i) p (F i) := by
    apply le_trans (show r ≤ win (L i).card p from win_growth hp (cnt i m))
    rw [← win_block (sub i m)]
    exact samp_mono hp fun _ _ => bit_imp Or.inr
  have b := split_many hp a (r := r) ⟨win_nonneg _ hp,win_le _ hp⟩
    F hf (fun _ _ => bit_nn _) yes no gm (fun _ => bit_nn _)
  apply le_trans _ (le_trans b _)
  · apply le_of_eq
    have h (S : Finset V) (_ : S ⊆ X) : tags B r S * g S = tags B r (S ∩ B) * g (S ∩ B) := by
      have eq : tags B r S = tags B r (S ∩ B) := by
        exact prod_congr rfl fun i m => by simp [m]
      simp [g,eq]
    rw [samp_restrict a h]
    apply Eq.trans (tag_two B p r).symm
    exact samp_congr fun S m => by simp [g,inter_eq_left.mpr m]
  · apply le_of_eq
    refine samp_congr fun S _ => ?_
    change (∏ i ∈ B, bit (guard L i S)) * bit (2 ≤ (S ∩ B).card) = _
    rw [mul_comm, safe, bit_and]
    unfold bit
    rw [prod_boole]
    by_cases ok : ∀ i ∈ B, guard L i S <;> simp [ok]

theorem samp_rate (ht : t ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : t ≤ p) (hf : Monotone f) : samp X t f ≤ samp X p f := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x A a ih =>
    let F := fun S => f (insert x S)
    have m : Monotone F := fun _ _ g => hf (insert_subset_insert x g)
    have h1 : samp A p f ≤ samp A p F := samp_mono hp fun S _ => hf (subset_insert x S)
    rw [samp_insert a,samp_insert a]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (ih m) ht.1))
    change _ ≤ (1-p)*samp A p f + p*samp A p F
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)]

theorem safe_mono (L : V → Finset V) (B : Finset V) :
    Monotone (fun S => bit (safe B L S)) := by
  intro S T h
  refine bit_imp fun a => ⟨a.1.trans (card_le_card (inter_subset_inter_right h)),?_⟩
  intro i m
  rcases a.2 i m with w|w
  · exact Or.inl (h w)
  exact Or.inr (w.trans (card_le_card (inter_subset_inter_right h)))

end
end TwoDemand

/-!
# Comparing one-hit and zero-hit witnesses on a star
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

variable {R : V → Finset V} {D : ℕ}

/-- A row entirely missed by the sample. -/
def bare (B : Finset V) (R : V → Finset V) (S : Finset V) :=
  ∃ i ∈ B, Disjoint S (R i)

/-- Positions compatible with an unhit row, given the sample T outside the block. -/
def zone (B : Finset V) (R : V → Finset V) (T : Finset V) :=
  B.filter fun x => ∃ i ∈ B, Disjoint T (R i) ∧ x ∉ R i

def needy (B : Finset V) (R : V → Finset V) (S : Finset V) : Prop :=
  2 ≤ (S ∩ B).card ∧ ∃ i ∈ B, (S ∩ R i).card ≤ 1

def free (B : Finset V) (R : V → Finset V) (S : Finset V) : Prop :=
  (S ∩ B).card = 1 ∧ bare B R S

def firstHit (B : Finset V) (R : V → Finset V) (S : Finset V) : Prop :=
  2 ≤ (S ∩ B).card ∧ (S ∩ (B \ zone B R (S \ B))).card ≤ 1

def inside (B : Finset V) (R : V → Finset V) (S : Finset V) : Prop :=
  2 ≤ (S ∩ B).card ∧ S ∩ B ⊆ zone B R (S \ B)

/-- Adding x removes the last unhit row, with two or more internal marks. -/
def pivotal (B : Finset V) (R : V → Finset V) (x : V) (S : Finset V) : Prop :=
  2 ≤ (S ∩ B).card ∧ bare B R S ∧ ¬ bare B R (insert x S)

theorem in_first (h : 2 ≤ (S ∩ B).card)
    (a : i ∈ B) (m : Disjoint (S \ B) (R i)) (u : (S ∩ R i).card ≤ 1) :
    firstHit B R S := by
  refine ⟨h,(card_le_card ?_).trans u⟩
  intro x hx
  obtain ⟨xS,xt⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨xS,?_⟩
  by_contra bad
  exact (mem_sdiff.mp xt).2 (mem_filter.mpr ⟨(mem_sdiff.mp xt).1,i,a,m,bad⟩)

theorem bare_first (h : 2 ≤ (S ∩ B).card) (m : bare B R S) :
    firstHit B R S := by
  obtain ⟨i,a,u⟩ := m
  exact in_first h a (u.mono_left sdiff_subset) (by simp [disjoint_iff_inter_eq_empty.mp u])

theorem bare_inside (h : 2 ≤ (S ∩ B).card) (m : bare B R S) :
    inside B R S := by
  obtain ⟨i,a,u⟩ := m
  refine ⟨h,fun x hx => ?_⟩
  obtain ⟨xS,xB⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨xB,i,a,u.mono_left sdiff_subset,disjoint_left.mp u xS⟩

theorem pivot_exists (w : needy B R S) (n : ¬ firstHit B R S) :
    ∃ x ∈ S \ B, pivotal B R x (S.erase x) := by
  obtain ⟨h,i,a,b⟩ := w
  have q : ¬ Disjoint (S \ B) (R i) := fun e => n (in_first h a e b)
  obtain ⟨x,m,u⟩ := not_disjoint_iff.mp q
  obtain ⟨xS,xn⟩ := mem_sdiff.mp m
  refine ⟨x,m,?_,⟨i,a,?_⟩,?_⟩
  · have e : S.erase x ∩ B = S ∩ B := by
      ext y
      by_cases t : y = x <;> simp [t,xn]
    rwa [e]
  · refine disjoint_left.mpr fun y k v => ?_
    have t := card_le_one.mp b x (mem_inter.mpr ⟨xS,u⟩) y
      (mem_inter.mpr ⟨(mem_erase.mp k).2,v⟩)
    exact (mem_erase.mp k).1 t.symm
  · rw [insert_erase xS]
    exact fun y => n (bare_first h y)

/-- All possible inverse positions lie in any one unhit row, excluding
its index since that index is internal. -/
theorem pivot_limit (m : i ∈ B) (k : i ∈ R i) (u : Disjoint S (R i)) :
    ((X \ B).filter (fun x => pivotal B R x S)).card ≤ (R i).card-1 := by
  rw [← card_erase_of_mem k]
  apply card_le_card
  intro x h
  obtain ⟨mx,_,_,w⟩ := mem_filter.mp h
  refine mem_erase.mpr ⟨fun r => (mem_sdiff.mp mx).2 (r ▸ m),?_⟩
  by_contra n
  exact w ⟨i,m,disjoint_insert_left.mpr ⟨n,u⟩⟩

def spill (B : Finset V) (R : V → Finset V) (D : ℕ) (S : Finset V) :=
  ∑ i ∈ B, (((R i).card-D : ℕ) : ℝ) * bit (2 ≤ (S ∩ B).card ∧ Disjoint S (R i))

theorem inverse_fee (k : ∀ i ∈ B, i ∈ R i) (hD : 1 ≤ D) (S X : Finset V) :
    (∑ x ∈ X \ B, bit (x ∉ S) * bit (pivotal B R x S)) ≤
      (D-1:ℝ) * bit (inside B R S) + spill B R D S := by
  have v : 0 ≤ (D-1:ℝ) := sub_nonneg.mpr (by exact_mod_cast hD)
  have w : ∀ i ∈ B, 0 ≤ (((R i).card-D : ℕ) : ℝ) *
      bit (2 ≤ (S ∩ B).card ∧ Disjoint S (R i)) :=
    fun _ _ => mul_nonneg (by positivity) (bit_nn _)
  have a : 0 ≤ spill B R D S := sum_nonneg w
  by_cases ok : 2 ≤ (S ∩ B).card ∧ bare B R S
  · obtain ⟨h,i,m,u⟩ := ok
    have e := single_le_sum w m
    rw [bit_true (show 2 ≤ (S ∩ B).card ∧ Disjoint S (R i) from ⟨h,u⟩),mul_one] at e
    rw [bit_true (bare_inside h ⟨i,m,u⟩),mul_one]
    calc
      _ ≤ ∑ x ∈ X \ B, bit (pivotal B R x S) :=
        sum_le_sum fun x _ => mul_le_of_le_one_left (bit_nn _) (bit_le _)
      _ ≤ (D-1:ℝ) + (((R i).card-D : ℕ) : ℝ) := by
        rw [sum_bit]
        have l := pivot_limit (X := X) m (k i m) u
        have r : ((X \ B).filter (fun x => pivotal B R x S)).card + 1 ≤
            D + ((R i).card-D) := by omega
        have t : (((X \ B).filter (fun x => pivotal B R x S)).card:ℝ)+1 ≤
            D + (((R i).card-D : ℕ) : ℝ) := by exact_mod_cast r
        linarith
      _ ≤ _ := add_le_add le_rfl e
  · have e : ∀ x, ¬ pivotal B R x S := fun _ h => ok ⟨h.1,h.2.1⟩
    simp only [bit_false (e _),mul_zero,sum_const_zero]
    exact add_nonneg (mul_nonneg v (bit_nn _)) a

theorem pivot_forward (B X S : Finset V) (R : V → Finset V) (h : S ⊆ X) :
    bit (needy B R S) ≤ bit (firstHit B R S) +
      ∑ x ∈ X \ B, bit (x ∈ S) * bit (pivotal B R x (S.erase x)) := by
  have u : ∀ x ∈ X \ B, 0 ≤ bit (x ∈ S) * bit (pivotal B R x (S.erase x)) :=
    fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)
  by_cases e : needy B R S
  swap
  · rw [bit_false e]
    exact add_nonneg (bit_nn _) (sum_nonneg u)
  rw [bit_true e]
  by_cases a : firstHit B R S
  · rw [bit_true a]
    exact le_add_of_nonneg_right (sum_nonneg u)
  obtain ⟨x,m,b⟩ := pivot_exists e a
  obtain ⟨xS,xn⟩ := mem_sdiff.mp m
  have v := single_le_sum u (mem_sdiff.mpr ⟨h xS,xn⟩)
  rwa [bit_false a, zero_add, ← (by rw [bit_true xS,bit_true b,mul_one] :
    bit (x ∈ S) * bit (pivotal B R x (S.erase x)) = 1)]

theorem pivot_mass (hp : p ∈ Set.Icc (0:ℝ) 1) (hD : 1 ≤ D)
    (k : ∀ i ∈ B, i ∈ R i) (X : Finset V) :
    (1-p)*samp X p (fun S => bit (needy B R S)) ≤
    (1-p)*samp X p (fun S => bit (firstHit B R S)) +
      p*((D-1:ℝ)*samp X p (fun S => bit (inside B R S)) + samp X p (spill B R D)) := by
  have f := samp_mono hp (fun S (a : S ⊆ X) => pivot_forward B X S R a)
  have g := samp_mono hp (fun S (_ : S ⊆ X) => inverse_fee k hD S X)
  rw [samp_add, samp_sum] at f
  rw [samp_sum,samp_add,samp_mul] at g
  apply le_trans (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hp.2))
  rw [mul_add]
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left g hp.1)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun x m => ?_
  exact (samp_switch (mem_sdiff.mp m).1 p (fun S => bit (pivotal B R x S))).le

theorem miss_charge (hp : p ∈ Set.Icc (0:ℝ) 1) (a : B ⊆ X) (c : A ⊆ X) :
    samp X p (fun S => bit (2 ≤ (S ∩ B).card ∧ Disjoint S A)) ≤
      win B.card p * (1-p)^A.card := by
  let f := fun S : Finset V => bit (2 ≤ (S ∩ B).card)
  let g := fun S : Finset V => bit (Disjoint S A)
  have hf : Monotone f :=
    fun _ _ h => bit_imp fun e => e.trans (card_le_card (inter_subset_inter_right h))
  have hg : Monotone (fun S => 1 - g S) := fun _ _ h =>
    sub_le_sub_left (bit_imp fun e => e.mono_left h) 1
  have r := samp_harris (X := X) hp hf hg
  simp only [samp_sub,mul_sub,mul_one,samp_const] at r
  rw [← win_block a,← samp_avoid c]
  simp only [bit_and]
  unfold f g at r
  linarith only [r]

theorem spill_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (a : B ⊆ X)
    (sub : ∀ i ∈ B, R i ⊆ X) (D : ℕ) :
    samp X p (spill B R D) ≤
    win B.card p * ∑ i ∈ B, (((R i).card-D : ℕ) : ℝ) * (1-p)^(R i).card := by
  unfold spill
  rw [samp_sum,mul_sum]
  refine sum_le_sum fun i m => ?_
  rw [samp_mul,mul_left_comm (win _ _)]
  exact mul_le_mul_of_nonneg_left (miss_charge hp a (sub i m)) (by positivity)

end
end TwoDemand

/-!
# A comparison on the center and its neighbors
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

variable {R : V → Finset V} {D : ℕ}

theorem zone_estimate (a : A ⊆ B) (d : 2 ≤ B.card)
    (hp : p ∈ Set.Icc (0:ℝ) 1) {r : ℝ} (hr : 1-p ≤ r) :
    (B.card:ℝ) * ((1-p)*(win B.card p - win (B \ A).card p)
      + r*((1-p)^(B.card-A.card)*win A.card p)) ≤
    A.card * (1-p+r) * win B.card p := by
  have c := card_le_card a
  have cn : (A.card:ℝ) ≤ B.card := by exact_mod_cast c
  have e := (win_range hp (card_le_card (show B \ A ⊆ B from sdiff_subset))).2
  rw [card_sdiff_of_subset a,Nat.cast_sub c] at e
  rw [card_sdiff_of_subset a]
  have f := (win_range hp c).1
  have ps := sub_nonneg.mpr hp.2
  have b : 0 < (B.card:ℝ)-1 := by
    have l : (2:ℝ) ≤ B.card := by exact_mod_cast d
    linarith
  apply le_of_mul_le_mul_right _ b
  have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (sub_nonneg.mpr cn))
    (mul_nonneg (sub_nonneg.mpr hr) (win_nonneg B.card hp))
  linarith only [h,mul_le_mul_of_nonneg_left e ps,mul_le_mul_of_nonneg_left f (ps.trans hr)]

theorem outer_bound (a : A ⊆ B) (d : 2 ≤ B.card)
    (hp : p ∈ Set.Icc (0:ℝ) 1) {r : ℝ} (hr : 1-p ≤ r) :
    oneMass B.card p (1-p) *
      ((1-p)*samp B p (fun J => bit (2 ≤ J.card ∧ (J ∩ (B \ A)).card ≤ 1)) +
        r*samp B p (fun J => bit (2 ≤ J.card ∧ J ⊆ A))) ≤
      (1-p+r)*win B.card p * samp B p (fun J => bit (J.card = 1 ∧ J ⊆ A)) := by
  have b : B \ A ⊆ B := sdiff_subset
  have q : samp B p (fun J => bit (2 ≤ J.card ∧ (J ∩ (B \ A)).card ≤ 1)) =
      win B.card p - win (B \ A).card p := by
    rw [← samp_two, ← win_block b, ← samp_sub]
    refine samp_congr fun J _ => ?_
    by_cases n : 2 ≤ (J ∩ (B \ A)).card
    · have v := n.trans (card_le_card (show J ∩ (B \ A) ⊆ J from inter_subset_left))
      simp [v,n,show ¬ (J ∩ (B \ A)).card ≤ 1 by omega]
    simp [n,show (J ∩ (B \ A)).card ≤ 1 by omega]
  rw [q,win_inside a,one_inside a,oneMass]
  have u := hp.1
  have v := sub_nonneg.mpr hp.2
  linarith only [mul_le_mul_of_nonneg_left (zone_estimate a d hp hr)
    (show 0 ≤ p*(1-p)^(B.card-1) by positivity)]

theorem free_iff (a : S ⊆ B) (b : Disjoint T B) :
    free B R (T ∪ S) ↔ S.card = 1 ∧ S ⊆ zone B R T := by
  have e : (T ∪ S) ∩ B = S := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp b,empty_union,
      inter_eq_left.mpr a]
  rw [free,e]
  constructor
  · rintro ⟨h,i,m,v⟩
    obtain ⟨u,w⟩ := disjoint_union_left.mp v
    exact ⟨h,fun x xs => mem_filter.mpr ⟨a xs,i,m,u,disjoint_left.mp w xs⟩⟩
  · rintro ⟨h,u⟩
    refine ⟨h,?_⟩
    obtain ⟨x,q⟩ := card_eq_one.mp h
    subst S
    obtain ⟨_,i,m,e,n⟩ := mem_filter.mp (u (mem_singleton_self _))
    exact ⟨i,m,disjoint_union_left.mpr ⟨e,disjoint_singleton_left.mpr n⟩⟩

theorem center_bound (a : B ⊆ X) (d : 2 ≤ B.card) (R : V → Finset V)
    (hp : p ∈ Set.Icc (0:ℝ) 1) {r : ℝ} (hr : 1-p ≤ r) :
    oneMass B.card p (1-p) *
      ((1-p)*samp X p (fun S => bit (firstHit B R S)) +
        r*samp X p (fun S => bit (inside B R S))) ≤
      (1-p+r)*win B.card p * samp X p (fun S => bit (free B R S)) := by
  have e : X \ B ∪ B = X := by rw [union_comm, union_sdiff_of_subset a]
  have v : Disjoint (X \ B) B := disjoint_sdiff_self_left
  have splitT (f : Finset V → ℝ) : samp X p f =
      samp (X \ B) p (fun T => samp B p (fun S => f (T ∪ S))) := by
    rw [← samp_split v,e]
  rw [splitT,splitT (fun S => bit (inside B R S)),splitT (fun S => bit (free B R S)),
    ← samp_mul,← samp_mul,← samp_add,← samp_mul,← samp_mul]
  refine samp_mono hp fun T m => ?_
  have u := v.mono_left m
  let A := zone B R T
  have z : A ⊆ B := filter_subset _ _
  have fi (S : Finset V) (w : S ⊆ B) : (T ∪ S) ∩ B = S := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp u,empty_union,
      inter_eq_left.mpr w]
  have fe (S : Finset V) (w : S ⊆ B) : (T ∪ S) \ B = T := by
    ext x
    have l : x ∈ T → x ∉ B := fun xT => disjoint_left.mp u xT
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨e,n⟩ => e.elim id fun i => False.elim (n (w i)),fun e => ⟨Or.inl e,l e⟩⟩
  have ef : samp B p (fun S => bit (firstHit B R (T ∪ S))) =
      samp B p (fun S => bit (2 ≤ S.card ∧ (S ∩ (B \ A)).card ≤ 1)) := by
    refine samp_congr fun S w => ?_
    have j := u.mono_right (show B \ A ⊆ B from sdiff_subset)
    rw [firstHit,fi S w,fe S w,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp j,empty_union]
  have ei : samp B p (fun S => bit (inside B R (T ∪ S))) =
      samp B p (fun S => bit (2 ≤ S.card ∧ S ⊆ A)) := by
    exact samp_congr fun S w => by rw [inside,fi S w,fe S w]
  have er : samp B p (fun S => bit (free B R (T ∪ S))) =
      samp B p (fun S => bit (S.card = 1 ∧ S ⊆ A)) := by
    exact samp_congr fun S w => by rw [free_iff w u]
  rw [ef,ei,er]
  exact outer_bound z d hp hr

/-- The local comparison with no regularity assumption. One row of
size above D contributes through its zero-hit probability only. -/
theorem neighbor_trade (hp : p ∈ Set.Icc (0:ℝ) 1) (hD : 1 ≤ D)
    (hr : 1-p ≤ p*(D-1:ℝ)) (a : B ⊆ X) (d : 2 ≤ B.card)
    (s : ∀ i ∈ B, R i ⊆ X) (k : ∀ i ∈ B, i ∈ R i) :
    (1-p)*oneMass B.card p (1-p)*samp X p (fun S => bit (needy B R S)) ≤
      (1-p+p*(D-1:ℝ))*win B.card p*samp X p (fun S => bit (free B R S)) +
        p*oneMass B.card p (1-p)*win B.card p *
          (∑ i ∈ B, (((R i).card-D : ℕ) : ℝ) * (1-p)^(R i).card) := by
  have u := hp.1
  have v := sub_nonneg.mpr hp.2
  have n : 0 ≤ oneMass B.card p (1-p) := by unfold oneMass; positivity
  have l := center_bound a d R hp hr
  have j := mul_le_mul_of_nonneg_left (pivot_mass hp hD k X) n
  have r := mul_le_mul_of_nonneg_left (spill_bound hp a s D) (mul_nonneg u n)
  linarith only [l,j,r]

end
end TwoDemand

/-!
# A two-thirds saving from fractional cover
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

open CoverRound CoverRound.Family
variable {I : Type*} {H : Family V}

/-- Use vertex criticality of the inherited partition problem.
For a smallest obstruction every column has size at most two. -/
theorem cover_partition (w : Weights V I) (h : w.Hits H) (e : w.Enough X) :
    3 * (H.cost X : ℝ) ≤ X.card + 2*w.mass X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases ne : X.Nonempty
    swap
    · have nn : 0 ≤ w.mass X := sum_nonneg (fun _ m => w.pay_nn m X)
      have a := (H.all_single X).le
      have u := not_nonempty_iff_eq_empty.mp ne
      simp [u] at a
      rw [u] at nn ⊢
      simp [a]
      exact nn
    by_cases conn : H.Linked X
    swap
    · unfold Linked at conn
      push Not at conn
      obtain ⟨S,s,m,c,l⟩ := conn
      obtain ⟨x,xs⟩ := m
      have y := ih S ⟨s,fun j => l (Subset.antisymm s j)⟩ (w.enough_sub e s)
      have z := ih (X \ S) ⟨sdiff_subset, fun j => (mem_sdiff.mp (j (s xs))).2 xs⟩
        (w.enough_sub e sdiff_subset)
      have cnt : ((X \ S).card:ℝ) + S.card = X.card := by
        exact_mod_cast card_sdiff_add_card_eq_card s
      rw [c.add s,Nat.cast_add]
      linarith [w.mass_split h c s]
    by_contra! bad
    have drop : ∀ S ⊆ X, S.Nonempty → S.card + 3 * H.cost (X \ S) < 3 * H.cost X := by
      intro S s m
      obtain ⟨x,xs⟩ := m
      have r := ih (X \ S) ⟨sdiff_subset, fun j => (mem_sdiff.mp (j (s xs))).2 xs⟩
        (w.enough_sub e sdiff_subset)
      have cnt : ((X \ S).card:ℝ) + S.card = X.card := by
        exact_mod_cast card_sdiff_add_card_eq_card s
      have en : (S.card:ℝ) + 3 * H.cost (X \ S) < 3 * H.cost X := by
        linarith [w.mass_le (S := X \ S) sdiff_subset]
      exact_mod_cast en
    have cr : H.Critical X := critical_of_drop fun S s n => by have := drop S s n; omega
    have bound := cr.bound conn ne
    have cap (i) (m : i ∈ w.cols) : (w.face X i).card ≤ 2 := by
      let A := w.face X i
      change A.card ≤ 2
      by_cases a : A.Nonempty
      swap
      · simp [not_nonempty_iff_eq_empty.mp a]
      have v : A ⊆ X := inter_subset_left
      have l := (one a (H.down (show A ⊆ w.row i from inter_subset_right) (h i m))).le
      rw [card_singleton] at l
      have b := drop A v a
      have r := H.cost_split v
      omega
    by_cases j : 2 ≤ X.card
    · have k : 3 * (H.cost X : ℝ) ≤ 2 * X.card := by
        exact_mod_cast (show 3 * H.cost X ≤ 2 * X.card by omega)
      have t := w.total_bound e cap
      push_cast at t
      linarith
    have t := w.total_bound (k := 1) e (fun i _ =>
      (card_le_card (show w.face X i ⊆ X from inter_subset_left)).trans (by omega))
    push_cast at t
    have u : (H.cost X : ℝ) ≤ X.card := by exact_mod_cast (show H.cost X ≤ X.card by omega)
    linarith

theorem cover_cost (w : Weights V I) (e : w.Enough X) :
    ∃ D ⊆ w.cols, (∀ x ∈ X, ∃ i ∈ D, x ∈ w.row i) ∧
      3*(D.card:ℝ) ≤ X.card + 2*(∑ i ∈ w.cols, w.val i) := by
  obtain ⟨P,p⟩ := w.system.attain X
  obtain ⟨D,m,b,g⟩ := w.lift_parts P (fun _ a => w.lift_block e (p.ne a) (p.sub a) (p.ok a))
  refine ⟨D,m,?_,?_⟩
  · intro v vx
    obtain ⟨A,a,t⟩ := p.toParts.cover v vx
    obtain ⟨i,n,u⟩ := g A a
    exact ⟨i,n,u t⟩
  have r : w.mass X ≤ ∑ i ∈ w.cols, w.val i := by
    refine sum_le_sum ?_
    intro i a
    unfold Weights.pay
    split
    · exact le_rfl
    exact w.pos i a
  have j : (D.card:ℝ) ≤ w.system.cost X := by exact_mod_cast b.trans p.count.le
  linarith [cover_partition w w.hits_system e]

theorem cover_lists {D : ℕ} (d : 0 < D) (C : Finset I) (R : I → Finset V)
    (avail : ∀ x ∈ X, D ≤ (C.filter (fun i => x ∈ R i)).card) :
    ∃ T ⊆ C, (∀ x ∈ X, ∃ i ∈ T, x ∈ R i) ∧
      3*(T.card:ℝ) ≤ X.card + 2*((C.card:ℝ)/D) := by
  let w : Weights V I := ⟨C,R,fun _ => 1/(D:ℝ),fun _ _ => by positivity⟩
  have e : w.Enough X := by
    intro x m
    change 1 ≤ ∑ i ∈ C, if x ∈ R i then 1/(D:ℝ) else 0
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast avail x m)
  obtain ⟨T,tc,a,h⟩ := cover_cost w e
  exact ⟨T,tc,a,by simpa [w,div_eq_mul_inv] using h⟩

end
end TwoDemand

/-!
# Preserving demands in a thin subcollection of marks
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

/-- Finite neighborhood lists for a simple graph. -/
structure Net (V : Type*) where
  N : V → Finset V
  loopless : ∀ i, i ∉ N i
  rev : ∀ {i j}, i ∈ N j → j ∈ N i

namespace Net

variable (G : Net V) {D : ℕ}

def deg (i : V) := (G.N i).card
def slice (c i : V) := (G.N i).erase c
def bank (c i : V) := insert i (G.slice c i)

def req (S : Finset V) (i : V) : ℕ :=
  if i ∈ S then 2 else min 2 (S ∩ G.N i).card

theorem req_selected (m : i ∈ S) : G.req S i = 2 := by simp [req,m]

theorem req_miss (m : i ∉ S) : G.req S i = min 2 (S ∩ G.N i).card := by simp [req,m]

theorem req_bound (S : Finset V) (i : V) : G.req S i ≤ 2 := by
  unfold req
  split <;> omega

theorem req_guard : G.req S i = 2 ↔ guard G.N i S := by
  unfold req guard
  by_cases m : i ∈ S <;> simp [m]

theorem req_mono (a : S ⊆ T) (i : V) : G.req S i ≤ G.req T i := by
  by_cases h : i ∈ T
  · rw [G.req_selected h]
    exact G.req_bound S i
  rw [G.req_miss h,G.req_miss (fun m => h (a m))]
  exact min_le_min le_rfl (card_le_card (inter_subset_inter_right a))

theorem hit_slice (i : V) (m : c ∉ S) : S ∩ G.slice c i = S ∩ G.N i := by
  ext x
  by_cases e : x = c <;> simp [slice,e,m]

theorem bank_zero (m : c ∉ S) :
    Disjoint S (G.bank c i) ↔ i ∉ S ∧ (S ∩ G.N i).card = 0 := by
  rw [bank,disjoint_insert_right,disjoint_iff_inter_eq_empty,G.hit_slice i m,card_eq_zero]

theorem bank_small (m : c ∉ S) (u : i ∉ S) :
    S ∩ G.bank c i = S ∩ G.N i := by
  rw [← G.hit_slice i m]
  ext x
  by_cases e : x = i <;> simp [bank,e,u]

theorem slice_size (h : i ∈ G.N c) : (G.slice c i).card = G.deg i - 1 :=
  card_erase_of_mem (G.rev h)

theorem bank_size (h : i ∈ G.N c) : (G.bank c i).card = G.deg i := by
  have a : i ∉ G.slice c i := fun u => G.loopless i (mem_erase.mp u).2
  have d : 0 < G.deg i := card_pos.mpr ⟨c,G.rev h⟩
  rw [bank,card_insert_of_notMem a,G.slice_size h]
  omega

section
variable [Fintype V]

theorem bank_sub (h : i ∈ G.N c) : G.bank c i ⊆ univ.erase c := by
  have n : i ≠ c := fun e => G.loopless c (e ▸ h)
  exact insert_subset (by simp [n]) (erase_subset_erase _ (subset_univ _))

theorem slice_sub (c i : V) : G.slice c i ⊆ (univ.erase c).erase i := by
  intro x m
  obtain ⟨n,a⟩ := mem_erase.mp m
  exact mem_erase.mpr ⟨fun e => G.loopless i (e ▸ a),mem_erase.mpr ⟨n,mem_univ x⟩⟩

theorem neigh_sub (c : V) : G.N c ⊆ univ.erase c :=
  fun x m => mem_erase.mpr ⟨fun e => G.loopless c (e ▸ m),mem_univ x⟩

end

theorem safe_same (h : safe (G.N c) (G.slice c) S) (i : V) :
    G.req (insert c S) i = G.req S i := by
  by_cases m : guard G.N i S
  · exact le_antisymm ((G.req_guard.mpr m).symm ▸ G.req_bound (insert c S) i)
      (G.req_mono (subset_insert c S) i)
  have n : i ≠ c := by
    rintro rfl
    exact m (Or.inr h.1)
  have e : c ∉ G.N i := by
    intro k
    rcases h.2 i (G.rev k) with v|u
    · exact m (Or.inl v)
    exact m (Or.inr (u.trans (card_le_card
      (inter_subset_inter_left (erase_subset _ _)))))
  simp [req,n,insert_inter_of_notMem e]

theorem req_insert (c : V) (S : Finset V) (e : c ∉ S) (i : V) :
    G.req (insert c S) i =
      if i = c then 2 else min 2 (G.req S i + if c ∈ G.N i then 1 else 0) := by
  by_cases h : i = c
  · simp [h,req]
  by_cases m : i ∈ S
  · simp [req,h,m]
  by_cases u : c ∈ G.N i
  · have v : c ∉ S ∩ G.N i := fun a => e (mem_inter.mp a).1
    simp only [req,mem_insert,h,m,u,false_or,ite_false,ite_true,insert_inter_of_mem u,
      card_insert_of_notMem v]
    omega
  simp [req,h,m,u,insert_inter_of_notMem u]

/-- Compress the selected set, keeping the capped number of hits
even for demands that have not yet been met. -/
def Keeps (S T : Finset V) : Prop := T ⊆ S ∧ ∀ i, G.req T i = G.req S i

theorem savings_exist (S : Finset V) : ∃ n : ℕ, ∃ T, G.Keeps S T ∧ T.card = n :=
  ⟨S.card,S,⟨Subset.rfl,fun _ => rfl⟩,rfl⟩

def thin (S : Finset V) : ℕ := Nat.find (G.savings_exist S)

theorem choose_thin (S : Finset V) : ∃ T, G.Keeps S T ∧ T.card = G.thin S :=
  Nat.find_spec (G.savings_exist S)

theorem thin_le (h : G.Keeps S T) : G.thin S ≤ T.card :=
  Nat.find_min' (G.savings_exist S) ⟨T,h,rfl⟩

theorem thin_empty : G.thin ∅ = 0 := Nat.eq_zero_of_le_zero
  (G.thin_le (T := ∅) ⟨Subset.rfl,fun _ => rfl⟩)

theorem thin_step (h : c ∉ S) : G.thin (insert c S) ≤ G.thin S + 1 := by
  obtain ⟨T,⟨ts,k⟩,t⟩ := G.choose_thin S
  have n : c ∉ T := fun m => h (ts m)
  have v : G.Keeps (insert c S) (insert c T) := by
    refine ⟨insert_subset_insert _ ts,fun i => ?_⟩
    rw [G.req_insert _ _ n,G.req_insert _ _ h,k]
  exact (G.thin_le v).trans (by rw [card_insert_of_notMem n,t])

theorem thin_free (h : safe (G.N c) (G.slice c) S) : G.thin (insert c S) ≤ G.thin S := by
  obtain ⟨T,⟨ts,k⟩,t⟩ := G.choose_thin S
  rw [← t]
  exact G.thin_le ⟨ts.trans (subset_insert _ _),fun i => (k i).trans (G.safe_same h i).symm⟩

def price (S : Finset V) : ℝ := G.thin S

theorem price_step (n : c ∉ S) :
    rise G.price c S ≤ 1 - bit (safe (G.N c) (G.slice c) S) := by
  unfold rise price
  by_cases b : safe (G.N c) (G.slice c) S
  · rw [bit_true b,sub_self,sub_nonpos]
    exact_mod_cast G.thin_free b
  rw [bit_false b,sub_zero]
  have k : (G.thin (insert c S) : ℝ) ≤ G.thin S + 1 := by exact_mod_cast G.thin_step n
  linarith

variable [Fintype V]

theorem ins_budget (hp : p ∈ Set.Icc (0:ℝ) 1) (c : V) :
    samp (univ.erase c) p (rise G.price c) ≤
      1 - samp (univ.erase c) p (fun S => bit (safe (G.N c) (G.slice c) S)) := by
  rw [← samp_const (univ.erase c) p 1,← samp_sub]
  refine samp_mono hp fun S m => G.price_step ?_
  exact fun u => notMem_erase c univ (m u)

def marginal (p : ℝ) (c : V) := samp (univ.erase c) p (rise G.price c)

theorem marginal_le (hp : p ∈ Set.Icc (0:ℝ) 1) (c : V) : G.marginal p c ≤ 1 :=
  (G.ins_budget hp c).trans (sub_le_self _ (samp_nonneg hp fun _ _ => bit_nn _))

theorem marginal_low (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (q : t ≤ p) (mn : ∀ i, D ≤ G.deg i) (eq : G.deg c = D) :
    G.marginal p c ≤ 1 - bonus D t := by
  apply le_trans (G.ins_budget hp c)
  apply sub_le_sub_left
  have e : (G.N c).card = D := eq
  rw [← e]
  apply le_trans _ (samp_rate ht hp q (safe_mono _ _))
  apply split_star ht (G.neigh_sub c) (G.slice c) (fun i _ => G.slice_sub c i)
  intro i a
  rw [G.slice_size a,e]
  exact Nat.sub_le_sub_right (mn i) 1

end Net
end
end TwoDemand

/-!
# Repair by covering the residual lists
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

namespace Net

variable [Fintype V] (G : Net V) {D : ℕ}

def miss (S : Finset V) (i : V) : Prop := i ∉ S ∧ (S ∩ G.N i).card = 0
def once (S : Finset V) (i : V) : Prop := i ∉ S ∧ (S ∩ G.N i).card = 1
def waiver (S : Finset V) (i : V) : Prop := i ∉ S ∧ free (G.N i) (G.bank i) S
def busy (S : Finset V) (i : V) : Prop := i ∉ S ∧
  needy (G.N i) (G.bank i) S ∧ ¬ safe (G.N i) (G.slice i) S

def request (S : Finset V) := univ.filter (fun i => G.once S i ∧ ¬G.waiver S i)
def choices (S : Finset V) := univ.filter (fun i => G.once S i ∨ G.busy S i)
def zeros (S : Finset V) := univ.filter (G.miss S)

omit [Fintype V] in
theorem waiver_iff :
    G.waiver S i ↔ G.once S i ∧ ∃ j ∈ G.N i, G.miss S j := by
  unfold waiver once free bare miss
  by_cases m : i ∈ S <;> simp [m, G.bank_zero]

omit [Fintype V] in
theorem busy_of_client (n : i ∉ S) (z : ¬ G.miss S i) (m : x ∈ G.N i)
    (u : G.once S x) : G.once S i ∨ G.busy S i := by
  by_cases a : (S ∩ G.N i).card = 1
  · exact Or.inl ⟨n,a⟩
  have b : (S ∩ G.N i).card ≠ 0 := fun e => z ⟨n,e⟩
  refine Or.inr ⟨n,⟨by omega,x,m,?_⟩,?_⟩
  · rw [G.bank_small n u.1,u.2]
  intro w
  rcases w.2 x m with e|e
  · exact u.1 e
  rw [G.hit_slice _ n,u.2] at e
  omega

def support (i : V) := insert i (G.N i)

theorem request_sub (u : x ∈ G.request S) :
    G.support x \ S ⊆ (G.choices S).filter fun i => x ∈ G.support i := by
  obtain ⟨_,v,h⟩ := mem_filter.mp u
  intro i m
  obtain ⟨j,n⟩ := mem_sdiff.mp m
  rcases mem_insert.mp j with e|k
  · subst i
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl v⟩,mem_insert_self _ _⟩
  have t := G.rev k
  have w : ¬ G.miss S i := fun z => h (G.waiver_iff.mpr ⟨v,i,k,z⟩)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,G.busy_of_client n w t v⟩,
    mem_insert_of_mem t⟩

theorem request_size (u : x ∈ G.request S) :
    (G.support x \ S).card = G.deg x := by
  have h := (mem_filter.mp u).2.1
  rw [← sdiff_inter_self_right,card_sdiff_of_subset inter_subset_right,
    support,inter_insert_of_notMem h.1,h.2,card_insert_of_notMem (G.loopless x)]
  simp [deg]

def Solves (S : Finset V) := ∀ i ∉ S, 2 ≤ (S ∩ G.N i).card

theorem serve (h : G.Keeps S T) (a : A ⊆ G.choices S)
    (v : ∀ i ∈ G.request S, ∃ j ∈ A, i ∈ G.support j) :
    G.Solves (T ∪ G.zeros S ∪ A) := by
  intro i m
  obtain ⟨u,n⟩ := not_or.mp (mt mem_union.mpr m)
  obtain ⟨t,z⟩ := not_or.mp (mt mem_union.mpr u)
  let W := T ∪ G.zeros S ∪ A
  have sub : T ⊆ W := subset_union_left.trans subset_union_left
  have eq := h.2 i
  rw [G.req_miss t] at eq
  by_cases ok : G.req S i = 2
  · exact le_trans ((le_min_iff.mp (Eq.ge (eq.trans ok))).2)
      (card_le_card (inter_subset_inter_right sub))
  have o : i ∉ S := fun b => ok (G.req_selected b)
  have dz : (S ∩ G.N i).card ≠ 0 :=
    fun e => z (mem_filter.mpr ⟨mem_univ _,o,e⟩)
  rw [G.req_miss o] at eq ok
  have y : G.once S i := ⟨o,by omega⟩
  have use : ∃ j ∈ W, j ∈ G.N i ∧ j ∉ S := by
    by_cases l : G.waiver S i
    · obtain ⟨j,r,k⟩ := (G.waiver_iff.mp l).2
      exact ⟨j,mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,k⟩)),r,k.1⟩
    obtain ⟨j,s,g⟩ := v i (mem_filter.mpr ⟨mem_univ _,y,l⟩)
    have ji : i ≠ j := fun r => n (r ▸ s)
    have jt := G.rev ((mem_insert.mp g).resolve_left ji)
    have jn : j ∉ S := (mem_filter.mp (a s)).2.elim (fun e => e.1) fun e => e.1
    exact ⟨j,mem_union_right _ s,jt,jn⟩
  obtain ⟨j,r,k,b⟩ := use
  have l : insert j (T ∩ G.N i) ⊆ W ∩ G.N i :=
    insert_subset (mem_inter.mpr ⟨r,k⟩) (inter_subset_inter_right sub)
  have h1 : j ∉ T ∩ G.N i := fun q => b (h.1 (mem_inter.mp q).1)
  apply le_trans _ (card_le_card l)
  rw [card_insert_of_notMem h1]
  omega

def gamma : ℝ := G.price univ

theorem optimal : ∃ S, G.Solves S ∧ (S.card:ℝ) = G.gamma := by
  obtain ⟨S,⟨_,k⟩,r⟩ := G.choose_thin univ
  refine ⟨S,fun i m => ?_,by rw [r]; rfl⟩
  have b := k i
  rw [G.req_selected (mem_univ i),G.req_miss m] at b
  omega

theorem gamma_le (h : G.Solves S) : G.gamma ≤ S.card := by
  have a : G.Keeps univ S := by
    refine ⟨subset_univ _,fun i => ?_⟩
    rw [G.req_selected (mem_univ i)]
    by_cases m : i ∈ S
    · exact G.req_selected m
    rw [G.req_miss m,min_eq_left (h i m)]
  unfold gamma price
  exact_mod_cast G.thin_le a

def supplement (D : ℕ) (i : V) (S : Finset V) : ℝ :=
  bit (G.miss S i) + ((bit (G.once S i) - bit (G.waiver S i)) +
    2*((bit (G.once S i)+bit (G.busy S i))/D))/3

theorem plan_price (D : ℕ) (S : Finset V) :
    ∑ i, G.supplement D i S =
      (G.zeros S).card + (((G.request S).card:ℝ) + 2*((G.choices S).card/D))/3 := by
  have a (i : V) : bit (G.once S i) - bit (G.waiver S i) =
      bit (G.once S i ∧ ¬ G.waiver S i) := by
    by_cases e : G.once S i
    · by_cases u : G.waiver S i <;> simp [e,u]
    simp [e,show ¬ G.waiver S i from fun u => e (G.waiver_iff.mp u).1]
  have b (i : V) : bit (G.once S i) + bit (G.busy S i) =
      bit (G.once S i ∨ G.busy S i) := by
    by_cases e : G.once S i
    · have v := e.2
      have w : ¬G.busy S i := fun u => by have := u.2.1.1; omega
      simp [e,w]
    simp [e]
  simp only [supplement,a,b,sum_add_distrib,← sum_div,← mul_sum,sum_bit,
    zeros,request,choices]

theorem complete_sample (mn : ∀ i, D ≤ G.deg i) (d : 0 < D) (S : Finset V) :
    G.gamma ≤ G.price S + ∑ i, G.supplement D i S := by
  obtain ⟨T,k,h⟩ := G.choose_thin S
  obtain ⟨A,a,v,u⟩ := cover_lists (X := G.request S) d (G.choices S) G.support
    (fun x m => le_trans (by rw [G.request_size m]; exact mn x)
      (card_le_card (G.request_sub m)))
  apply le_trans (G.gamma_le (G.serve k a v))
  have cnt := (card_union_le (T ∪ G.zeros S) A).trans
    (Nat.add_le_add_right (card_union_le T (G.zeros S)) _)
  rw [h] at cnt
  have price : ((T ∪ G.zeros S ∪ A).card:ℝ) ≤ G.thin S + (G.zeros S).card + A.card := by
    exact_mod_cast cnt
  rw [G.plan_price, TwoDemand.Net.price]
  linarith

end Net
end
end TwoDemand

/-!
# Accounting for the cost of residual lists
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

theorem samp_div (X : Finset V) (p r : ℝ) (f : Finset V → ℝ) :
    samp X p (fun S => f S / r) = samp X p f / r := by
  simp only [div_eq_inv_mul,samp_mul]

theorem samp_small (a : B ⊆ X) (p : ℝ) (n : ℕ) :
    samp X p (fun S => bit ((S ∩ B).card = n)) =
      samp B p (fun S => bit (S.card = n)) := by
  rw [samp_restrict a (by intro S _; simp)]
  exact samp_congr fun S m => by rw [inter_eq_left.mpr m]

def slopeFactor (D : ℕ) (p : ℝ) := 1-p+p*(D-1:ℝ)

def excessTerm (D : ℕ) (p : ℝ) (j : ℕ) := ((j-D : ℕ) : ℝ) * (1-p)^j


namespace Net

variable [Fintype V] (G : Net V) {D : ℕ}

def loadCost (p : ℝ) (c : V) :=
  samp (univ.erase c) p (fun S => bit
    (needy (G.N c) (G.bank c) S ∧ ¬ safe (G.N c) (G.slice c) S))

def light (p : ℝ) (c : V) :=
  samp (univ.erase c) p (fun S => bit (free (G.N c) (G.bank c) S))

def spill (D : ℕ) (p : ℝ) (c : V) := ∑ i ∈ G.N c, excessTerm D p (G.deg i)

theorem expected (D : ℕ) (p : ℝ) (c : V) :
    samp univ p (G.supplement D c) =
    (1-p)*(1-p)^G.deg c + (((1-p)*oneMass (G.deg c) p (1-p) - (1-p)*G.light p c) +
      2*(((1-p)*oneMass (G.deg c) p (1-p)+(1-p)*G.loadCost p c)/D))/3 := by
  have a : samp univ p (fun S => bit (G.miss S c)) = (1-p)*(1-p)^G.deg c := by
    simp only [miss,bit_and,samp_absent (mem_univ c),samp_small (G.neigh_sub c),
      samp_no,deg]
  have b : samp univ p (fun S => bit (G.once S c)) =
      (1-p)*oneMass (G.deg c) p (1-p) := by
    simp only [once,bit_and,samp_absent (mem_univ c),samp_small (G.neigh_sub c),
      samp_one,deg]
  have w : samp univ p (fun S => bit (G.waiver S c)) = (1-p)*G.light p c := by
    simp only [waiver,bit_and,samp_absent (mem_univ c),light]
  have h : samp univ p (fun S => bit (G.busy S c)) = (1-p)*G.loadCost p c := by
    unfold busy loadCost
    simp only [bit_and,samp_absent (mem_univ c)]
  unfold supplement
  rw [samp_add,samp_div,samp_add,samp_sub,samp_mul,samp_div,samp_add,a,b,w,h]

theorem load_le (hp : p ∈ Set.Icc (0:ℝ) 1) (c : V) :
    G.loadCost p c ≤ win (G.deg c) p := by
  rw [deg,← win_block (G.neigh_sub c)]
  exact samp_mono hp fun _ _ => bit_imp fun h => h.1.1

theorem low_le (hp : p ∈ Set.Icc (0:ℝ) 1)
    (mn : ∀ i, D ≤ G.deg i) (eq : G.deg c = D) :
    G.loadCost p c + bonus D p ≤ win D p := by
  have e : (G.N c).card = D := eq
  have h := split_star hp (G.neigh_sub c) (G.slice c) (fun i _ => G.slice_sub c i)
    (fun i m => by rw [G.slice_size m,e]; exact Nat.sub_le_sub_right (mn i) 1)
  rw [← e]
  apply le_trans (add_le_add_right h (G.loadCost p c))
  rw [← win_block (G.neigh_sub c),loadCost,← samp_add]
  refine samp_mono hp fun S _ => ?_
  by_cases b : safe (G.N c) (G.slice c) S
  · simp [b,b.1]
  rw [bit_false b,add_zero]
  exact bit_imp fun k => k.1.1

theorem trade (hp : p ∈ Set.Icc (0:ℝ) 1) (hD : 2 ≤ D)
    (hr : 1-p ≤ p*(D-1:ℝ)) (e : D ≤ G.deg c) :
    (1-p)*oneMass (G.deg c) p (1-p)*G.loadCost p c ≤
      slopeFactor D p * win (G.deg c) p * G.light p c +
        p*oneMass (G.deg c) p (1-p)*win (G.deg c) p * G.spill D p c := by
  have h := neighbor_trade hp (show 1 ≤ D by omega) hr (G.neigh_sub c) (le_trans hD e)
    (R := G.bank c) (fun i m => G.bank_sub m) (fun i _ => mem_insert_self _ _)
  have a : (∑ i ∈ G.N c, ((((G.bank c i).card-D : ℕ) : ℝ) * (1-p)^(G.bank c i).card)) =
      G.spill D p c :=
    sum_congr rfl fun i m => by rw [G.bank_size m,excessTerm]
  rw [a] at h
  apply le_trans _ h
  have u := hp.1
  have v := sub_nonneg.mpr hp.2
  apply mul_le_mul_of_nonneg_left _ (by unfold oneMass; positivity)
  exact samp_mono hp fun _ _ => bit_imp And.left

end Net
end
end TwoDemand

/-!
# Local compensation and transport of excess costs
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

variable {D r : ℕ}

def tilt (D r : ℕ) (p : ℝ) :=
  2*(1-p)/(3*D) - (1-p)^2 * oneMass r p (1-p) / (3*slopeFactor D p * win r p)

def transport (D r : ℕ) (p : ℝ) :=
  (1-p)*p*oneMass r p (1-p) / (3*slopeFactor D p)

def baseCost (D r : ℕ) (p : ℝ) :=
  2*(1-p)/(3*D) + (1-p)^r * ((1-p)*(1-2/(3*D)) +
    p*(1-(1-p)/slopeFactor D p)/3*r)

def rebate (D r : ℕ) (p : ℝ) := if r = D then bonus D p else 0

/-- The comparison only needs the lower end of the degree range. -/
structure Rate (D : ℕ) (p : ℝ) : Prop where
  deg : 2 ≤ D
  prob : p ∈ Set.Ioc (0:ℝ) 1
  odds : 1-p ≤ p*(D-1:ℝ)
  room : (D:ℝ)*(1-p)*oneMass D p (1-p) ≤ 2*slopeFactor D p*win D p

theorem one_drop (a : Rate D p) (d : D ≤ r) :
    oneMass r p (1-p) ≤ oneMass D p (1-p) := by
  have z := a.prob.1
  have s := sub_nonneg.mpr a.prob.2
  have two := a.deg
  induction r, d using Nat.le_induction with
  | base => rfl
  | succ r d ih =>
    apply le_trans _ ih
    have u : r.succ - 1 = (r-1)+1 := by omega
    have l : (D:ℝ) ≤ r := by exact_mod_cast d
    have j : ((r:ℝ)+1)*(1-p) ≤ r := by nlinarith [a.odds]
    rw [oneMass,oneMass,Nat.cast_succ,u,pow_succ]
    convert mul_le_mul_of_nonneg_right j (show 0 ≤ p*(1-p)^(r-1) by positivity)
      using 1 <;> ring

theorem one_power (n : ℕ) (p : ℝ) :
    (1-p)*oneMass n p (1-p) = n*p*(1-p)^n := by
  cases n with
  | zero => simp [oneMass]
  | succ n => rw [oneMass,Nat.succ_sub_one,pow_succ]; ring

theorem factor_pos (a : Rate D p) : 0 < slopeFactor D p := by
  have d : (2:ℝ) ≤ D := by exact_mod_cast a.deg
  have h := a.prob
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h.2) (mul_pos h.1 (by linarith))

theorem tilt_nn (a : Rate D p) (d : D ≤ r) : 0 ≤ tilt D r p := by
  have dd : (0:ℝ) < D := by exact_mod_cast (show 0 < D from lt_of_lt_of_le (by decide) a.deg)
  have z := a.prob.1
  have s := sub_nonneg.mpr a.prob.2
  have h := factor_pos a
  have w := win_pos (a.deg.trans d) a.prob
  have h' := (mul_le_mul_of_nonneg_left (one_drop a d) (mul_nonneg dd.le s)).trans
    (a.room.trans (mul_le_mul_of_nonneg_left
      (win_growth (Set.Ioc_subset_Icc_self a.prob) d) (by positivity)))
  rw [tilt,sub_nonneg]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left h' s]

theorem transport_le (a : Rate D p) (d : D ≤ r) :
    transport D r p ≤ transport D D p := by
  have h := factor_pos a
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_drop a d)
      (mul_nonneg (sub_nonneg.mpr a.prob.2) a.prob.1.le)) (by positivity)

private theorem mix {s m w h j x u b e q : ℝ}
    (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) (hj : 0 < j)
    (k : 0 ≤ 2*s/(3*j) - s^2*m/(3*h*w))
    (save : x+b ≤ w) (link : s*m*x ≤ h*w*u + q*m*w*e) :
    (s*m - s*u + 2*((s*m+s*x)/j))/3 ≤
      2*s/(3*j)*(m+w) + (s*m)*(1-s/h)/3 -
        (2*s/(3*j) - s^2*m/(3*h*w))*b + s*q*m/(3*h)*e := by
  have L := mul_le_mul_of_nonneg_left link (show 0 ≤ s/(3*h*w) by positivity)
  have R := mul_le_mul_of_nonneg_left save k
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) L + R

private theorem collapse (D r : ℕ) (p : ℝ) :
    (1-p)*(1-p)^r + (2*(1-p)/(3*D)*(oneMass r p (1-p) + win r p) +
      ((1-p)*oneMass r p (1-p))*(1-(1-p)/slopeFactor D p)/3) =
      baseCost D r p := by
  rw [win_eq,show oneMass r p (1-p) + (1-(1-p)^r - oneMass r p (1-p)) = 1-(1-p)^r by ring,
    one_power,baseCost]
  ring

namespace Net

variable [Fintype V] (G : Net V)

omit [Fintype V] in
theorem spill_nn (D : ℕ) (hp : p ≤ 1) (c : V) : 0 ≤ G.spill D p c := by
  have := sub_nonneg.mpr hp
  apply sum_nonneg
  intros
  unfold excessTerm
  positivity

theorem expected_le (a : Rate D p) (mn : ∀ i, D ≤ G.deg i) (c : V) :
    samp univ p (G.supplement D c) ≤
      baseCost D (G.deg c) p - tilt D (G.deg c) p * rebate D (G.deg c) p +
        transport D D p * G.spill D p c := by
  have hp := Set.Ioc_subset_Icc_self a.prob
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D from lt_of_lt_of_le (by decide) a.deg)
  have j := mn c
  have u : G.loadCost p c + rebate D (G.deg c) p ≤ win (G.deg c) p := by
    unfold rebate
    by_cases e : G.deg c = D
    · rw [ite_eq_left e,e]
      exact G.low_le hp mn e
    rw [ite_eq_right e,add_zero]
    exact G.load_le hp c
  have k := mix (sub_nonneg.mpr hp.2) (win_pos (a.deg.trans j) a.prob)
    (factor_pos a) hd (tilt_nn a j) u (G.trade hp a.deg a.odds j)
  have q := mul_le_mul_of_nonneg_right (transport_le a j) (G.spill_nn D hp.2 c)
  rw [G.expected,← collapse,tilt]
  unfold transport at *
  linarith only [k,q]

theorem spill_sum (D : ℕ) (p : ℝ) :
    ∑ c, G.spill D p c = ∑ c, G.deg c * excessTerm D p (G.deg c) := by
  have w (c : V) : G.spill D p c =
      ∑ i, if c ∈ G.N i then excessTerm D p (G.deg i) else 0 := by
    rw [← sum_filter]
    have u : univ.filter (fun i => c ∈ G.N i) = G.N c := by
      ext i
      exact ⟨fun m => G.rev (mem_filter.mp m).2,fun m =>
        mem_filter.mpr ⟨mem_univ i,G.rev m⟩⟩
    rw [u]; rfl
  simp_rw [w]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  simp [deg]

end Net
end
end TwoDemand

/-!
# Thinning on a finite mesh via the derivative of expected cost
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

def savings (D n : ℕ) (t : ℝ) :=
  ∑ i ∈ range n, t * bonus D (i*t)

def charge (D j : ℕ) (p b : ℝ) :=
  p - bit (j = D) * b + (baseCost D j p - tilt D j p * rebate D j p) +
    transport D D p * (j * excessTerm D p j)


namespace Net

variable [Fintype V] (G : Net V) {D : ℕ}

theorem advance {v : ℝ} (mn : ∀ i, D ≤ G.deg i) (z : 0 ≤ v)
    (h : 0 < t) (e : v+t ≤ 1) :
    samp univ (v+t) G.price - samp univ v G.price ≤
      ∑ c, (1-bit (G.deg c = D) * bonus D v)*t := by
  have vv : v ∈ Set.Icc (0:ℝ) 1 := ⟨z,by linarith⟩
  have k : v < v+t := lt_add_of_pos_right _ h
  obtain ⟨u,⟨hu,hu'⟩,eq⟩ := exists_hasDerivAt_eq_slope
    (fun w => samp univ w G.price) (fun w => ∑ c, G.marginal w c) k
    (fun w _ => (samp_slope _ w _).continuousAt.continuousWithinAt)
    (fun w _ => samp_slope _ w _)
  have ui : u ∈ Set.Icc (0:ℝ) 1 := ⟨z.trans hu.le, hu'.le.trans e⟩
  rw [add_sub_cancel_left,eq_div_iff h.ne'] at eq
  rw [← eq,sum_mul]
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ h.le
  by_cases a : G.deg c = D
  · rw [bit_true a,one_mul]
    exact G.marginal_low ui vv hu.le mn a
  rw [bit_false a,zero_mul,sub_zero]
  exact G.marginal_le ui c

theorem mesh (mn : ∀ i, D ≤ G.deg i) (ht : 0 < t)
    (n : ℕ) (e : (n:ℝ)*t ≤ 1) :
    samp univ (n*t) G.price ≤
      ∑ c, ((n:ℝ)*t - bit (G.deg c = D) * savings D n t) := by
  induction n with
  | zero => simp [savings,price,G.thin_empty]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at e ⊢
    have h := G.advance mn (show 0 ≤ (n:ℝ)*t by positivity) ht e
    have w := ih (by linarith)
    rw [sub_le_iff_le_add] at h
    refine h.trans ((add_le_add le_rfl w).trans ?_)
    rw [← sum_add_distrib]
    refine le_of_eq (sum_congr rfl (fun c _ => ?_))
    rw [savings,savings,sum_range_succ]
    ring

/-- The coefficient in a uniform bound can use any rigorous
lower estimate for the savings on the minimum degree class. -/
theorem charge_le (mn : ∀ i, D ≤ G.deg i) (a : Rate D p)
    {n : ℕ} {b : ℝ} (ht : 0 < t) (eq : n*t = p) (lo : b ≤ savings D n t) :
    G.gamma ≤ ∑ c, charge D (G.deg c) p b := by
  have hp := Set.Ioc_subset_Icc_self a.prob
  have h := G.mesh mn ht n (eq ▸ hp.2)
  rw [eq] at h
  have l : samp univ p G.price ≤ ∑ c, (p-bit (G.deg c = D)*b) :=
    h.trans (sum_le_sum fun c _ =>
      sub_le_sub_left (mul_le_mul_of_nonneg_left lo (bit_nn _)) _)
  have hD := a.deg
  have m : G.gamma ≤ samp univ p (fun S => G.price S + ∑ i, G.supplement D i S) := by
    rw [← samp_const (univ : Finset V) p G.gamma]
    exact samp_mono hp (fun S _ => G.complete_sample mn (by omega) S)
  rw [samp_add,samp_sum _ _ univ (G.supplement D)] at m
  apply le_trans m
  apply le_trans (add_le_add l (sum_le_sum (fun c _ => G.expected_le a mn c)))
  simp only [charge,sum_add_distrib,← mul_sum,G.spill_sum,add_assoc]
  exact le_rfl

end Net
end
end TwoDemand

/-!
# Reducing an unbounded degree range to two checks
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

variable {D j : ℕ}

def curve (D : ℕ) (p x : ℝ) :=
  (1-p)*(1-2/(3*D)) + p*(1-(1-p)/slopeFactor D p)/3*x +
    transport D D p * x * (x-D)

def swing (D : ℕ) (p x : ℝ) := curve D p x - (1-p)*curve D p (x+1)

def above (D : ℕ) (p : ℝ) (j : ℕ) :=
  p + 2*(1-p)/(3*D) + (1-p)^j * curve D p j

def flat (D : ℕ) (p b : ℝ) :=
  p - b + baseCost D D p - tilt D D p * bonus D p

theorem swing_step (a : Rate D p) (large : 2 ≤ p*D)
    {x : ℝ} (hx : (D:ℝ) ≤ x) : swing D p x ≤ swing D p (x+1) := by
  have hp := a.prob.1
  have hs := sub_nonneg.mpr a.prob.2
  have ht := factor_pos a
  have nn : 0 ≤ transport D D p := by unfold transport oneMass; positivity
  have u : 0 ≤ 1 - (1-p)/slopeFactor D p := by
    apply sub_nonneg.mpr
    apply (div_le_one ht).mpr
    exact le_add_of_nonneg_right (hs.trans a.odds)
  have w : 0 ≤ p*(2*x-D+3)-2 := by nlinarith
  unfold swing curve
  linarith only [mul_nonneg nn w, mul_nonneg (sq_nonneg p) u]

theorem above_step (a : Rate D p) (large : 2 ≤ p*D)
    (start : 0 ≤ swing D p D) (h : D ≤ j) : above D p (j+1) ≤ above D p j := by
  have l : 0 ≤ swing D p j := by
    induction j,h using Nat.le_induction with
    | base => exact start
    | succ j h ih =>
      rw [Nat.cast_succ]
      exact ih.trans (swing_step a large (by exact_mod_cast h))
  have hs := sub_nonneg.mpr a.prob.2
  rw [swing,sub_nonneg] at l
  rw [above,above,Nat.cast_succ,pow_succ,mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left l (by positivity)) _

theorem above_charge (g : D < j) (p b : ℝ) :
    charge D j p b = above D p j := by
  have z : j ≠ D := g.ne'
  rw [charge,bit_false z,rebate,ite_eq_right z,excessTerm,Nat.cast_sub g.le,
    above,baseCost,curve]
  ring

theorem flat_charge (D : ℕ) (p b : ℝ) : charge D D p b = flat D p b := by
  simp only [charge,bit_true trivial,rebate,ite_true,excessTerm,Nat.sub_self,Nat.cast_zero,
    flat]
  ring

structure Envelope (D : ℕ) (p b f e : ℝ) : Prop where
  rate : Rate D p
  large : 2 ≤ p*D
  start : 0 ≤ swing D p D
  eq : flat D p b ≤ f
  lt : above D p (D+1) ≤ f - e
  saved : 0 ≤ e

theorem Envelope.bound {b f e : ℝ} (w : Envelope D p b f e)
    (h : D ≤ j) : charge D j p b ≤ f - bit (D < j) * e := by
  rcases h.eq_or_lt with rfl|g
  · simpa [flat_charge] using w.eq
  rw [above_charge g,bit_true g,one_mul]
  apply le_trans _ w.lt
  exact antitoneOn_nat_Ici_of_succ_le (f := above D p) (fun _ h => above_step w.rate w.large w.start h)
    (Nat.le_succ D) g.le (show D+1 ≤ j from g)

namespace Net

variable [Fintype V] (G : Net V)

theorem sharp {n : ℕ} {b f e : ℝ} (mn : ∀ i, D ≤ G.deg i)
    (w : Envelope D p b f e) (ht : 0 < t)
    (eq : n*t = p) (lo : b ≤ savings D n t) :
    G.gamma ≤ Fintype.card V * f - (univ.filter (fun i => D < G.deg i)).card * e := by
  apply le_trans (G.charge_le mn w.rate ht eq lo)
  apply le_trans (sum_le_sum (fun i _ => w.bound (mn i)))
  rw [sum_sub_distrib,← sum_mul,sum_bit,sum_const,card_univ,nsmul_eq_mul]

end Net
end
end TwoDemand

/-!
# Integer certificates for all points of the mesh
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

namespace Grid

def tail (d x y : ℕ) := (x+y)^d - (y^d+d*x*y^(d-1))

def score (d a l : ℕ) :=
  tail d (a*l^(d-1)) ((l-a)*tail (d-1) a (l-a))

/-- The same denominator is used throughout a row. -/
def tally (d a l : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i z => z + score d (i*a) l)

theorem tail_nat (d x y : ℕ) : (tail d x y : ℝ) = twoMass d x y := by
  have a : 0 ≤ twoMass d x y := by
    induction d with
    | zero => simp [twoMass,oneMass]
    | succ d h =>
      rw [two_next]
      unfold oneMass
      positivity
  have k : y^d+d*x*y^(d-1) ≤ (x+y)^d := by
    unfold twoMass oneMass at a
    have t : (y:ℝ)^d + d*x*(y:ℝ)^(d-1) ≤ ((x:ℝ)+y)^d := by linarith
    exact_mod_cast t
  rw [tail,Nat.cast_sub k,twoMass,oneMass]
  push_cast
  ring

theorem scale (d : ℕ) (x y z : ℝ) :
    twoMass d (x/z) (y/z) = twoMass d x y / z^d := by
  cases d with
  | zero => simp [twoMass,oneMass]
  | succ d =>
    rw [twoMass,twoMass,oneMass,oneMass,Nat.succ_sub_one,← add_div,
      div_pow,div_pow,div_pow,sub_div,sub_div,pow_succ z]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem score_real {d a l : ℕ} (hd : 0 < d) (h : a ≤ l) (z : 0 < l) :
    bonus d (a/l) = (score d a l : ℝ) / ((l:ℝ)^d)^d := by
  have u : (0:ℝ) < l := by exact_mod_cast z
  have k : 1-(a:ℝ)/l = ((l:ℝ)-a)/l := by field_simp
  have eq : (l:ℝ)^d = (l:ℝ)*(l:ℝ)^(d-1 : ℕ) := by
    exact (congrArg (fun n => (l:ℝ)^n) (Nat.sub_add_cancel hd).symm).trans
      (pow_succ' _ _)
  have v : (a:ℝ)/l = ((a:ℝ)*(l:ℝ)^(d-1 : ℕ))/((l:ℝ)^d) := by
    rw [eq]
    field_simp
  have w : (1-(a:ℝ)/l) * win (d-1) ((a:ℝ)/l) =
      (((l:ℝ)-a)*twoMass (d-1) a (l-a:ℝ))/((l:ℝ)^d) := by
    rw [win,k,scale,div_mul_div_comm,← eq]
  rw [bonus,w,v,scale,score,tail_nat]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_pow,tail_nat,Nat.cast_sub h]

theorem tally_sum (d a l n : ℕ) :
    (tally d a l n : ℝ) = ∑ i ∈ range n, (score d (i*a) l : ℝ) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change ((tally d a l n + score d (n*a) l : ℕ) : ℝ) = _
    rw [Nat.cast_add,ih,sum_range_succ]

theorem savings_eq {d n a l : ℕ} (hd : 0 < d) (z : 0 < l) (h : n*a ≤ l) :
    savings d n (a/l) = (a*tally d a l n : ℝ) / (l*((l:ℝ)^d)^d) := by
  rw [tally_sum,mul_sum,sum_div,savings]
  apply sum_congr rfl
  intro i m
  have u := (Nat.mul_le_mul_right a (mem_range.mp m).le).trans h
  rw [← mul_div_assoc,← Nat.cast_mul,score_real hd u z,div_mul_div_comm]

theorem saved {d n a l b q : ℕ} (hd : 0 < d) (z : 0 < l) (h : n*a ≤ l)
    (w : 0 < q) (cert : b * (l*(l^d)^d) ≤ a * tally d a l n * q) :
    (b:ℝ)/q ≤ savings d n (a/l) := by
  rw [savings_eq hd z h]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast cert

end Grid
end
end TwoDemand

/-!
# A validated table of degree prices
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

/-- Coefficients in millionths. The correction is per vertex strictly above d. -/
def Priced (d f e : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : Net V), (∀ i, d ≤ G.deg i) →
    G.gamma ≤ Fintype.card V * (f/1000000:ℝ) -
      (univ.filter (fun i => d < G.deg i)).card * (e/1000000:ℝ)

theorem quoted {d n a b f e : ℕ} (hd : 0 < d) (hn : 0 < n)
    (ha : 0 < a) (hu : a ≤ 1000)
    (cert : b * ((n*1000)*((n*1000)^d)^d) ≤ a * Grid.tally d a (n*1000) n * 1000000000)
    (w : Envelope d (a/1000) (b/1000000000) (f/1000000) (e/1000000)) :
    Priced d f e := by
  intro V _ G mn
  have h := Grid.saved hd (by positivity) (Nat.mul_le_mul_left n hu)
    (by decide : 0 < 1000000000) cert
  exact G.sharp (n := n) (t := (a:ℝ)/(n*1000)) mn w (by positivity)
    (by field_simp) (by simpa using h)

set_option maxHeartbeats 700000 in
theorem row6 : Priced 6 491352 6406 := by
  refine quoted (n := 1024) (a := 358) (b := 7608927)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row7 : Priced 7 453169 6811 := by
  refine quoted (n := 1024) (a := 328) (b := 5822261)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row8 : Priced 8 420978 6218 := by
  refine quoted (n := 1024) (a := 305) (b := 4833974)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row9 : Priced 9 393470 5748 := by
  refine quoted (n := 1024) (a := 285) (b := 4068656)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row10 : Priced 10 369675 4916 := by
  refine quoted (n := 1024) (a := 269) (b := 3625330)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row11 : Priced 11 348870 4486 := by
  refine quoted (n := 1024) (a := 254) (b := 3171708)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row12 : Priced 12 330511 3743 := by
  refine quoted (n := 1024) (a := 242) (b := 2936287)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row13 : Priced 13 314177 3186 := by
  refine quoted (n := 1024) (a := 231) (b := 2713902)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row14 : Priced 14 299539 2736 := by
  refine quoted (n := 1024) (a := 221) (b := 2515887)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row15 : Priced 15 286338 2333 := by
  refine quoted (n := 1024) (a := 212) (b := 2352007)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row16 : Priced 16 274366 1929 := by
  refine quoted (n := 1024) (a := 204) (b := 2230623)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row17 : Priced 17 263450 1771 := by
  refine quoted (n := 1024) (a := 196) (b := 2053645)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row18 : Priced 18 253455 1539 := by
  refine quoted (n := 1024) (a := 189) (b := 1932653)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

set_option maxHeartbeats 700000 in
theorem row19 : Priced 19 244264 1205 := by
  refine quoted (n := 1024) (a := 183) (b := 1872233)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Set.mem_Ioc,swing,curve,flat,above,baseCost,tilt,transport,
      slopeFactor,bonus,win,twoMass,oneMass]

end
end TwoDemand

/-!
# The maximum cut bound for the first degrees
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

namespace Net

variable (G : Net V)

def edgeCount (S T : Finset V) := ∑ x ∈ S, (T ∩ G.N x).card

theorem swap (S T : Finset V) : G.edgeCount S T = G.edgeCount T S := by
  have k (T : Finset V) (x : V) :
      (T ∩ G.N x).card = ∑ y ∈ T, if y ∈ G.N x then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  unfold edgeCount
  simp_rw [k]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    by simp only [show i ∈ G.N j ↔ j ∈ G.N i from ⟨fun h => G.rev h,fun h => G.rev h⟩]

variable [Fintype V]

theorem cut_side (mn : ∀ i, 3 ≤ G.deg i)
    (best : ∀ T, G.edgeCount T Tᶜ ≤ G.edgeCount S Sᶜ) : G.Solves Sᶜ := by
  intro i n
  have m : i ∈ S := by simpa using n
  have a := best (S.erase i)
  have e : G.edgeCount (S.erase i) (insert i Sᶜ) =
      (S.erase i ∩ G.N i).card + G.edgeCount (S.erase i) Sᶜ := by
    rw [G.swap,G.swap (S.erase i) Sᶜ,edgeCount,sum_insert n]
    rfl
  rw [compl_erase,e] at a
  have l : S.erase i ∩ G.N i = S ∩ G.N i := by
    ext x
    by_cases h : x = i <;> simp [h,G.loopless]
  have s : G.edgeCount S Sᶜ = (Sᶜ ∩ G.N i).card + G.edgeCount (S.erase i) Sᶜ :=
    (add_sum_erase _ _ m).symm
  have eq : G.deg i = (S ∩ G.N i).card + (Sᶜ ∩ G.N i).card := by
    rw [← card_union_of_disjoint
      ((disjoint_compl_right.mono_left inter_subset_left).mono_right inter_subset_left),
      ← union_inter_distrib_right,sup_compl_eq_top]
    simp [deg]
  rw [s,l] at a
  have := mn i
  omega

theorem half (mn : ∀ i, 3 ≤ G.deg i) : G.gamma ≤ Fintype.card V * (1/2:ℝ) := by
  obtain ⟨S,_,k⟩ := (univ : Finset (Finset V)).exists_max_image
    (fun T => G.edgeCount T Tᶜ) univ_nonempty
  have a := G.gamma_le (G.cut_side mn (S := S) fun T => k T (mem_univ T))
  have b := G.gamma_le (G.cut_side mn (S := Sᶜ) fun T => by
    rw [compl_compl,G.swap Sᶜ]
    exact k T (mem_univ T))
  rw [compl_compl] at b
  have w : (S.card:ℝ) + Sᶜ.card = Fintype.card V := by
    exact_mod_cast card_add_card_compl S
  linarith

end Net
end
end TwoDemand

/-!
# The total excess over one quarter is strictly below two
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

def premium (d : ℕ) : ℕ :=
  if d < 19 then
    [0,0,0,250000,250000,250000,241352,203169,170978,143470,
     119675,98870,80511,64177,49539,36338,24366,13450,3455][d]?.getD 0
  else 0

def extra (d : ℕ) := premium d / (1000000:ℝ)

theorem extra_nn (d : ℕ) : 0 ≤ extra d := by unfold extra; positivity

theorem extras (I : Finset ℕ) : ∑ d ∈ I, extra d ≤ (1999350:ℝ)/1000000 := by
  have s : ∑ d ∈ range 19, premium d = 1999350 := by
    norm_num [sum_range_succ,premium,List.getElem?_cons_succ]
  have v : ∑ d ∈ range 19, extra d = (1999350:ℝ)/1000000 := by
    unfold extra
    rw [← sum_div,← Nat.cast_sum,s,Nat.cast_ofNat]
  rw [← v]
  have k : ∑ d ∈ I, extra d = ∑ d ∈ I ∩ range 19, extra d :=
    (sum_subset inter_subset_left (fun d hd hm => by
      have a : ¬ d < 19 := fun u => hm (mem_inter.mpr ⟨hd,mem_range.mpr u⟩)
      simp [extra,premium,a])).symm
  rw [k]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => extra_nn _)

theorem Priced.le {d f e : ℕ} (h : Priced d f e) {W : Type} [Fintype W]
    (G : Net W) (mn : ∀ i, d ≤ G.deg i) :
    G.gamma ≤ Fintype.card W * (f/1000000:ℝ) :=
  (h W G mn).trans (sub_le_self _ (by positivity))

theorem profile {W : Type} [Fintype W] (G : Net W) {d : ℕ} (hd : 3 ≤ d)
    (mn : ∀ i, d ≤ G.deg i) : G.gamma ≤ Fintype.card W * (1/4 + extra d) := by
  by_cases k : 19 ≤ d
  · apply (row19.le G fun i => k.trans (mn i)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := extra_nn d
    norm_num
    linarith
  by_cases l : d ≤ 5
  · apply (G.half fun i => hd.trans (mn i)).trans
    have e : premium d = 250000 := by interval_cases d <;> decide
    norm_num [extra,e]
  have v : 6 ≤ d := by omega
  have u : d ≤ 18 := by omega
  interval_cases d
  · convert row6.le G mn using 1
    norm_num [extra, show premium 6 = 241352 by decide]
  · convert row7.le G mn using 1
    norm_num [extra, show premium 7 = 203169 by decide]
  · convert row8.le G mn using 1
    norm_num [extra, show premium 8 = 170978 by decide]
  · convert row9.le G mn using 1
    norm_num [extra, show premium 9 = 143470 by decide]
  · convert row10.le G mn using 1
    norm_num [extra, show premium 10 = 119675 by decide]
  · convert row11.le G mn using 1
    norm_num [extra, show premium 11 = 98870 by decide]
  · convert row12.le G mn using 1
    norm_num [extra, show premium 12 = 80511 by decide]
  · convert row13.le G mn using 1
    norm_num [extra, show premium 13 = 64177 by decide]
  · convert row14.le G mn using 1
    norm_num [extra, show premium 14 = 49539 by decide]
  · convert row15.le G mn using 1
    norm_num [extra, show premium 15 = 36338 by decide]
  · convert row16.le G mn using 1
    norm_num [extra, show premium 16 = 24366 by decide]
  · convert row17.le G mn using 1
    norm_num [extra, show premium 17 = 13450 by decide]
  · convert row18.le G mn using 1
    norm_num [extra, show premium 18 = 3455 by decide]

end
end TwoDemand

/-!
# Transferring any minimum degree estimate to residual demands
-/

namespace TwoDemand
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {S T X Y A B : Finset V} {c i j x y : V} {p t : ℝ}

namespace Net
variable {W I : Type} (G : Net W) (H : W → Net I)

/-- Copies indexed by I. Each vertex has its own graph across copies. -/
def combine : Net (W × I) where
  N x := (G.N x.1 ×ˢ {x.2}) ∪ ({x.1} ×ˢ (H x.1).N x.2)
  loopless := by
    rintro ⟨u,a⟩
    simp [G.loopless,(H u).loopless]
  rev := by
    rintro ⟨u,a⟩ ⟨v,b⟩ m
    simp only [mem_union,mem_product,mem_singleton] at m ⊢
    rcases m with ⟨w,rfl⟩|⟨rfl,w⟩
    · exact Or.inl ⟨G.rev w,rfl⟩
    · exact Or.inr ⟨rfl,(H u).rev w⟩

theorem combine_deg (u : W) (a : I) :
    (G.combine H).deg (u,a) = G.deg u + (H u).deg a := by
  have e : Disjoint (G.N u ×ˢ ({a} : Finset I)) (({u} : Finset W) ×ˢ (H u).N a) := by
    rw [disjoint_left]
    rintro ⟨v,b⟩ m h
    obtain rfl := mem_singleton.mp (mem_product.mp h).1
    exact G.loopless _ (mem_product.mp m).1
  change (_ ∪ _ : Finset (W × I)).card = _
  rw [card_union_of_disjoint e,card_product,card_product]
  simp [deg]

variable [Fintype W] [Fintype I]

def layer (A : Finset (W × I)) (a : I) := univ.filter fun u => (u,a) ∈ A

theorem layer_sum (A : Finset (W × I)) :
    ∑ a, (layer A a).card = A.card := by
  have h : univ.filter (fun x : W × I => x ∈ A) = A := by ext; simp
  conv => rhs; rw [← h,card_filter,Fintype.sum_prod_type,sum_comm]
  simp only [layer,card_filter]

omit [Fintype I] in
theorem layer_lower {A : Finset (W × I)} (h : (G.combine H).Solves A)
    (a : I) (u : W) (m : u ∉ layer A a) :
    2 ≤ (layer A a ∩ G.N u).card + (H u).deg a := by
  have v := h (u,a) (fun r => m (mem_filter.mpr ⟨mem_univ _,r⟩))
  have e : A ∩ (G.N u ×ˢ ({a} : Finset I)) = (layer A a ∩ G.N u) ×ˢ {a} := by
    ext ⟨x,b⟩
    by_cases t : b = a
    · simp [t,layer,and_assoc]
    simp [Ne.symm t]
  have k : 2 ≤ (A ∩ (G.N u ×ˢ ({a} : Finset I) ∪ {u} ×ˢ (H u).N a)).card := by
    convert v using 2
    ext y
    simp [combine]
  rw [Finset.inter_union_distrib_left,e] at k
  apply k.trans
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · simp
  · apply le_trans (card_le_card inter_subset_right)
    simp [deg]

theorem cheap [Nonempty I] {c : ℝ} {A : Finset (W × I)}
    (cost : (A.card:ℝ) ≤ Fintype.card (W × I) * c) :
    ∃ a, ((layer A a).card:ℝ) ≤ Fintype.card W * c := by
  by_contra! bad
  have h := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset I).Nonempty)
    (fun a _ => bad a)
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,layer_sum] at h
  rw [Fintype.card_prod,Nat.cast_mul] at cost
  linarith

abbrev Labels (d : ℕ) := Fin (d+1) × Bool

def links (d r : ℕ) : Net (Labels d) where
  N a := if r = 0 then univ.erase a else if r = 1 then {(a.1,!a.2)} else ∅
  loopless := by
    rintro ⟨u,b⟩
    split_ifs <;> cases b <;> simp
  rev := by
    rintro ⟨u,a⟩ ⟨v,b⟩
    by_cases t : r = 0
    · simpa [t] using (fun k : (u,a) ≠ (v,b) => k.symm)
    by_cases t' : r = 1
    · cases a <;> cases b <;> simp [t',eq_comm]
    simp [t,t']

theorem links_zero (d : ℕ) (a : Labels d) : d ≤ (links d 0).deg a := by
  simp [deg,links,card_erase_of_mem (mem_univ a),Labels,Fintype.card_prod]
  omega

theorem links_one (d : ℕ) (a : Labels d) : (links d 1).deg a = 1 := by
  simp [deg,links]

theorem links_two (d : ℕ) (a : Labels d) : (links d 2).deg a = 0 := by
  simp [deg,links]

/-- A positive demand r requires degree at least d - 2 + r. -/
theorem residual {d : ℕ} {c : ℝ}
    (bound : ∀ (U : Type) [Fintype U] (K : Net U), (∀ v, d ≤ K.deg v) →
      K.gamma ≤ Fintype.card U * c)
    (r : W → ℕ) (ok : ∀ u, r u ≤ 2 ∧ (0 < r u → d + r u ≤ G.deg u + 2)) :
    ∃ T : Finset W, (T.card:ℝ) ≤ Fintype.card W * c ∧
      ∀ u ∉ T, r u ≤ (T ∩ G.N u).card := by
  let K := G.combine fun u => links d (r u)
  have mn : ∀ v, d ≤ K.deg v := by
    rintro ⟨u,a⟩
    unfold K
    rw [G.combine_deg]
    have h := ok u
    rcases (show r u = 0 ∨ r u = 1 ∨ r u = 2 by omega) with w|w|w
    · rw [w]; exact le_add_left (links_zero d a)
    · rw [w,links_one]; omega
    · rw [w,links_two]; omega
  obtain ⟨A,h,e⟩ := K.optimal
  obtain ⟨a,s⟩ := cheap (e.le.trans (bound _ K mn))
  refine ⟨_,s,fun u m => ?_⟩
  have v := G.layer_lower (fun u => links d (r u)) h a u m
  have k := (ok u).1
  rcases (show r u = 0 ∨ r u = 1 ∨ r u = 2 by omega) with w|w|w
  · omega
  · rw [w,links_one] at v; omega
  · rw [w,links_two] at v; omega

end Net

theorem price_profile {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {d : ℕ} (hd : 3 ≤ d) (r : W → ℕ)
    (ok : ∀ u, r u ≤ 2 ∧ (0 < r u → d + r u ≤ G.degree u + 2)) :
    ∃ T : Finset W, (T.card:ℝ) ≤ Fintype.card W * (1/4 + extra d) ∧
      ∀ u ∉ T, r u ≤ (T.filter (G.Adj u)).card := by
  let K : Net W := {
    N := fun u => G.neighborFinset u
    loopless := fun i => by simp
    rev := by
      intro i j m
      exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm }
  have h : ∀ u, r u ≤ 2 ∧ (0 < r u → d + r u ≤ K.deg u + 2) := by
    simpa [K,Net.deg] using ok
  obtain ⟨T,c,w⟩ := K.residual (fun _ _ L => profile L hd) r h
  refine ⟨T,c,fun u m => ?_⟩
  have e : T.filter (G.Adj u) = T ∩ K.N u := by ext; simp [K]
  rw [e]
  exact w u m

end
end TwoDemand

theorem Conjectures.PaperProblems.SummableTwoDomination : (by
  classical
  exact
    ∃ b : ℕ → ℝ, (∀ d, 0 ≤ b d) ∧ Summable b ∧ (∑' d, b d) < 2 ∧
      ∀ d : ℕ, 3 ≤ d →
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ),
          (∀ v, r v ≤ 2 ∧ (0 < r v → d + r v ≤ G.degree v + 2)) →
          ∃ S : Finset V, (S.card : ℝ) ≤ Fintype.card V * (1/4 + b d) ∧
            ∀ v ∉ S, r v ≤ (S.filter (G.Adj v)).card) := by
  classical
  have s : Summable TwoDemand.extra :=
    summable_of_sum_le (fun d => TwoDemand.extra_nn d) TwoDemand.extras
  refine ⟨TwoDemand.extra, TwoDemand.extra_nn, s,
    (s.tsum_le_of_sum_le TwoDemand.extras).trans_lt (by norm_num), ?_⟩
  intro d hd V _ G _ r h
  exact TwoDemand.price_profile G hd r h
