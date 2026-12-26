import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.Bounds
section
/-!
# Arithmetic of the multiplicity bounds

These lemmas start with the counting inequalities. In particular they
do not assume independence of arbitrary columns in the two-side sum.
-/

namespace D7.Bounds

/-- Costs from the groups left after eliminating the smaller multiplicities. -/
theorem high_orders {h d : ℕ} (hh : 5 ≤ h) (hd : 1 ≤ d)
    (cost : (h-2) * (d-d/h) ≤ h+d-1) :
    d < h ∧ d ≤ 2 ∧ (6 ≤ h → d=1) ∧ d+2 < h ∧ h+d < 2*h-2 := by
  have hlo : 5*(d/h) ≤ d := calc
    _ ≤ h*(d/h) := Nat.mul_le_mul_right _ hh
    _ ≤ d := Nat.mul_div_le _ _
  have first := Nat.mul_le_mul_right (d-d/h) (show 3 ≤ h-2 by omega)
  have lt : d<h := by omega
  rw [Nat.div_eq_of_lt lt, Nat.sub_zero] at cost
  have d2 : d≤2 := by
    by_contra! he
    have step := Nat.mul_le_mul_left (h-3) he
    have eq : (h-2)*d=(h-3)*d+d := by
      rw [show h-2=h-3+1 by omega, add_mul, one_mul]
    omega
  have d1 : 6≤h → d=1 := by
    intro h6
    by_contra hn
    have : d=2 := by omega
    rw [this] at cost
    omega
  exact ⟨lt,d2,d1,by omega,by omega⟩

/-- The triple allowance in order two is used only on the initial positions. -/
theorem order_two {m ρ t j : ℕ} (hm : 3≤m) (hj : j≤m-1)
    (triple : t≤ρ+1)
    (both : 2*(m-1)+2*j+ρ ≤ 2*m+t)
    (second : 2*(m-1-j)+ρ ≤ m+t) :
    j ≤ 1 ∧ m ≤ 5 ∧ (j=0 → m≤3) ∧ (m=5 → 5 < 7+ρ-t) := by
  omega

/-- An occupied position costs at least two extra units beyond order h. -/
theorem orders_three_four {m h ρ j : ℕ} (hh : h=3 ∨ h=4)
    (hm : h<m) (hρ : 1≤ρ) (hj : j≤m-h+1)
    (both : 2*(m-h+1)+h*j+ρ ≤ 2*m)
    (second : 2*(m-h+1-j)+ρ ≤ m) :
    j ≤ 1 ∧ m ≤ 2*h-1 ∧ (h=3 → m≤5) ∧ (h=4 → m≤7) := by
  rcases hh with rfl | rfl <;> omega

/-- For identical profiles, two surviving vanishing orders leave two
possible degree deficits, one of them confined to three doubled sizes. -/
theorem equal_profiles {d j l s : ℕ} (hd : 1 ≤ d) (hl : 2 ≤ l) (hj : j≤l)
    (hs : d+1 ≤ s) (cost : s*l ≤ j+l+d) :
    (d=1 ∧ l-1≤j ∧ s=2) ∨ (d=2 ∧ j=2 ∧ l=2 ∧ s=3) := by
  have h : d*l≤j+d := by
    have h0 := Nat.mul_le_mul_right l hs
    rw [add_mul,one_mul] at h0
    omega
  by_cases hd1 : d=1
  · left
    rw [hd1,one_mul] at h
    have hs3 : s≤2 := by
      by_contra! h3
      have h4 := Nat.mul_le_mul_right l h3
      omega
    omega
  · right
    have hd2 : 2≤d := by omega
    have low : 2*l+d≤d*l+2 := by
      nlinarith [Nat.mul_le_mul hd2 hl]
    have el : l=2 := by omega
    rw [el] at cost h
    omega

/-- The remaining exponent after cancelling the simple pole at the first
coordinate is two. The second derivative supplies the other s-2 powers. -/
theorem residue_scaling {M : Type*} [CommMonoid M] (t : M) {i j s : ℕ}
    (hi : 2≤i) (hj : 2≤j) (hs : 2≤s) :
    t^(i+j-2) * t^(s-2) = t^s * t^(i-2) * t^(j-2) := by
  simp only [←pow_add]
  congr 1
  omega

end D7.Bounds
end

-- Original module D7.ProfileCounts
section
/-!
# Occupied positions after the one-dimensional reduction

Here h is the first order of change, m is the length of side A, and
a,b are the multiplicities at the unique active size p on side A.
The two indicators g,r describe activity on side B at p and nonzero
*total* change at p. In particular g=1,r=0 is allowed. The list xs
gives the multiplicities elsewhere on B at positions with nonzero
change. The w unused positions on B include all further sizes.
The values k=3,5,6 are the lower bounds from the small-row lemmas.
-/

namespace D7.Profiles

lemma sum_lower {xs : List ℕ} {k : ℕ} (hh : ∀ x ∈ xs, k ≤ x) :
    k*xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,List.sum_cons,Nat.mul_succ]
    have := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    have := hh x (by simp)
    omega

lemma count_triples {xs : List ℕ} (hh : ∀ x ∈ xs, 3 ≤ x) :
    4*xs.length ≤ xs.sum + xs.count 3 := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,List.sum_cons,List.count_cons]
    have := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    have := hh x (by simp)
    by_cases h : x=3
    · simp [h]; omega
    · simp [h]; omega

lemma exact_sum {xs : List ℕ} {k n : ℕ} (hh : ∀ x ∈ xs, k ≤ x)
    (hn : xs.length=n) (hs : xs.sum=k*n) : xs=List.replicate n k := by
  subst n
  induction xs with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,List.sum_cons,Nat.mul_succ] at hs
    have head := hh x (by simp)
    have tail := fun y hy => hh y (List.mem_cons_of_mem x (l:=l) hy)
    have := sum_lower tail
    have xc : x=k := by omega
    rw [List.length_cons,List.replicate_succ,ih tail (by omega),xc,List.length_replicate]

lemma extra_one {xs : List ℕ} {k n : ℕ} (hh : ∀ x ∈ xs, k ≤ x)
    (hn : xs.length=n+1) (hs : xs.sum=k*(n+1)+1) :
    xs.Perm ((k+1)::List.replicate n k) := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x l ih =>
    rw [List.length_cons] at hn
    rw [List.sum_cons,Nat.mul_succ] at hs
    have head := hh x (by simp)
    have tail := fun y hy => hh y (List.mem_cons_of_mem x (l:=l) hy)
    have hl : l.length=n := by omega
    have h := sum_lower tail
    rw [hl] at h
    by_cases he : x=k+1
    · rw [he,exact_sum tail hl (by omega)]
    · have hx : x=k := by omega
      cases n with
      | zero =>
        have hnil : l=[] := List.length_eq_zero_iff.mp hl
        simp [hnil] at hs
        omega
      | succ n =>
        have e := ih tail hl (by omega)
        rw [List.replicate_succ,hx]
        exact (e.cons k).trans (List.Perm.swap _ _ _)

/-- Every assumption is an inequality or a restriction before polynomial
elimination. Inactive groups of size at most h are removable from the
row data but keep their full cost on side B. -/
structure Feasible (h k m a b g r w : ℕ) (xs : List ℕ) : Prop where
  size : h < m
  left : h ≤ a
  fits : a ≤ m
  activity : g ≤ 1
  numerator : r ≤ 1
  cancel : r=0 → g=1
  activeB : g=1 → h ≤ b
  prefixA : r=1 → h+1 ≤ a
  prefixB : r=1 → g=1 → h+1 ≤ b
  few : r=1 → g=0 → b≤h → k≤a
  minimum : ∀ x ∈ xs, k ≤ x
  positions : m-h+1 ≤ xs.length+r
  cost : b+xs.sum+w ≤ h*(xs.length+g)+(m-1)
  length : m ≤ b+xs.sum+w
  last : xs.length+r=m-h+1 → h<a → b≤h
  triples : h=2 → xs.count 3 ≤ 2
  tripleA : h=2 → a=3 → r=1 → g=0 → b≤h → xs.count 3 ≤ 1

end D7.Profiles
end

-- Original module D7.ProfileCases
section
/-!
# Exhaustion of the low-order multiplicity profiles

The cases are deduced for lists of arbitrary length. The list xs is
unordered up to permutation. A spare B position may have the special
size p, another active size, or a new size.
-/

namespace D7.Profiles

variable {m a b g r w : ℕ} {xs : List ℕ}

theorem second_three (c : Feasible 2 3 3 a b g r w xs) :
    (a=3 ∧ g=0 ∧ r=1 ∧ ((xs=[3] ∧ b+w≤1) ∨ (xs=[4] ∧ b+w=0))) ∨
    (2≤a ∧ a≤3 ∧ b=2 ∧ g=1 ∧ r=0 ∧ w=0 ∧ xs=[3,3]) := by
  have lo := sum_lower c.minimum
  have tr := count_triples c.minimum
  have ma := c.minimum
  have k := c.triples rfl
  have t := c.tripleA rfl
  cases c
  by_cases hr : r=0
  · right
    have n : xs.length=2 := by omega
    have s : xs.sum=3*2 := by omega
    have e : xs=[3,3] := exact_sum ma n s
    exact ⟨by omega,by omega,by omega,by omega,hr,by omega,e⟩
  · left
    have n : xs.length=1 := by omega
    have s : xs.sum=3 ∨ xs.sum=4 := by omega
    refine ⟨by omega,by omega,by omega,?_⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp n
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at s
    rcases s with rfl | rfl
    · exact Or.inl ⟨rfl,by simp_all; omega⟩
    · exact Or.inr ⟨rfl,by simp_all; omega⟩

theorem second_four (c : Feasible 2 3 4 a b g r w xs) :
    r=1 ∧ g=0 ∧
    ((a=4 ∧ xs=[3,3] ∧ b+w≤1) ∨
     ((a=3 ∨ a=4) ∧ b=0 ∧ w=0 ∧ xs.Perm [4,3])) := by
  have lo := sum_lower c.minimum
  have tr := count_triples c.minimum
  have ma := c.minimum
  have k := c.triples rfl
  have t := c.tripleA rfl
  cases c
  have n : xs.length=2 := by omega
  have s : xs.sum=6 ∨ xs.sum=7 := by omega
  refine ⟨by omega,by omega,?_⟩
  rcases s with s | s
  · have e : xs=[3,3] := exact_sum ma n s
    have count : xs.count 3 = 2 := by rw [e]; decide
    exact Or.inl ⟨by omega,e,by omega⟩
  · have e : xs.Perm [4,3] := extra_one (n:=1) ma n s
    exact Or.inr ⟨by omega,by omega,by omega,e⟩

theorem second_five (c : Feasible 2 3 5 a b g r w xs) :
    r=1 ∧ g=0 ∧ (a=4 ∨ a=5) ∧ b=0 ∧ w=0 ∧ xs.Perm [4,3,3] := by
  have lo := sum_lower c.minimum
  have tr := count_triples c.minimum
  have ma := c.minimum
  have k := c.triples rfl
  have t := c.tripleA rfl
  cases c
  have n : xs.length=3 := by omega
  have s : xs.sum=10 := by omega
  have e : xs.Perm [4,3,3] := extra_one (n:=2) ma n s
  exact ⟨by omega,by omega,by omega,by omega,by omega,e⟩

/-- At order three the uniform-side test always applies. -/
theorem third (c : Feasible 3 5 m a b g r w xs) (hm : m≤5) :
    a=m ∧ (m=4 ∨ m=5) := by
  have lo := sum_lower c.minimum
  cases c
  omega

/-- The first alternative is eliminated by the two-radii test.
The second admits successive derivatives at a common size.
The last is the sextic square case. -/
theorem fourth (c : Feasible 4 6 m a b g r w xs) (hm : m≤7) :
    (a=m ∧ (m=5 ∨ m=6 ∨ m=7)) ∨
    (m=5 ∧ a=4 ∧ b≥4 ∧ xs.length≥2 ∧ xs.sum≥12) ∨
    (m=7 ∧ a=6 ∧ b=0 ∧ g=0 ∧ r=1 ∧ w=0 ∧ xs=[6,6,6]) := by
  have lo := sum_lower c.minimum
  have h := c.size
  have hl := c.left
  have hf := c.fits
  have hcost := c.cost
  have hpos := c.positions
  have hr := c.numerator
  have hg := c.activity
  have hb : 4*g ≤ b := by
    by_cases he : g=1
    · have := c.activeB he
      omega
    · omega
  by_cases eq : a=m
  · exact Or.inl ⟨eq,by omega⟩
  right
  by_cases small : m=5
  · left
    have he : r=0 := by
      by_contra hne
      have := c.prefixA (by omega)
      omega
    have := c.activeB (c.cancel he)
    omega
  right
  have step : xs.length=m-4 ∧ r=1 := by omega
  have ha := c.prefixA step.2
  have hv := c.last (by omega) (by omega)
  have hg0 : g=0 := by
    by_contra hne
    have := c.prefixB step.2 (by omega)
    omega
  have hk := c.few step.2 hg0 hv
  have E : m=7 ∧ a=6 ∧ b=0 ∧ w=0 ∧ xs.length=3 ∧ xs.sum=18 := by omega
  exact ⟨E.1,E.2.1,E.2.2.1,hg0,step.2,E.2.2.2.1,
    exact_sum c.minimum E.2.2.2.2.1 E.2.2.2.2.2⟩

end D7.Profiles
end
