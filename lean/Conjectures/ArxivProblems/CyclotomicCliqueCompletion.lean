import Mathlib
import Conjectures.ArxivProblems.GeneralizedPaleyStability

/-!
# Exterior twins and exact completion of generalized Paley cliques

Goryainov, Shalaginov and Yip, arXiv:2203.16081v3, Conjectures 4.9
and 4.14, ask about maximality in Propositions 4.6, 4.7, 4.10 and 4.13
in odd characteristic when p does not divide m-1. Their Example 5.9
already exhibits an exceptional subfield. Here we identify all exterior
twins, including nonadjacent twins, and both full completions for every
admissible index, without a congruence or parity restriction.

Martin and Yip, arXiv:2403.04312v2, Theorem 1.5, treat large odd
orders for the line construction. Brouwer, Goryainov, Shalaginov and
Yip, arXiv:2503.09914v2, Proposition 1.2 and Theorem 2.1, give the
local inversion in the Paley case and uniqueness for line seeds in nets.
The corresponding
local equivalence of the two maximality questions for generalized
Paley graphs is already described by S. Goryainov in the SUSTech
2022 talk, slide 50, Problem 5, as located during public-only review.
https://sgoryainov.github.io/SUSTech_Conference_2022_Goryainov_slides.pdf

The indexed ProbXiv record of 17 August 2026 (GPT-5.5 xhigh) gives the
restricted line answer. An indexed listing of an oval attempt was also
reported, with result unverified. We claim no priority on these questions.
https://probxiv.com/problems/on-eigenfunctions-and-maximal-cliques-of-generalised-paley-graphs-of

The argument below was derived independently. Compare the Fermat form
distinction in A. Kontogeorgis, Automorphisms of Fermat like varieties,
Section 3.1, Example 1. The comparison and the second ProbXiv listing
were identified during nonauthor review. The approved generalized
stability module supplies the power test, odd period, field size and
clique classification used for the exceptional field.

* The first part proves a two-translate identity on a complete root set.
* The line theorem uses it even when the two exterior vertices need
  not be adjacent. The circle theorem uses only local edge transport.
* In the original range, d-1 cannot be a positive power of p. Take the
  trace-zero element a as exterior point, or use 1/a and scale by a
  for 4.7. The two circle parameters are 1 and a, respectively.
-/

noncomputable section

namespace OrbitCompletion

open Polynomial

variable {K : Type*} [Field K] {p t : ℕ} {A B : K}

/-- Comparison of two difference polynomials on one complete set of roots.
Only two coefficients need to cancel. -/
lemma compare_at_nodes (ht : 0 < t) (s : Finset K) (hc : s.card = t)
    (ha : ∀ x ∈ s, (x + A)^(t+1) = (x + B)^(t+1))
    (hb : ∀ x ∈ s, (x + 1)^(t+1) = x^(t+1)) :
    (X + C A)^(t+1) - (X + C B)^(t+1) =
      C (A - B) * ((X + 1)^(t+1) - X^(t+1)) := by
  refine sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : s => (i : K)) Subtype.val_injective ?_ ?_)
  · intro i
    simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_C, eval_one,
      ha _ i.property, hb _ i.property, sub_self, mul_zero]
  · rw [Fintype.card_coe, hc]
    apply lt_of_le_of_lt _ (Nat.sub_lt ht (by decide : 0 < 1))
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp only [coeff_sub, coeff_C_mul, coeff_X_add_C_pow, coeff_X_add_one_pow, coeff_X_pow]
    rcases (by omega : k = t ∨ k = t+1 ∨ t+1 < k) with rfl|rfl|h
    · simp [sub_mul]
    · simp
    · simp [Nat.choose_eq_zero_of_lt h, h.ne']

/-- Differentiation separates one of the translates even when the second
binomial coefficient vanishes. The exponent itself must be a unit. -/
lemma isolate_translate (h : A ≠ B) (hu : ((t+1 : ℕ) : K) ≠ 0)
    (he : (X + C A)^(t+1) - (X + C B)^(t+1) =
      C (A - B) * ((X + 1)^(t+1) - X^(t+1))) :
    (X + C A)^t = C (1-B) * (X + 1)^t + C B * X^t := by
  have ha : derivative ((X + 1 : K[X])^(t+1)) =
      C ((t+1 : ℕ) : K) * (X + 1)^t := by
    simpa using derivative_X_add_C_pow (1:K) (t+1)
  have hb := congrArg derivative he
  rw [map_sub, derivative_X_add_C_pow, derivative_X_add_C_pow, derivative_C_mul,
    map_sub derivative, ha, derivative_X_pow, Nat.add_sub_cancel] at hb
  have hd : (X + C A)^t - (X + C B)^t =
      C (A - B) * ((X + 1)^t - X^t) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hu)
    linear_combination hb
  apply mul_left_cancel₀ (C_ne_zero.mpr (sub_ne_zero.mpr h))
  simp only [pow_succ, map_sub, map_one] at he hd ⊢
  linear_combination he - (X + C B) * hd

/-- A row above degree one has a nonzero internal coefficient unless
its index is a positive power of the characteristic. -/
lemma interior (K : Type*) [Field K] [hp : Fact p.Prime] [CharP K p]
    (ht : 2 ≤ t) (h : ¬∃ j : ℕ, 0 < j ∧ t = p^j) :
    ∃ i, 0 < i ∧ i < t ∧ (t.choose i : K) ≠ 0 := by
  obtain ⟨j, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : t ≠ 0) p hp.out.ne_one
  have hj : 0 < p^j := pow_pos hp.out.pos _
  have hm₁ : 1 < m := by
    by_contra! h₀
    have hm₂ : m = 1 := by
      rcases Nat.eq_zero_or_pos m with rfl|h₁
      · simp at he
        omega
      · omega
    rw [hm₂, mul_one] at he
    apply h
    refine ⟨j, ?_, he⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at he
    omega
  refine ⟨p^j, hj, by rw [he]; exact lt_mul_of_one_lt_right hj hm₁, ?_⟩
  have e : (X + 1 : K[X])^t = expand K (p^j) ((X + 1)^m) := by
    rw [he, pow_mul, add_pow_char_pow, one_pow, map_pow, map_add, expand_X, map_one]
  have c := congrArg (fun r : K[X] => r.coeff (1*p^j)) e
  rw [coeff_X_add_one_pow, coeff_expand_mul hj, coeff_X_add_one_pow, Nat.choose_one_right,
    one_mul] at c
  rwa [c, Ne, CharP.cast_eq_zero_iff]

/-- Two complementary terms of a single binomial row suffice.
This argument also works when the terms coincide. -/
theorem rigidity [Fact p.Prime] [CharP K p] (s : Finset K)
    (ht : 2 ≤ t) (hc : s.card = t) (hu : ((t+1 : ℕ) : K) ≠ 0) (h : A ≠ B)
    (ha : ∀ x ∈ s, (x + A)^(t+1) = (x + B)^(t+1))
    (hb : ∀ x ∈ s, (x + 1)^(t+1) = x^(t+1)) :
    A^t = 1-B ∧ ((¬∃ j : ℕ, 0 < j ∧ t = p^j) → 1-B = 0 ∨ 1-B = 1) := by
  have he := isolate_translate h hu (compare_at_nodes (by omega) s hc ha hb)
  have term (i : ℕ) (hi : i < t) (hci : (t.choose i : K) ≠ 0) :
      A^(t-i) = 1-B := by
    have e := congrArg (fun r : K[X] => r.coeff i) he
    rw [coeff_X_add_C_pow, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_add_one_pow,
      coeff_X_pow, ite_eq_right hi.ne, mul_zero, add_zero] at e
    exact mul_right_cancel₀ hci e
  have hc₀ := term 0 (by omega) (by simp)
  rw [Nat.sub_zero] at hc₀
  refine ⟨hc₀, fun ho => ?_⟩
  obtain ⟨i, hi, hil, hci⟩ := interior K ht ho
  have ha₁ := term i hil hci
  have ha₂ := term (t-i) (by omega) (by rwa [Nat.choose_symm hil.le])
  rw [Nat.sub_sub_self hil.le] at ha₂
  have hmul : (1-B) * (1-B) = 1-B := by
    calc
      _ = A^(t-i) * A^i := by rw [ha₁, ha₂]
      _ = 1-B := by rw [← pow_add, Nat.sub_add_cancel hil.le, hc₀]
  by_cases hzero : 1-B = 0
  · exact Or.inl hzero
  exact Or.inr (mul_left_cancel₀ hzero (by rw [hmul, mul_one]))

end OrbitCompletion
end

noncomputable section

namespace OrbitCompletion

open Finset

variable {E : Type*} [Field E] {p n m d q : ℕ} {x u b : E}

def Power (m : ℕ) (x : E) : Prop := ∃ y : E, y^m = x

lemma Power.mul {x y : E} (hx : Power m x) (hy : Power m y) : Power m (x*y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r*s, mul_pow ..⟩

lemma Power.div {x y : E} (hx : Power m x) (hy : Power m y) : Power m (x/y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r/s, div_pow ..⟩

open scoped Classical

variable [Fintype E]

def fixed (E : Type*) [Field E] [Fintype E] (r : ℕ) :=
  univ.filter fun x : E => x^r = x

def roots (E : Type*) [Field E] [Fintype E] (d : ℕ) :=
  univ.filter fun x : E => x^d = 1

def block (q m : ℕ) (u : E) :=
  univ.filter fun x : E => x^q = x ∧ Power m (x-u)

@[simp] lemma fixed_iff {r : ℕ} : x ∈ fixed E r ↔ x^r = x := by simp [fixed]
@[simp] lemma roots_iff : x ∈ roots E d ↔ x^d = 1 := by simp [roots]

@[simp] lemma block_iff : x ∈ block q m u ↔ x^q = x ∧ Power m (x-u) := by
  simp [block]

/-- Size, clique property and exact closed common neighborhood. -/
def Completion (m d k : ℕ) (S T : Finset E) : Prop :=
  S.card = d ∧ S ⊆ T ∧ T.card = k ∧
  (∀ x ∈ T, ∀ y ∈ T, Power m (x-y)) ∧
  (∀ z, z ∈ T ↔ ∀ x ∈ S, Power m (z-x))

def Special (p d : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ d-1 = p^j

def plane (q d : ℕ) (u : E) :=
  (fixed E ((d-1)^2)).image fun z => u+(u-u^q)*z

def extendBy (S : Finset E) (z : E) (d : ℕ) :=
  if (-1:E)^d = 1 then insert z S else S

def size (E : Type*) [Field E] (p d : ℕ) :=
  if Special p d then (d-1)^2 else d + if (-1:E)^d = 1 then 1 else 0

structure Data (E : Type*) [Field E] [Fintype E] (p n m d : ℕ) : Prop where
  order : Fintype.card E = (p^n)^2
  hm : 2 ≤ m
  hd : 3 ≤ d
  split : m*d = p^n+1

namespace Data

variable (R : Data E p n m d)
include R

lemma range_d : d < p^n := by
  have := (Nat.mul_le_mul_right d R.hm).trans_eq R.split
  have := R.hd
  omega

lemma big : 1 < p^n := by have := R.range_d; have := R.hd; omega

lemma period (x : E) : (x^p^n)^p^n = x := by
  rw [← pow_mul, ← pow_two, ← R.order, FiniteField.pow_card]

lemma power (x : E) : Power m x ↔ x^d = (x^p^n)^d :=
  SquareSupport.power_pair R.order R.big (by have := R.hm; omega)
    (by have := R.hd; omega) R.split x

lemma unit (w : E) (hw : w ∈ roots E d) : w^p^n * w = 1 := by
  rw [← pow_succ, ← R.split, mul_comm, pow_mul, roots_iff.mp hw, one_pow]

lemma roots_card : (roots E d).card = d := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have h : IsPrimitiveRoot (g:E) ((p^n)^2-1) := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, hg, Nat.card_units,
      Nat.card_eq_fintype_card, R.order]
  have hq := R.big
  have hd := R.hd
  have hdiv : d ∣ (p^n)^2-1 := by
    rw [show (p^n)^2-1 = (p^n+1)*(p^n-1) by simpa using Nat.sq_sub_sq (p^n) 1,
      ← R.split]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  obtain ⟨t,ht⟩ := hdiv
  have hq' : 1 < (p^n)^2 := one_lt_pow₀ hq (by decide)
  have hζ := h.pow (by omega) (ht.trans (mul_comm _ _))
  have he : roots E d = Polynomial.nthRootsFinset d (1:E) := by
    ext x
    exact roots_iff.trans (Polynomial.mem_nthRootsFinset (by omega : 0 < d) _).symm
  rw [he, hζ.card_nthRootsFinset]

lemma npos : 0 < n := by
  have h := R.big
  by_contra! h₀
  simp [Nat.eq_zero_of_le_zero h₀] at h

variable [hp : Fact p.Prime] [CharP E p]

omit hp in
lemma dunit : (d : E) ≠ 0 := by
  have h := congrArg (fun a : ℕ => (a : E)) R.split
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, CharP.cast_eq_zero E p,
    zero_pow R.npos.ne', Nat.cast_one, zero_add] at h
  exact right_ne_zero_of_mul_eq_one h

lemma flip (x : E) (hx : Power m x) : Power m (-x) := by
  have h : Power m (-1:E) := (R.power _).mpr (by rw [neg_one_pow_char_pow])
  simpa using h.mul hx

lemma rev {x y : E} (h : Power m (x-y)) : Power m (y-x) := by
  simpa using R.flip _ h

lemma line {x y : E} (hx : x^p^n = x) (hy : y^p^n = y) : Power m (x-y) :=
  (R.power _).mpr (by rw [sub_pow_char_pow, hx, hy])

omit [CharP E p] in
lemma outside : ∃ u : E, u^p^n ≠ u := by
  by_contra! h
  have hf := SquareSupport.subfield_card R.order R.npos (dvd_mul_right ..)
  have hg : (univ.filter fun z : E => z^p^n = z) = univ := by ext; simp [h]
  rw [hg, card_univ, R.order] at hf
  have := R.big
  nlinarith

lemma trace (u : E) : (u-u^p^n)^p^n = -(u-u^p^n) := by
  rw [sub_pow_char_pow, R.period, neg_sub]

lemma oriented (hu : u^p^n ≠ u) :
    Power m (u-u^p^n) ↔ (-1:E)^d = 1 := by
  have h₀ := pow_ne_zero d (sub_ne_zero.mpr hu.symm)
  rw [R.power, R.trace, ← neg_one_mul (u-u^p^n), mul_pow]
  exact ⟨fun h => mul_right_cancel₀ h₀ (by rw [← h, one_mul]), fun h => by rw [h, one_mul]⟩

end Data
end OrbitCompletion
end

noncomputable section

namespace OrbitCompletion

open Finset
open scoped Classical

variable {E : Type*} [Field E] {p n m d q : ℕ} {x y u b c : E}

/-- A reciprocal change of chart. Division by zero assigns the new
center to the old center, so the image includes the marked point. -/
def turn (u b c x : E) := b+c/(x-u)

lemma turn_twice (hc : c ≠ 0) (u b x : E) :
    turn b u c (turn u b c x) = x := by
  simp [turn, div_div_cancel₀ hc]

lemma turn_inj (hc : c ≠ 0) (u b : E) : Function.Injective (turn u b c) :=
  Function.LeftInverse.injective (turn_twice hc u b)

lemma turn_surj (hc : c ≠ 0) (u b : E) : Function.Surjective (turn u b c) :=
  Function.RightInverse.surjective (turn_twice hc b u)

variable [Fintype E] [Fact p.Prime] [CharP E p]
namespace Data
variable (R : Data E p n m d)
include R

/-- An orbit parameter other than one has a preimage on the base line. -/
lemma preimage {w : E} (hw : w ∈ roots E d) (h₁ : w ≠ 1) (u : E) :
    (turn 1 u (u-u^p^n) w)^p^n = turn 1 u (u-u^p^n) w := by
  have hq := R.unit w hw
  have hw₀ : w^p^n ≠ 1 := by
    intro hh
    rw [hh, one_mul] at hq
    exact h₁ hq
  unfold turn
  rw [add_pow_char_pow, div_pow, R.trace, sub_pow_char_pow, one_pow]
  have h := sub_ne_zero.mpr h₁
  have h' := sub_ne_zero.mpr hw₀
  field_simp
  linear_combination (u^p^n-u) * hq

lemma seed_iff (hu : u^p^n ≠ u) (x : E) :
    x ∈ insert u (block (p^n) m u) ↔ turn u 1 (u-u^p^n) x ∈ roots E d := by
  by_cases h : x = u
  · simp [h, turn]
  have hgap := sub_ne_zero.mpr hu.symm
  have hn := sub_ne_zero.mpr h
  have ht : turn u 1 (u-u^p^n) x = (x-u^p^n)/(x-u) := by
    unfold turn
    field_simp
    ring
  have hmem (hx : x^p^n = x) :
      Power m (x-u) ↔ turn u 1 (u-u^p^n) x ∈ roots E d := by
    rw [R.power, sub_pow_char_pow, hx, ht, roots_iff, div_pow, div_eq_iff (pow_ne_zero d hn),
      one_mul, eq_comm]
  rw [mem_insert, or_iff_right h, block_iff]
  refine ⟨fun h => (hmem h.1).mp h.2, fun hz => ?_⟩
  have h₁ : turn u 1 (u-u^p^n) x ≠ 1 := by
    intro h'
    rw [ht, div_eq_iff hn, one_mul] at h'
    exact hu (sub_right_inj.mp h')
  have hx := R.preimage hz h₁ u
  rw [turn_twice hgap] at hx
  exact ⟨hx, (hmem hx).mpr hz⟩

lemma seed_image (hu : u^p^n ≠ u) :
    (insert u (block (p^n) m u)).image (turn u 1 (u-u^p^n)) = roots E d := by
  ext w
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (R.seed_iff hu _).mp hx
  obtain ⟨x, rfl⟩ := turn_surj (sub_ne_zero.mpr hu.symm) u 1 w
  exact mem_image_of_mem _ ((R.seed_iff hu _).mpr h)

lemma seed_card (hu : u^p^n ≠ u) :
    (insert u (block (p^n) m u)).card = d := by
  rw [← card_image_of_injective _ (turn_inj (sub_ne_zero.mpr hu.symm) u 1),
    R.seed_image hu, R.roots_card]

lemma block_card (hu : u^p^n ≠ u) : (block (p^n) m u).card = d-1 := by
  have h := R.seed_card hu
  rw [card_insert_of_notMem (by simp [hu])] at h
  omega

end Data
end OrbitCompletion
end

noncomputable section

namespace OrbitCompletion

open Finset
open scoped Classical

variable {E : Type*} [Field E] {p n m d q : ℕ} {x y u b c : E}

variable [Fintype E] [Fact p.Prime] [CharP E p] {v : E}
namespace Data
variable (R : Data E p n m d)
include R

/-- An exterior vertex containing a complete block is strongly constrained,
even if it is not adjacent to the vertex defining that block. -/
lemma constrain (hu : u^p^n ≠ u) (hv : v^p^n ≠ v)
    (h : block (p^n) m u ⊆ block (p^n) m v) :
    if Special p d then v ∈ plane (p^n) d u else v = u ∨ v = u^p^n := by
  let l := u-u^p^n
  let A := (u-v)/l
  let B := (u-v^p^n)/l
  have hl : l ≠ 0 := sub_ne_zero.mpr hu.symm
  have hA : A^p^n = 1-B := by
    unfold A B
    have he : l^p^n = -l := R.trace u
    rw [div_pow, he, sub_pow_char_pow]
    field_simp
    unfold l
    ring
  have hab : A ≠ B := by
    unfold A B
    rw [Ne, div_left_inj₀ hl, sub_right_inj]
    exact hv.symm
  let f := fun x : E => (x-u)/l
  let s := (block (p^n) m u).image f
  have inj : Function.Injective f := fun _ _ he =>
    sub_left_inj.mp ((div_left_inj₀ hl).mp he)
  have hcard : s.card = d-1 := by
    unfold s
    rw [card_image_of_injective _ inj, R.block_card hu]
  have hd := R.hd
  have he : d-1+1 = d := by omega
  have hc := rigidity (p := p) s (by omega) hcard
    (by rw [he]; exact R.dunit) hab
  rw [he] at hc
  have h₁ (z : E) (hz : z ∈ s) : (z+A)^d = (z+B)^d := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx₀,hx₁⟩ := block_iff.mp (h hx)
    rw [R.power, sub_pow_char_pow, hx₀] at hx₁
    unfold f A B
    rw [← add_div, ← add_div, sub_add_sub_cancel, sub_add_sub_cancel,
      div_pow, div_pow, hx₁]
  have h₂ (z : E) (hz : z ∈ s) : (z+1)^d = z^d := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx₀,hx₁⟩ := block_iff.mp hx
    rw [R.power, sub_pow_char_pow, hx₀] at hx₁
    have hx' : f x + 1 = (x-u^p^n)/l := by
      unfold f
      rw [← div_self hl, ← add_div]
      unfold l
      rw [sub_add_sub_cancel]
    rw [hx', div_pow, ← hx₁]
    exact (div_pow ..).symm
  obtain ⟨h₃, h₄⟩ := hc h₁ h₂
  rw [← hA] at h₃ h₄
  split
  · rename_i hs
    obtain ⟨j, _, hj⟩ := hs
    have hdbl : A^((d-1)^2) = A := by
      rw [pow_two, pow_mul, h₃, ← pow_mul, mul_comm, pow_mul, h₃, R.period]
    have hneg : (-A)^((d-1)^2) = -A := by
      rw [← neg_one_mul, mul_pow, hdbl, hj, ← pow_mul, neg_one_pow_char_pow, neg_one_mul]
    refine mem_image.mpr ⟨-A, fixed_iff.mpr hneg, ?_⟩
    change u+l*(-((u-v)/l)) = v
    rw [mul_neg, mul_div_cancel₀ _ hl]
    ring
  · rename_i hs
    rcases h₄ hs with h₀|h₁
    · have ha₀ : A = 0 := by rw [← R.period A, h₀, zero_pow (by have := R.big; omega : p^n ≠ 0)]
      unfold A at ha₀
      rw [div_eq_zero_iff, or_iff_left hl, sub_eq_zero] at ha₀
      exact Or.inl ha₀.symm
    have ha₁ : A = 1 := by rw [← R.period A, h₁, one_pow]
    unfold A l at ha₁
    rw [div_eq_iff hl, one_mul, sub_right_inj] at ha₁
    exact Or.inr ha₁

end Data
end OrbitCompletion
end

noncomputable section

namespace OrbitCompletion

open Finset
open scoped Classical

variable {E : Type*} [Field E] {p n m d q : ℕ} {x y u b c : E}

variable [Fintype E] [Fact p.Prime] [CharP E p]

/-- The affine plane maps onto the same subfield under the change
of chart with leading coefficient one. -/
lemma turn_plane (h : Special p d) (hu : u^q ≠ u) :
    (plane q d u).image (turn u 1 (u-u^q)) = fixed E ((d-1)^2) := by
  have hl := sub_ne_zero.mpr hu.symm
  have formula (z : E) : turn u 1 (u-u^q) (u+(u-u^q)*z) = 1+z⁻¹ := by
    rw [turn, add_sub_cancel_left, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  unfold plane
  rw [image_image]
  obtain ⟨j, _, hj⟩ := h
  rw [hj, ← pow_mul]
  ext w
  constructor
  · intro hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    rw [fixed_iff, Function.comp_apply, formula, add_pow_char_pow, one_pow,
      inv_pow, fixed_iff.mp hz]
  intro hw
  refine mem_image.mpr ⟨(w-1)⁻¹, ?_, ?_⟩
  · rw [fixed_iff, inv_pow, sub_pow_char_pow, fixed_iff.mp hw, one_pow]
  rw [Function.comp_apply, formula, inv_inv, add_sub_cancel]

namespace Data
variable (R : Data E p n m d)
include R

omit [Fact p.Prime] [CharP E p] in
lemma on_orbit {z : E} (hz : z ∈ roots E d) : z^p^n = z^(d-1) := by
  have ho := R.unit z hz
  have hn : z ≠ 0 := right_ne_zero_of_mul_eq_one ho
  apply mul_right_cancel₀ hn
  rw [ho, ← pow_succ, Nat.sub_add_cancel (by have := R.hd; omega), roots_iff.mp hz]

omit [Fact p.Prime] [CharP E p] in
lemma orbit_in_fixed : roots E d ⊆ fixed E ((d-1)^2) := by
  intro z hz
  have he := R.on_orbit hz
  rw [fixed_iff, pow_two, pow_mul, ← he, ← pow_mul, mul_comm, pow_mul, ← he, R.period]

/-- The entire orbit witnesses the odd period. The reverse direction
of the verified high-threshold classification makes the field a clique. -/
lemma exceptional_field (h : Special p d) :
    let F := fixed E ((d-1)^2)
    F.card = (d-1)^2 ∧ (∀ x ∈ F, ∀ y ∈ F, Power m (x-y)) ∧ (-1:E)^d = 1 := by
  obtain ⟨j, hj, he⟩ := h
  have hd := R.hd
  have hlt : j < n := by
    by_contra! hne
    have := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hne
    have := R.range_d
    omega
  have hodd := SquareSupport.odd_power (S := roots E d) R.order hj hlt
    (by rw [R.roots_card]; omega) (fun z hz => by rw [R.on_orbit hz, he])
  have hd' : d = p^j+1 := by omega
  have hdv : j*2 ∣ n*2 := by
    obtain ⟨l,_,hl⟩ := hodd
    rw [hl]
    exact Nat.mul_dvd_mul_right (dvd_mul_right ..) _
  let F := fixed E ((p^j)^2)
  have hcard : F.card = (p^j)^2 := by
    unfold F fixed
    rw [← pow_mul]
    exact SquareSupport.subfield_card R.order (by omega) hdv
  have hzero : (0:E) ∈ F := by rw [fixed_iff, zero_pow (by have := (Fact.out : p.Prime).pos; positivity : (p^j)^2 ≠ 0)]
  have hone : (1:E) ∈ F := fixed_iff.mpr (one_pow _)
  have hs := Conjectures.ArxivProblems.GeneralizedPaleyStability E p n m d
    R.order R.hm R.hd R.split
  have hc := (hs.2 F hzero hone).mpr (Or.inr ⟨j, ⟨hj, hodd, by rw [hd'],
    by have : 2 ≤ p^j := by omega
       nlinarith⟩, hcard, fun _ => fixed_iff⟩)
  rw [he]
  refine ⟨hcard, hc.1, ?_⟩
  rw [hd', pow_succ, neg_one_pow_char_pow, neg_mul_neg, one_mul]

lemma seed_in_plane (h : Special p d) (hu : u^p^n ≠ u) :
    insert u (block (p^n) m u) ⊆ plane (p^n) d u := by
  rw [← image_subset_image_iff (turn_inj (sub_ne_zero.mpr hu.symm) u 1),
    R.seed_image hu, turn_plane h hu]
  exact R.orbit_in_fixed

lemma plane_card (h : Special p d) (hu : u^p^n ≠ u) :
    (plane (p^n) d u).card = (d-1)^2 := by
  rw [← card_image_of_injective _ (turn_inj (sub_ne_zero.mpr hu.symm) u 1),
    turn_plane h hu]
  exact (R.exceptional_field h).1

lemma plane_clique (h : Special p d) (hu : u^p^n ≠ u)
    {x y : E} (hx : x ∈ plane (p^n) d u) (hy : y ∈ plane (p^n) d u) :
    Power m (x-y) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨_,hc,h₁⟩ := R.exceptional_field h
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  exact ((R.oriented hu).mpr h₁).mul (hc a ha b hb)

end Data
end OrbitCompletion
end

noncomputable section

namespace OrbitCompletion

open Finset
open scoped Classical

variable {E : Type*} [Field E] {p n m d q : ℕ} {x y u b c : E}

variable [Fintype E] [Fact p.Prime] [CharP E p] {v : E}
namespace Data
variable (R : Data E p n m d)
include R

lemma conjugate (u : E) : block (p^n) m u = block (p^n) m (u^p^n) := by
  ext x
  rw [block_iff, block_iff]
  refine and_congr_right fun h => ?_
  rw [R.power, R.power, sub_pow_char_pow, sub_pow_char_pow, R.period, h, eq_comm]

/-- Exact exterior fibers, with no adjacency assumption on the pair. -/
theorem twins (hu : u^p^n ≠ u) (hv : v^p^n ≠ v) :
    block (p^n) m u = block (p^n) m v ↔
      if Special p d then v ∈ plane (p^n) d u else v = u ∨ v = u^p^n := by
  refine ⟨fun h => R.constrain hu hv h.subset, fun h => ?_⟩
  split at h
  · rename_i he
    refine eq_of_subset_of_card_le ?_ (by rw [R.block_card hu, R.block_card hv])
    intro x hx
    have hx' := R.seed_in_plane he hu (mem_insert_of_mem hx)
    exact block_iff.mpr ⟨(block_iff.mp hx).1, R.plane_clique he hu hx' h⟩
  rcases h with rfl|rfl
  · rfl
  exact R.conjugate _

omit R [Fact p.Prime] [CharP E p] in
lemma ordinary_mem (x u : E) :
    x ∈ extendBy (insert u (block (p^n) m u)) (u^p^n) d ↔
      (x = u^p^n ∧ (-1:E)^d = 1) ∨ x = u ∨ x ∈ block (p^n) m u := by
  unfold extendBy
  split <;> simp [*]

lemma regular_clique (hu : u^p^n ≠ u) :
    let T := extendBy (insert u (block (p^n) m u)) (u^p^n) d
    ∀ x ∈ T, ∀ y ∈ T, Power m (x-y) := by
  have hr (x : E) (hx : x ∈ block (p^n) m u) : Power m (x-u^p^n) := by
    rw [R.conjugate u] at hx
    exact (block_iff.mp hx).2
  have h₀ : Power m (0:E) := (R.power 0).mpr (by rw [zero_pow (by have := R.big; omega : p^n ≠ 0)])
  dsimp only
  intro x hx y hy
  rw [ordinary_mem] at hx hy
  rcases hx with ⟨rfl,hδ⟩|rfl|hx <;> rcases hy with ⟨rfl,hδ'⟩|rfl|hy
  · rwa [sub_self]
  · exact R.rev ((R.oriented hu).mpr hδ)
  · exact R.rev (hr _ hy)
  · exact (R.oriented hu).mpr hδ'
  · rwa [sub_self]
  · exact R.rev (block_iff.mp hy).2
  · exact hr _ hx
  · exact (block_iff.mp hx).2
  exact R.line (block_iff.mp hx).1 (block_iff.mp hy).1

/-- Complete the seed consisting of an exterior vertex and its block. -/
theorem line_complete (hu : u^p^n ≠ u) :
    let S := insert u (block (p^n) m u)
    Completion m d (size E p d) S
      (if Special p d then plane (p^n) d u else extendBy S (u^p^n) d) := by
  intro S
  have hmem (z : E) (h : ∀ x ∈ S, Power m (z-x)) :
      z ∈ block (p^n) m u ∨
        (if Special p d then z ∈ plane (p^n) d u else z = u ∨ z = u^p^n) := by
    by_cases hz : z^p^n = z
    · exact Or.inl (block_iff.mpr ⟨hz, h _ (mem_insert_self ..)⟩)
    refine Or.inr (R.constrain hu hz ?_)
    intro x hx
    exact block_iff.mpr ⟨(block_iff.mp hx).1, R.rev (h _ (mem_insert_of_mem hx))⟩
  split
  · rename_i he
    have hs := R.seed_in_plane he hu
    refine ⟨R.seed_card hu, hs, ?_, fun _ hx _ hy => R.plane_clique he hu hx hy, ?_⟩
    · simpa [size, he] using R.plane_card he hu
    refine fun z => ⟨fun hz x hx => R.plane_clique he hu hz (hs hx), fun h => ?_⟩
    rcases hmem z h with hz|hz
    · exact hs (mem_insert_of_mem hz)
    simpa [he] using hz
  rename_i he
  have hs : S ⊆ extendBy S (u^p^n) d := by
    unfold extendBy
    split
    · exact subset_insert ..
    exact Subset.rfl
  have hc := R.regular_clique hu
  refine ⟨R.seed_card hu, hs, ?_, hc, ?_⟩
  · have hq : u^p^n ∉ S := by
      simp only [S, mem_insert, block_iff, R.period]
      simp [hu, Ne.symm hu]
    have hcard : S.card = d := R.seed_card hu
    by_cases h : (-1:E)^d = 1
    · simp [size, he, extendBy, h, hq, hcard]
    simp [size, he, extendBy, h, hcard]
  refine fun z => ⟨fun hz x hx => hc _ hz x (hs hx), fun h => ?_⟩
  rcases hmem z h with hz|hz
  · exact hs (mem_insert_of_mem hz)
  rw [ite_eq_right he] at hz
  rcases hz with rfl|rfl
  · exact hs (mem_insert_self ..)
  have hδ := (R.oriented hu).mp (R.rev (h _ (mem_insert_self ..)))
  exact (ordinary_mem _ _).mpr (Or.inl ⟨rfl,hδ⟩)

end Data
end OrbitCompletion
end

noncomputable section

namespace OrbitCompletion

open Finset
open scoped Classical

variable {E : Type*} [Field E] {p n m d q : ℕ} {x y u b c : E}

variable [Fintype E] [Fact p.Prime] [CharP E p] {v : E}
namespace Data
variable (R : Data E p n m d)
include R

/-- The reciprocal map respects edges within the closed neighborhood
of its center. It need not preserve arbitrary edges of the graph. -/
lemma within (hc : Power m c) (hx : Power m (x-u)) (hy : Power m (y-u))
    (h : Power m (x-y)) (b : E) : Power m (turn u b c x - turn u b c y) := by
  rw [turn, turn, add_sub_add_left_eq_sub]
  by_cases hx₀ : x = u
  · rw [hx₀, sub_self, div_zero, zero_sub]
    exact R.flip _ (hc.div hy)
  by_cases hy₀ : y = u
  · rw [hy₀, sub_self, div_zero, sub_zero]
    exact hc.div hx
  rw [div_sub_div _ _ (sub_ne_zero.mpr hx₀) (sub_ne_zero.mpr hy₀),
    mul_comm (x-u) c, ← mul_sub, sub_sub_sub_cancel_right]
  exact (hc.mul (R.rev h)).div (hx.mul hy)

lemma push {S : Finset E} (hc : Power m c) (hus : u ∈ S)
    (hs : ∀ x ∈ S, Power m (x-u)) (hz : ∀ x ∈ S, Power m (v-x)) (b : E) :
    ∀ y ∈ S.image (turn u b c), Power m (turn u b c v - y) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact R.within hc (hz _ hus) (hs _ hx) (hz _ hx) b

lemma transport {S T : Finset E} {k : ℕ} (hc : Power m c) (hc₀ : c ≠ 0)
    (hu : u ∈ S) (h : Completion m d k S T) (b : E) :
    Completion m d k (S.image (turn u b c)) (T.image (turn u b c)) := by
  obtain ⟨hs,hi,ht,hc',he⟩ := h
  have hj := turn_inj hc₀ u b
  have hs' (x : E) (hx : x ∈ S) := hc' _ (hi hx) _ (hi hu)
  refine ⟨(card_image_of_injective _ hj).trans hs, image_subset_image hi,
    (card_image_of_injective _ hj).trans ht, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨a',ha',rfl⟩ := mem_image.mp hy
    exact R.within hc (hc' _ ha _ (hi hu)) (hc' _ ha' _ (hi hu)) (hc' _ ha _ ha') b
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact R.push hc hu hs' ((he _).mp ha) b
  intro hz
  have hb : b ∈ S.image (turn u b c) := by
    simpa [turn] using mem_image_of_mem (turn u b c) hu
  have hback : ∀ y ∈ S.image (turn u b c), Power m (y-b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [turn, add_sub_cancel_left]
    exact hc.div (hs' _ hx)
  refine mem_image.mpr ⟨turn b u c z, (he _).mpr ?_, turn_twice hc₀ b u z⟩
  intro x hx
  have hp := R.push hc hb hback hz u _ (mem_image_of_mem _ (mem_image_of_mem _ hx))
  rwa [turn_twice hc₀] at hp

end Data
end OrbitCompletion
end

noncomputable section

namespace OrbitCompletion

open Finset
open scoped Classical

variable {E : Type*} [Field E] {p n m d q : ℕ} {x y u b c : E}

lemma turn_scale (b u c : E) :
    turn u b (b*c) = (fun z => b*z) ∘ turn u 1 c := by
  funext x
  simp [turn, mul_add, mul_div_assoc]

lemma turn_extra (hu : u^q ≠ u) (b : E) : turn u b (b*(u-u^q)) (u^q) = 0 := by
  rw [turn, ← neg_sub (u^q) u, mul_neg, neg_div, mul_div_cancel_right₀ _
    (sub_ne_zero.mpr hu), add_neg_cancel]

variable [Fintype E] [Fact p.Prime] [CharP E p]

namespace Data
variable (R : Data E p n m d)
include R

lemma scale_power (u : E) (h : (-(b^p^n))^d = b^d) :
    Power m (b*(u-u^p^n)) := by
  rw [R.power, mul_pow, mul_pow b, R.trace, mul_neg, ← neg_mul, mul_pow, h]

/-- The image of the exterior seed and its full completion. The extra
point, when present in the ordinary case, becomes the center. -/
theorem circle_complete (hb : b ≠ 0) (h : (-(b^p^n))^d = b^d) :
    let S := (roots E d).image fun z => b*z
    Completion m d (size E p d) S
      (if Special p d then (fixed E ((d-1)^2)).image (fun z => b*z)
       else extendBy S 0 d) := by
  obtain ⟨u, hu⟩ := R.outside
  let l := u-u^p^n
  let S := insert u (block (p^n) m u)
  have hl : l ≠ 0 := sub_ne_zero.mpr hu.symm
  have ht := R.transport (R.scale_power u h) (mul_ne_zero hb hl)
    (mem_insert_self ..) (R.line_complete hu) b
  have he (T : Finset E) : T.image (turn u b (b*l)) =
      (T.image (turn u 1 l)).image (fun z => b*z) := by
    rw [turn_scale, image_image]
  have hs : S.image (turn u b (b*l)) = (roots E d).image fun z => b*z := by
    rw [he, R.seed_image hu]
  change Completion m d (size E p d) (S.image (turn u b (b*l))) _ at ht
  rw [hs] at ht
  dsimp only
  by_cases h₀ : Special p d
  · rw [ite_eq_left h₀, he, turn_plane h₀ hu] at ht
    rwa [ite_eq_left h₀]
  rw [ite_eq_right h₀] at ht ⊢
  by_cases h₁ : (-1:E)^d = 1
  · unfold extendBy at ht ⊢
    rw [ite_eq_left h₁, image_insert, turn_extra hu, hs] at ht
    rwa [ite_eq_left h₁]
  unfold extendBy at ht ⊢
  rw [ite_eq_right h₁, hs] at ht
  rwa [ite_eq_right h₁]

end Data
end OrbitCompletion
end

open OrbitCompletion

theorem Conjectures.ArxivProblems.CyclotomicCliqueCompletion : (by
  classical
  exact ∀ (E : Type*) [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p]
      (n m d : ℕ), 0 < n → Fintype.card E = (p^n)^2 →
      2 ≤ m → 3 ≤ d → m*d = p^n+1 →
    let q := p^n
    let H := fun x : E => ∃ y : E, y^m = x
    let B := fun u : E => Finset.univ.filter fun x : E => x^q = x ∧ H (x-u)
    let D := Finset.univ.filter fun w : E => w^d = 1
    let F := Finset.univ.filter fun z : E => z^((d-1)^2) = z
    let U := fun u : E => F.image fun z => u+(u-u^q)*z
    let J := ∃ j : ℕ, 0 < j ∧ d-1 = p^j
    let k := if J then (d-1)^2 else d + if (-1:E)^d = 1 then 1 else 0
    let A := fun (S : Finset E) (z : E) => if (-1:E)^d = 1 then insert z S else S
    let C := fun S T : Finset E =>
      S.card = d ∧ S ⊆ T ∧ T.card = k ∧ (∀ x ∈ T, ∀ y ∈ T, H (x-y)) ∧
      (∀ z, z ∈ T ↔ ∀ x ∈ S, H (z-x))
    (∀ u v : E, u^q ≠ u → v^q ≠ v →
      (B u = B v ↔ if J then v ∈ U u else v = u ∨ v = u^q)) ∧
    (∀ u : E, u^q ≠ u →
      let S := insert u (B u)
      C S (if J then U u else A S (u^q))) ∧
    (∀ b : E, b ≠ 0 → (-(b^q))^d = b^d →
      let S := D.image fun z => b*z
      C S (if J then F.image (fun z => b*z) else A S 0))) := by
  intro K _ _ l _ _ r a c _ ho ha hc h
  have R : Data K l r a c := ⟨ho, ha, hc, h⟩
  classical
  have hB (u : K) : Finset.univ.filter
      (fun x : K => x^l^r = x ∧ ∃ y : K, y^a = x-u) = block (l^r) a u := by
    ext x
    simp [Power]
  simp only [hB]
  exact ⟨fun _ _ hu hv => R.twins hu hv, fun _ hu => R.line_complete hu,
    fun _ hb he => R.circle_complete hb he⟩
