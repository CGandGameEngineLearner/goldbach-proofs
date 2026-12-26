import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PeelProbe

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroStar
/-!
# Stars and isolated vertices

The usual Laurent-polynomial argument can be replaced by two rational
specializations. Inversion interchanges the two root tests up to a power
depending only on the number of leaves. It suffices to keep both tests
since an isolated vertex vanishes in both.
-/

noncomputable section
open Polynomial
namespace D7.Zero

lemma eval_Q_ne_zero {M : Weights} (hM : Positive M) {y : ℚ}
    (hy : y = 2 ∨ y = 2⁻¹) : eval y (Q M) ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    have hp := hM p (Multiset.mem_cons_self p _)
    have hn : 1 - y^p ≠ 0 := by
      have ht : 1 < (2:ℚ)^p := one_lt_pow₀ (by norm_num) hp.ne'
      rcases hy with rfl|rfl
      · exact sub_ne_zero.mpr ht.ne
      rw [inv_pow]
      exact sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ ht).ne'
    rw [Q_cons, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    exact mul_ne_zero hn (ih (fun i hi => hM i (Multiset.mem_cons_of_mem hi)))

lemma reciprocal_factor {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (1 - u⁻¹ * v) * (1 - v⁻¹) * u = (1 - u * v⁻¹) * (1 - v) := by
  field_simp
  ring

lemma reciprocal_product (r : ℕ) (M : Weights) :
    atRoot 2 r (P M) * eval 2⁻¹ (Q M) * ((2:ℚ)^r)^M.card =
      atRoot 2⁻¹ r (P M) * eval 2 (Q M) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, Q_cons, map_mul, map_mul, eval_mul, eval_mul, Multiset.card_cons, pow_succ,
        root_factor, root_factor]
    simp only [eval_sub, eval_one, eval_pow, eval_X, inv_pow, inv_inv]
    have hv := reciprocal_factor (u := (2:ℚ)^r) (v := 2^p) (by positivity) (by positivity)
    calc
      _ = (1 - ((2:ℚ)^r)⁻¹ * 2^p) * (1 - ((2:ℚ)^p)⁻¹) * 2^r *
            (atRoot 2 r (P M) * eval 2⁻¹ (Q M) * ((2:ℚ)^r)^M.card) := by ring
      _ = _ := by rw [ih, hv]; ring

lemma root_equation {r d : ℕ} {M : Weights} {y : ℚ} (h : atRoot y r (star d M) = 0) :
    atRoot y r (P M) = (y^r)⁻¹ * y^d * eval y (Q M) := by
  rw [star, map_add, map_mul] at h
  have hx : atRoot y r X = -(y^r)⁻¹ := atPoint_X _ _
  have hc : atRoot y r (C (head d M)) = y^d * eval y (Q M) := by
    rw [atRoot, atPoint_C, head, eval_mul, eval_pow, eval_X]
  rw [hx, hc] at h
  linear_combination h

lemma reciprocal_constraint {r d : ℕ} {M : Weights} (hM : Positive M)
    (h₁ : atRoot 2 r (star d M) = 0) (h₂ : atRoot 2⁻¹ r (star d M) = 0) :
    d * 2 + r * M.card = r * 2 := by
  have e := reciprocal_product r M
  rw [root_equation h₁, root_equation h₂, inv_pow, inv_pow, inv_inv] at e
  have hQ := eval_Q_ne_zero hM (.inl rfl)
  have hR := eval_Q_ne_zero hM (.inr rfl)
  have eq : ((2:ℚ)^r)⁻¹ * 2^d * (2^r)^M.card = 2^r * (2^d)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero hQ hR)
    linear_combination e
  apply (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
  dsimp only
  rw [pow_add, pow_mul, pow_mul, pow_mul]
  field_simp at eq
  linear_combination eq

lemma one_leaf_test {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (r : ℕ) :
    atRoot 2 r (star d (p ::ₘ 0)) ≠ 0 := by
  intro h
  have e := root_equation h
  rw [P_cons, Q_cons, P_zero, Q_zero, mul_one, mul_one, root_factor] at e
  simp only [eval_sub, eval_one, eval_pow, eval_X] at e
  have hr : 1 ≤ (2:ℚ)^r := one_le_pow₀ (by norm_num)
  have ht : 1 < (2:ℚ)^p := one_lt_pow₀ (by norm_num) hp.ne'
  have hu : 1 < (2:ℚ)^d := one_lt_pow₀ (by norm_num) hd.ne'
  field_simp at e
  linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr ht)]

/-- A nontrivial star has no isolated-vertex factor, even with repeated
leaf weights. The two tests also cover an isolated vertex of weight zero. -/
theorem star_separated {d : ℕ} {M : Weights} (hd : 0 < d) (hM : Positive M)
    (hne : M ≠ 0) : Separated (star d M) := by
  intro r
  by_cases h : M.card = 1
  · obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp h
    have hp := hM p (by simp)
    left
    simpa using one_leaf_test hp hd r
  by_contra! hh
  have he := reciprocal_constraint hM hh.1 hh.2
  have hm : M.card ≠ 0 := mt Multiset.card_eq_zero.mp hne
  have hr := Nat.mul_le_mul_left r (show 2 ≤ M.card by omega)
  omega

theorem star_not_dvd {d : ℕ} {M : Weights} (hd : 0 < d) (hM : Positive M)
    (hne : M ≠ 0) (r : ℕ) : ¬ factor r ∣ star d M := by
  rintro ⟨f,hf⟩
  have kill {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) : atRoot y r (star d M) = 0 := by
    rw [hf, map_mul, (factor_root_iff hy r r).mpr rfl, zero_mul]
  rcases star_separated hd hM hne r with h|h
  · exact h (kill (.inl rfl))
  · exact h (kill (.inr rfl))

/-- Homogeneous substitution at a root, after clearing all negative powers. -/
def cleared (r : ℕ) (M : Weights) : R := (M.map fun p => X^r - (X : R)^p).prod

lemma clear_product {K : Type*} [Field K] (j : R →+* K) (hj : j X ≠ 0)
    (r : ℕ) (M : Weights) :
    (j X^r)^M.card * eval₂ j (-(j X^r)⁻¹) (P M) = j (cleared r M) := by
  induction M using Multiset.induction_on with
  | empty => simp [cleared]
  | cons p M ih =>
    have e : j X^r * eval₂ j (-(j X^r)⁻¹) (factor p) = j (X^r-X^p) := by
      rw [factor, eval₂_add, eval₂_one, eval₂_mul, eval₂_X, eval₂_C, map_sub, map_pow, map_pow]
      field_simp
      ring
    have ec : cleared r (p ::ₘ M) = (X^r-X^p)*cleared r M := by simp [cleared]
    rw [ec, map_mul, ← e, ← ih, P_cons, eval₂_mul, Multiset.card_cons, pow_succ]
    ring

lemma clear_star {K : Type*} [Field K] (j : R →+* K) (hj : j X ≠ 0)
    (r d : ℕ) (M : Weights) :
    j X^r * (j X^r)^M.card * eval₂ j (-(j X^r)⁻¹) (star d M) =
      j (X^r * cleared r M - (X^r)^M.card * head d M) := by
  rw [star, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, map_sub, map_mul, map_mul,
      map_pow, map_pow, map_pow, ← clear_product j hj]
  have e := mul_inv_cancel₀ (pow_ne_zero r hj)
  linear_combination -(j X^r)^M.card * j (head d M) * e

/-- The formal nonvanishing statement in any field containing ℚ[Y].
No choice of fraction-field representation is required. -/
theorem star_nonvanishing {K : Type*} [Field K] (j : R →+* K) (hj : Function.Injective j)
    {d : ℕ} {M : Weights} (hd : 0 < d) (hM : Positive M) (hne : M ≠ 0) (r : ℕ) :
    eval₂ j (-(j X^r)⁻¹) (star d M) ≠ 0 := by
  intro hz
  have hx : j X ≠ 0 := by rw [← map_zero j]; exact hj.ne X_ne_zero
  have e := clear_star j hx r d M
  rw [hz, mul_zero, ← map_zero j] at e
  have k := hj e
  have kill {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) : atRoot y r (star d M) = 0 := by
    have hn : y ≠ 0 := by rcases hy with rfl|rfl <;> norm_num
    have hx' : evalRingHom y X ≠ 0 := by simpa using hn
    have u := clear_star (evalRingHom y) hx' r d M
    rw [← k, map_zero] at u
    have v := (mul_eq_zero.mp u).resolve_left
      (mul_ne_zero (pow_ne_zero _ hx') (pow_ne_zero _ (pow_ne_zero _ hx')))
    simpa [atRoot, atPoint] using v
  rcases star_separated hd hM hne r with h|h
  · exact h (kill (.inl rfl))
  · exact h (kill (.inr rfl))

end D7.Zero
end

-- Original module D7.ZeroRecovery
/-!
# Forest reconstruction for a single star and for two specified centres

No factoring algorithm is needed. Clearing the common denominators turns
the unordered pair of rational functions into two polynomials whose sum
and product are determined. Evaluation at g = 0 splits off each numerator.
-/

noncomputable section
open Polynomial
namespace D7.Zero

lemma star_leading (d : ℕ) {M : Weights} (hm : 2 ≤ M.card) :
    (star d M).leadingCoeff = X^M.sum := by
  have h : (X * C (head d M)).natDegree < (P M).natDegree := by
    apply lt_of_le_of_lt (natDegree_mul_C_le _ _)
    rw [natDegree_X, P_degree]
    exact hm
  rw [star, leadingCoeff_add_of_degree_lt' (degree_lt_degree h), P_leading]

/-- Isolated vertices and the centre are determined. For a single edge
the only additional ambiguity is the exchange of its two ends. -/
theorem single_recover {d e : ℕ} {I J M N : Weights}
    (hd : 0 < d) (he : 0 < e) (hM : Positive M) (hN : Positive N)
    (hm : M ≠ 0) (hn : N ≠ 0)
    (pool : I + (d ::ₘ M) = J + (e ::ₘ N))
    (h : P I * star d M = P J * star e N) :
    I = J ∧ ((d = e ∧ M = N) ∨ (M = {e} ∧ N = {d})) := by
  obtain ⟨rfl,eq⟩ := isolate_separation (star_separated hd hM hm) (star_separated he hN hn) h
  have hp : d ::ₘ M = e ::ₘ N := add_left_cancel pool
  refine ⟨rfl,?_⟩
  rcases Multiset.cons_eq_cons.mp hp with hde|⟨ne,T,rfl,rfl⟩
  · exact .inl hde
  by_cases ht : T = 0
  · right
    simp [ht]
  have ht' : T.card ≠ 0 := mt Multiset.card_eq_zero.mp ht
  have k := congrArg leadingCoeff eq
  rw [star_leading _ (by rw [Multiset.card_cons]; omega),
      star_leading _ (by rw [Multiset.card_cons]; omega)] at k
  have hs := power_inj k
  rw [Multiset.sum_cons, Multiset.sum_cons] at hs
  exact (ne (add_right_cancel hs.symm)).elim

/-- Matching the denominators of a cross product recovers the opposite
leaf multiset. The numerator then distinguishes the centre weight. -/
lemma cross_recover {a c : ℕ} {M N U V : Weights} (hM : Positive M)
    (pool : M+N = U+V) (h : C (head a M)*P N = C (head c U)*P V) :
    a = c ∧ M = U ∧ N = V := by
  have e : head a M = head c U := by
    simpa only [eval_mul, eval_C, eval_P, mul_one] using congrArg (eval 0) h
  rw [← e] at h
  have hnv := P_injective (mul_left_cancel₀ (C_ne_zero.mpr (head_ne_zero a hM)) h)
  subst V
  have hmu : M = U := add_right_cancel pool
  subst U
  exact ⟨power_inj (mul_right_cancel₀ (Q_ne_zero hM) e),rfl,rfl⟩

/-- The sum of the centre weights suffices when the combined leaf
multiset is given. Neither side is required to have distinct weights. -/
theorem double_recover {a b c d : ℕ} {M N U V : Weights}
    (hM : Positive M) (pool : M+N = U+V)
    (heads : a+b = c+d) (h : double a b M N = double c d U V) :
    (a = c ∧ b = d ∧ M = U ∧ N = V) ∨ (a = d ∧ b = c ∧ M = V ∧ N = U) := by
  have hp : P M * P N = P U * P V := by rw [← P_add, ← P_add, pool]
  have hq : head a M * head b N = head c U * head d V := by
    rw [head_mul, head_mul, heads, pool]
  rw [double, double, hp, hq] at h
  have hs := sub_left_inj.mp (mul_left_cancel₀ X_ne_zero (add_left_cancel h))
  have ht : (C (head a M) * P N) * (C (head b N) * P M) =
      (C (head c U) * P V) * (C (head d V) * P U) := by
    calc
      _ = C (head a M * head b N) * (P M * P N) := by rw [map_mul]; ring
      _ = _ := by rw [hp, hq, map_mul]; ring
  rcases D7.Edges.pair_eq hs ht with ⟨e,_⟩|⟨e,_⟩
  · obtain ⟨rfl,rfl,rfl⟩ := cross_recover hM pool e
    exact .inl ⟨rfl,add_left_cancel heads,rfl,rfl⟩
  · rw [add_comm U] at pool
    obtain ⟨rfl,rfl,rfl⟩ := cross_recover hM pool e
    rw [add_comm c] at heads
    exact .inr ⟨rfl,add_left_cancel heads,rfl,rfl⟩

/-- Formulation with exactly the known vertex weights and the unordered
pair of centre weights from the branching rows. -/
theorem double_known_heads {a b c d : ℕ} {M N U V : Weights}
    (hM : Positive M)
    (pool : ({a,b} : Weights) + (M+N) = {c,d} + (U+V))
    (heads : ({a,b} : Weights) = {c,d}) (h : double a b M N = double c d U V) :
    (a = c ∧ b = d ∧ M = U ∧ N = V) ∨ (a = d ∧ b = c ∧ M = V ∧ N = U) := by
  rw [heads] at pool
  have hs : a+b = c+d := by simpa using congrArg Multiset.sum heads
  exact double_recover hM (add_left_cancel pool) hs h

end D7.Zero
end

-- Original module D7.ZeroShort
/-!
# A double star with a single leaf on one side

If the opposite side has at least two leaves, the top coefficient in g
identifies the two weights on the short side as an unordered pair.
The next calculation distinguishes them without an extra root test.
-/

noncomputable section
open Polynomial
namespace D7.Zero

lemma pair_powers {a b c d : ℕ} (h : (X : R)^a + X^b = X^c + X^d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hac : a = c
  · subst c
    exact .inl ⟨rfl,power_inj (add_left_cancel h)⟩
  by_cases had : a = d
  · subst d
    rw [add_comm (X^c)] at h
    exact .inr ⟨rfl,power_inj (add_left_cancel h)⟩
  have e := congrArg (fun f : R => f.coeff a) h
  simp only [coeff_add, coeff_X_pow, ite_true, ite_eq_right hac, ite_eq_right had, add_zero] at e
  split at e <;> norm_num at e

def edge (a p : ℕ) : R := X^p + X^a - X^(a+p)

lemma edge_swap (a p : ℕ) : edge a p = edge p a := by
  rw [edge, edge, add_comm a, add_comm (X^p)]

lemma edge_ne (a p : ℕ) : edge a p ≠ 0 := by
  intro h
  have e := congrArg (eval 1) h
  simp [edge] at e

@[simp] lemma P_singleton (p : ℕ) : P {p} = factor p := by simp [P]

@[simp] lemma Q_singleton (p : ℕ) : Q {p} = 1 - X^p := by simp [Q]

lemma double_short (a b p : ℕ) (N : Weights) :
    double a b {p} N =
      (1 + X*C (edge a p)) * P N +
      X * C (head b N) * (factor p - C (head a {p})) := by
  simp only [double, P_singleton, factor, edge, head, Q_singleton, pow_add,
    map_sub, map_mul, map_one, map_add]
  ring

lemma linear_top {f : R} (hf : f ≠ 0) :
    (1 + X*C f).natDegree = 1 ∧ (1 + X*C f).leadingCoeff = f := by
  have h : (1 : B).natDegree < (X*C f).natDegree := by
    rw [natDegree_mul_C hf, natDegree_X, natDegree_one]
    decide
  rw [natDegree_add_eq_right_of_natDegree_lt h, natDegree_mul_C hf, natDegree_X,
      leadingCoeff_add_of_degree_lt (degree_lt_degree h)]
  simp

lemma short_leading (a b p : ℕ) {N : Weights} (hn : 2 ≤ N.card) :
    (double a b {p} N).leadingCoeff = edge a p * X^N.sum := by
  obtain ⟨deg,lc⟩ := linear_top (edge_ne a p)
  have hz : (1 + X*C (edge a p)) ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at deg
    contradiction
  have small : (X * C (head b N) * (factor p - C (head a {p}))).natDegree <
      ((1 + X*C (edge a p))*P N).natDegree := by
    rw [natDegree_mul hz (P_ne_zero _), deg, P_degree]
    have h₁ := natDegree_mul_C_le (X : B) (head b N)
    have h₂ := natDegree_sub_le (factor p) (C (head a {p}))
    have hf : (factor p).natDegree = 1 := (linear_top (pow_ne_zero _ X_ne_zero)).1
    rw [hf, natDegree_C] at h₂
    rw [natDegree_X] at h₁
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  rw [double_short, leadingCoeff_add_of_degree_lt' (degree_lt_degree small),
      leadingCoeff_mul, lc, P_leading]

lemma short_unordered {a p c q s t : ℕ} (sum : a+p+s = c+q+t)
    (h : edge a p * X^s = edge c q * X^t) :
    (a = c ∧ p = q) ∨ (a = q ∧ p = c) := by
  rw [edge, edge, sub_mul, sub_mul, ← pow_add, ← pow_add, sum, sub_left_inj, add_mul, add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add] at h
  rcases pair_powers h with ⟨_,_⟩|⟨_,_⟩ <;> omega

lemma short_orient {a c b p q : ℕ} {N : Weights} (hn : Positive N)
    (he : edge a p = edge c q) (h : double a b {p} N = double c b {q} N) : p = q := by
  rw [double_short, double_short, he] at h
  have ne : X * C (head b N) ≠ 0 := mul_ne_zero X_ne_zero (C_ne_zero.mpr (head_ne_zero b hn))
  have eq := mul_left_cancel₀ ne (add_left_cancel h)
  apply power_inj
  have h₁ := congrArg (fun f : B => f.coeff 1) eq
  simp only [factor, coeff_sub, coeff_add, coeff_X_mul, coeff_C] at h₁
  simpa using h₁

/-- The long side's centre weight is the only centre weight supplied. -/
theorem one_short_recover {a c b p q : ℕ} {N V : Weights} (hn : Positive N)
    (hs : 2 ≤ N.card)
    (pool : a ::ₘ p ::ₘ N = c ::ₘ q ::ₘ V)
    (h : double a b {p} N = double c b {q} V) : a = c ∧ p = q ∧ N = V := by
  have hc := congrArg Multiset.card pool
  simp only [Multiset.card_cons] at hc
  have sum : a+p+N.sum = c+q+V.sum := by
    simpa only [Multiset.sum_cons, add_assoc] using congrArg Multiset.sum pool
  have key := congrArg leadingCoeff h
  rw [short_leading _ _ _ hs, short_leading _ _ _ (by omega)] at key
  rcases short_unordered sum key with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,(Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp pool)⟩
  rw [Multiset.cons_swap p a] at pool
  have eq := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp pool)
  subst V
  have hp := short_orient hn (edge_swap a p) h
  exact ⟨hp.symm,hp,rfl⟩

end D7.Zero
end

-- Original module D7.ZeroPath
/-!
# Ordering four positive weights on a path

Only the linear coefficient in g is needed. After the singletons and
the full path are subtracted, its largest exponent identifies a smallest
endpoint. Among the six permutations of the remaining entries the two
three-cycles reduce to a transposition by one coefficient comparison.
-/

noncomputable section
open Polynomial
namespace D7.Zero

def intervals (a b c d : ℕ) : R :=
  X^(a+b) + X^(b+c) + X^(c+d) - X^(a+b+c) - X^(b+c+d)

def pathWeights (a b c d : ℕ) : Weights := a ::ₘ b ::ₘ c ::ₘ {d}

def atoms (M : Weights) : R := (M.map fun n => X^n).sum

lemma path_coeff (a b c d : ℕ) :
    (double b c {a} {d}).coeff 1 =
    atoms (pathWeights a b c d) - intervals a b c d - X^(a+b+c+d) := by
  have p : (factor a * factor d).coeff 1 = X^a + X^d := by
    rw [factor, add_mul, one_mul, mul_assoc, coeff_add, coeff_X_mul, coeff_C_mul,
        factor, coeff_add, coeff_X_mul]
    rw [coeff_C_zero, coeff_one]
    simp [add_comm]
  rw [double, P_singleton, P_singleton, coeff_add, p, coeff_X_mul,
      coeff_zero_eq_eval_zero]
  simp [atoms, pathWeights, intervals, factor, head, pow_add]
  ring

lemma path_data {a b c d e f k l : ℕ}
    (pool : pathWeights a b c d = pathWeights e f k l)
    (h : double b c {a} {d} = double f k {e} {l}) :
    a+b+c+d = e+f+k+l ∧ intervals a b c d = intervals e f k l := by
  have sum : a+b+c+d = e+f+k+l := by
    simpa [pathWeights,add_assoc] using congrArg Multiset.sum pool
  have he := congrArg (fun z : B => z.coeff 1) h
  rw [path_coeff, path_coeff, pool, sum] at he
  exact ⟨sum, sub_right_inj.mp (sub_left_inj.mp he)⟩

lemma smallest_end {a b c d e f k l : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k)
    (had : a ≤ d) (hel : e ≤ l)
    (sum : a+b+c+d = e+f+k+l) (h : intervals a b c d = intervals e f k l) :
    e ≤ a := by
  by_contra! hne
  have t := congrArg (fun z : R => z.coeff (b+c+d)) h
  simp only [intervals, coeff_sub, coeff_add, coeff_X_pow,
    ite_eq_right (by omega : b+c+d ≠ a+b), ite_eq_right (by omega : b+c+d ≠ b+c),
    ite_eq_right (by omega : b+c+d ≠ c+d), ite_eq_right (by omega : b+c+d ≠ e+f),
    ite_eq_right (by omega : b+c+d ≠ f+k), ite_eq_right (by omega : b+c+d ≠ k+l),
    ite_eq_right (by omega : b+c+d ≠ e+f+k), ite_eq_right (by omega : b+c+d ≠ f+k+l),
    ite_true] at t
  split at t <;> norm_num at t

lemma one_sub_power_ne {p : ℕ} (hp : 0 < p) : 1 - (X : R)^p ≠ 0 := by
  intro h
  have e : (X : R)^0 = X^p := by rw [pow_zero]; exact sub_eq_zero.mp h
  exact hp.ne (power_inj e)

lemma tail_swap {a b c d : ℕ} (ha : 0 < a)
    (h : intervals a b c d = intervals a b d c) : c = d := by
  have e : (X^c - (X:R)^d) * (X^b * (1-X^a)) = 0 := by
    simp only [intervals, pow_add] at h
    linear_combination h
  exact power_inj (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (one_sub_power_ne ha))))

lemma middle_swap {a b c d : ℕ}
    (h : intervals a b c d = intervals a c b d) : b = c ∨ a = d := by
  have e : (X^b - (X:R)^c) * (X^a-X^d) = 0 := by
    simp only [intervals, pow_add] at h
    linear_combination h
  exact (mul_eq_zero.mp e).imp (fun h => power_inj (sub_eq_zero.mp h))
    (fun h => power_inj (sub_eq_zero.mp h))

lemma outer_swap {a b c d : ℕ} (hc : 0 < c)
    (h : intervals a b c d = intervals a d c b) : b = d := by
  have e : (X^b - (X:R)^d) * (X^a * (1-X^c)) = 0 := by
    simp only [intervals, pow_add] at h
    linear_combination h
  exact power_inj (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (one_sub_power_ne hc))))

lemma cycle_entry {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (h : intervals a b c d = intervals a c d b) : b = d := by
  have e : (X:R)^(a+b) + X^(b+c) + X^(a+c+d) = X^(a+c) + X^(b+d) + X^(a+b+c) := by
    simp only [intervals, pow_add] at h
    simp only [pow_add]
    linear_combination h
  by_contra hne
  have t := congrArg (fun z : R => z.coeff (a+b+c)) e
  simp only [coeff_add, coeff_X_pow, ite_true, ite_eq_right (by omega : a+b+c ≠ a+b),
    ite_eq_right (by omega : a+b+c ≠ b+c), ite_eq_right (by omega : a+b+c ≠ a+c+d)] at t
  split_ifs at t <;> norm_num at t

lemma pair_order {b c f k : ℕ} (h : b ::ₘ ({c} : Weights) = f ::ₘ {k}) :
    (b=f ∧ c=k) ∨ (b=k ∧ c=f) := by
  have m : b ∈ f ::ₘ ({k} : Weights) := h ▸ Multiset.mem_cons_self _ _
  rw [Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with rfl|rfl
  · exact .inl ⟨rfl,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩
  rw [← Multiset.cons_zero b, Multiset.cons_swap f b] at h
  exact .inr ⟨rfl,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩

lemma path_orders {b c d f k l : ℕ}
    (pool : b ::ₘ c ::ₘ ({d} : Weights) = f ::ₘ k ::ₘ {l}) :
    (b=f ∧ c=k ∧ d=l) ∨ (b=f ∧ c=l ∧ d=k) ∨
    (c=f ∧ b=k ∧ d=l) ∨ (c=f ∧ b=l ∧ d=k) ∨
    (d=f ∧ b=k ∧ c=l) ∨ (d=f ∧ b=l ∧ c=k) := by
  have m : f ∈ b ::ₘ c ::ₘ ({d} : Weights) := by rw [pool]; exact Multiset.mem_cons_self _ _
  rw [Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · rcases pair_order ((Multiset.cons_inj_right _).mp pool) with h|h
    · exact .inl ⟨rfl,h⟩
    · exact .inr (.inl ⟨rfl,h⟩)
  · rw [Multiset.cons_swap] at pool
    rcases pair_order ((Multiset.cons_inj_right _).mp pool) with h|h
    · exact .inr (.inr (.inl ⟨rfl,h⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl,h⟩)))
  · have swap : b ::ₘ c ::ₘ ({f} : Weights) = f ::ₘ b ::ₘ {c} := by
      rw [← Multiset.cons_zero f, Multiset.cons_swap c f, Multiset.cons_swap b f]
      rfl
    rw [swap] at pool
    rcases pair_order ((Multiset.cons_inj_right _).mp pool) with h|h
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl,h⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl,h⟩))))

def SamePath (a b c d e f k l : ℕ) : Prop :=
  (a=e ∧ b=f ∧ c=k ∧ d=l) ∨ (a=l ∧ b=k ∧ c=f ∧ d=e)

lemma same_start {a b c d f k l : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (pool : pathWeights a b c d = pathWeights a f k l)
    (h : intervals a b c d = intervals a f k l) : SamePath a b c d a f k l := by
  unfold SamePath
  rcases path_orders ((Multiset.cons_inj_right a).mp pool) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl⟩
  · have := tail_swap ha h
    omega
  · have := middle_swap h
    omega
  · have e := cycle_entry ha hc h
    subst d
    have := middle_swap h
    omega
  · have e := cycle_entry ha hb h.symm
    subst d
    have := middle_swap h
    omega
  · have := outer_swap hc h
    omega

lemma path_oriented {a b c d e f k l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hf : 0 < f) (hk : 0 < k) (hl : 0 < l)
    (had : a ≤ d) (hel : e ≤ l)
    (pool : pathWeights a b c d = pathWeights e f k l)
    (h : double b c {a} {d} = double f k {e} {l}) :
    SamePath a b c d e f k l := by
  obtain ⟨sum,eq⟩ := path_data pool h
  have he := le_antisymm (smallest_end hb hc hd hf hk had hel sum eq)
    (smallest_end hf hk hl hb hc hel had sum.symm eq.symm)
  subst e
  exact same_start ha hb hc pool eq

lemma path_reverse (a b c d : ℕ) : pathWeights d c b a = pathWeights a b c d := by
  simp only [pathWeights, ← Multiset.singleton_add]
  ac_rfl

/-- Reconstruction of the weights in order, modulo reversal. -/
theorem path_recover {a b c d e f k l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hk : 0 < k) (hl : 0 < l)
    (pool : pathWeights a b c d = pathWeights e f k l)
    (h : double b c {a} {d} = double f k {e} {l}) :
    SamePath a b c d e f k l := by
  rcases le_total a d with ad|da <;> rcases le_total e l with el|le
  · exact path_oriented ha hb hc hd hf hk hl ad el pool h
  · rw [← path_reverse e] at pool
    rw [double_swap f] at h
    have eq := path_oriented ha hb hc hd hk hf he ad le pool h
    unfold SamePath at *
    omega
  · rw [← path_reverse a] at pool
    rw [double_swap b] at h
    have eq := path_oriented hd hc hb ha hf hk hl da el pool h
    unfold SamePath at *
    omega
  · rw [← path_reverse a, ← path_reverse e] at pool
    rw [double_swap b, double_swap f] at h
    have eq := path_oriented hd hc hb ha hk hf he da le pool h
    unfold SamePath at *
    omega

end D7.Zero
end

-- Original module D7.ZeroVisible
/-!
# Precisely the information provided by branching rows

A centre with at least two zero children must branch. A centre with one
zero child may still branch, because its positive children also count.
The observation consists of the multiset of the weights that are visible.
-/

noncomputable section
namespace D7.Zero

def Visible (W : Weights) (a b : ℕ) (M N : Weights) : Prop :=
  W = {a,b} ∨ (W = {b} ∧ M.card = 1) ∨ (W = {a} ∧ N.card = 1) ∨
  (W = 0 ∧ M.card = 1 ∧ N.card = 1)

def rowWeights (a b m n : ℕ) : Weights :=
  (if 2 ≤ m then {a} else 0) + (if 2 ≤ n then {b} else 0)

/-- Applying the branching threshold to the full child counts. -/
lemma rows_visible {a b m n : ℕ} {M N : Weights}
    (hm : M ≠ 0) (hn : N ≠ 0) (hM : M.card ≤ m) (hN : N.card ≤ n) :
    Visible (rowWeights a b m n) a b M N := by
  have cm : M.card ≠ 0 := mt Multiset.card_eq_zero.mp hm
  have cn : N.card ≠ 0 := mt Multiset.card_eq_zero.mp hn
  rw [rowWeights]
  split_ifs
  · exact .inl (Multiset.singleton_add _ _)
  · exact .inr (.inr (.inl ⟨add_zero _,by omega⟩))
  · exact .inr (.inl ⟨zero_add _,by omega⟩)
  · exact .inr (.inr (.inr ⟨zero_add _,by omega,by omega⟩))

def SameDouble (a b : ℕ) (M N : Weights) (c d : ℕ) (U V : Weights) : Prop :=
  (a=c ∧ b=d ∧ M=U ∧ N=V) ∨ (a=d ∧ b=c ∧ M=V ∧ N=U)

lemma left_exchange {a b c d : ℕ} {M N U V : Weights}
    (h : SameDouble b a N M c d U V) : SameDouble a b M N c d U V := by
  rcases h with ⟨e,f,g,k⟩|⟨e,f,g,k⟩
  · exact .inr ⟨f,e,k,g⟩
  · exact .inl ⟨f,e,k,g⟩

lemma right_exchange {a b c d : ℕ} {M N U V : Weights}
    (h : SameDouble a b M N d c V U) : SameDouble a b M N c d U V := by
  exact Or.symm h

def bothWeights (a b : ℕ) (M N : Weights) : Weights := ({a,b} : Weights) + (M+N)

lemma both_swap (a b : ℕ) (M N : Weights) :
    bothWeights a b M N = bothWeights b a N M := by
  rw [bothWeights, bothWeights, add_comm M N]
  congr 1
  exact Multiset.cons_swap a b 0

lemma both_card (a b : ℕ) (M N : Weights) :
    (bothWeights a b M N).card = 2 + (M.card + N.card) := by
  simp [bothWeights]
  omega

lemma both_path (a b p q : ℕ) : bothWeights a b {p} {q} = pathWeights p a b q := by
  simp only [bothWeights, pathWeights, Multiset.insert_eq_cons, Multiset.cons_add,
    Multiset.singleton_add]
  rw [Multiset.cons_swap b p, Multiset.cons_swap a p]

lemma two_by_two {a b c d : ℕ} {M N U V : Weights}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hM : Positive M) (hN : Positive N) (hU : Positive U) (hV : Positive V)
    (cm : M.card = 1) (cn : N.card = 1) (cu : U.card = 1) (cv : V.card = 1)
    (pool : bothWeights a b M N = bothWeights c d U V)
    (h : double a b M N = double c d U V) : SameDouble a b M N c d U V := by
  obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp cm
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp cn
  obtain ⟨r,rfl⟩ := Multiset.card_eq_one.mp cu
  obtain ⟨s,rfl⟩ := Multiset.card_eq_one.mp cv
  rw [both_path, both_path] at pool
  have eq := path_recover (hM p (by simp)) ha hb (hN q (by simp))
    (hU r (by simp)) hc hd (hV s (by simp)) pool h
  rcases eq with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl,rfl,rfl⟩

lemma short_both (a b p : ℕ) (N : Weights) :
    bothWeights a b {p} N = b ::ₘ a ::ₘ p ::ₘ N := by
  rw [bothWeights, Multiset.singleton_add]
  change (a ::ₘ ({b} : Weights)) + _ = _
  rw [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap a b]

lemma one_visible {a b c : ℕ} {M N U V : Weights}
    (hn : Positive N) (cm : M.card = 1) (cu : U.card = 1) (big : 2 < M.card + N.card)
    (pool : bothWeights a b M N = bothWeights c b U V)
    (h : double a b M N = double c b U V) : SameDouble a b M N c b U V := by
  obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp cm
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp cu
  rw [Multiset.card_singleton] at big
  rw [short_both, short_both, Multiset.cons_inj_right] at pool
  obtain ⟨rfl,rfl,rfl⟩ := one_short_recover hn (by omega) pool h
  exact .inl ⟨rfl,rfl,rfl,rfl⟩

lemma visible_card {W M N : Weights} {a b : ℕ}
    (hw : Visible W a b M N) (big : 2 < M.card + N.card) :
    (W.card = 2 ∧ W = {a,b}) ∨
    (W.card = 1 ∧ ((W = {b} ∧ M.card = 1) ∨ (W = {a} ∧ N.card = 1))) := by
  rcases hw with rfl|⟨rfl,h⟩|⟨rfl,h⟩|⟨_,_,_⟩
  · exact .inl ⟨by simp,rfl⟩
  · exact .inr ⟨by simp,.inl ⟨rfl,h⟩⟩
  · exact .inr ⟨by simp,.inr ⟨rfl,h⟩⟩
  · omega

structure StarSide (a : ℕ) (M : Weights) : Prop where
  pos : 0 < a
  leaves : Positive M
  nonempty : M ≠ 0

/-- Both, one or neither of the two centre weights may appear in the
branching rows. Equality of those rows is used only through their weights. -/
theorem double_visible {W M N U V : Weights} {a b c d : ℕ}
    (am : StarSide a M) (bn : StarSide b N) (cu : StarSide c U) (dv : StarSide d V)
    (left : Visible W a b M N) (right : Visible W c d U V)
    (pool : bothWeights a b M N = bothWeights c d U V)
    (h : double a b M N = double c d U V) : SameDouble a b M N c d U V := by
  have size := congrArg Multiset.card pool
  rw [both_card, both_card] at size
  by_cases big : 2 < M.card + N.card
  · rcases visible_card left big with ⟨hw,hw'⟩|⟨hw,hw'⟩ <;>
      rcases visible_card right (by omega) with ⟨ht,ht'⟩|⟨ht,ht'⟩
    · exact double_known_heads am.leaves pool (hw'.symm.trans ht') h
    · omega
    · omega
    rcases hw' with ⟨w,m⟩|⟨w,n⟩ <;> rcases ht' with ⟨t,u⟩|⟨t,v⟩
    · have e := Multiset.singleton_inj.mp (w.symm.trans t)
      subst d
      exact one_visible bn.leaves m u big pool h
    · have e := Multiset.singleton_inj.mp (w.symm.trans t)
      subst c
      rw [both_swap b d] at pool
      rw [double_swap b d] at h
      exact right_exchange (one_visible bn.leaves m v big pool h)
    · have e := Multiset.singleton_inj.mp (w.symm.trans t)
      subst d
      rw [both_swap a b] at pool
      rw [double_swap a b] at h
      exact left_exchange (one_visible am.leaves n u (by omega) pool h)
    · have e := Multiset.singleton_inj.mp (w.symm.trans t)
      subst c
      rw [both_swap a b, both_swap a d] at pool
      rw [double_swap a b, double_swap a d] at h
      exact left_exchange (right_exchange (one_visible am.leaves n v (by omega) pool h))
  have hm : M.card ≠ 0 := mt Multiset.card_eq_zero.mp am.nonempty
  have hn : N.card ≠ 0 := mt Multiset.card_eq_zero.mp bn.nonempty
  have hu : U.card ≠ 0 := mt Multiset.card_eq_zero.mp cu.nonempty
  have hv : V.card ≠ 0 := mt Multiset.card_eq_zero.mp dv.nonempty
  exact two_by_two am.pos bn.pos cu.pos dv.pos am.leaves bn.leaves cu.leaves dv.leaves
    (by omega) (by omega) (by omega) (by omega) pool h

end D7.Zero
end

-- Original module D7.ZeroForest
/-!
# Reconstruction of the weighted zero forest

The three shapes arise by intersecting an induced double star with its
zero vertices. At Y = g = 1 a forest of order n and matching number ν
in this class takes the value 2^(n-ν), so the equality needed to separate
the three cases follows directly from the weighted polynomial.
-/

noncomputable section
open Polynomial
namespace D7.Zero

inductive Forest where
  | independent (I : Weights)
  | single (I : Weights) (a : ℕ) (M : Weights)
  | paired (a b : ℕ) (M N : Weights)

def weights : Forest → Weights
  | .independent I => I
  | .single I a M => I + (a ::ₘ M)
  | .paired a b M N => bothWeights a b M N

def code : Forest → B
  | .independent I => P I
  | .single I a M => P I * star a M
  | .paired a b M N => double a b M N

def regular (W : Weights) : Forest → Prop
  | .independent I => Positive I
  | .single I a M => Positive I ∧ StarSide a M
  | .paired a b M N => StarSide a M ∧ StarSide b N ∧ Visible W a b M N

/-- Normal forms up to the two possible endpoint exchanges. -/
def same : Forest → Forest → Prop
  | .independent I, .independent J => I=J
  | .single I a M, .single J b N => I=J ∧ ((a=b ∧ M=N) ∨ (M={b} ∧ N={a}))
  | .paired a b M N, .paired c d U V => SameDouble a b M N c d U V
  | _, _ => False

def matching : Forest → ℕ
  | .independent _ => 0
  | .single _ _ _ => 1
  | .paired _ _ _ _ => 2

lemma P_at_one (M : Weights) : atPoint 1 1 (P M) = 2^M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, map_mul, ih, Multiset.card_cons, pow_succ]
    simp [factor, mul_comm, one_add_one_eq_two]

lemma head_at_one (a : ℕ) {M : Weights} (hne : M ≠ 0) : eval 1 (head a M) = 0 := by
  induction M using Multiset.induction_on with
  | empty => contradiction
  | cons p M _ => simp [head]

lemma code_at_one {F : Forest} {W : Weights} (hF : regular W F) :
    atPoint 1 1 (code F) * 2^(matching F) = 2^(weights F).card := by
  cases F with
  | independent I => simp [code, P_at_one, matching, weights]
  | single I a M =>
    obtain ⟨_,ha⟩ := hF
    simp only [code, star, matching, weights, map_add, map_mul, atPoint_C, atPoint_X,
      head_at_one a ha.nonempty, P_at_one, Multiset.card_add, Multiset.card_cons, pow_add]
    ring
  | paired a b M N =>
    obtain ⟨ha,hb,_⟩ := hF
    simp only [code, double, matching, weights, map_add, map_sub, map_mul, atPoint_C, atPoint_X,
      head_at_one a ha.nonempty, head_at_one b hb.nonempty, P_at_one, both_card, pow_add]
    ring

theorem matching_eq {F G : Forest} {W W' : Weights} (hF : regular W F) (hG : regular W' G)
    (pool : weights F = weights G) (h : code F = code G) : matching F = matching G := by
  have e := code_at_one hF
  rw [pool,h, ← code_at_one hG] at e
  have ne : atPoint 1 1 (code G) ≠ 0 := by
    intro hz
    have u := code_at_one hG
    rw [hz,zero_mul] at u
    exact pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0) u.symm
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective (mul_left_cancel₀ ne e)

/-- The zero weights, the visible branching weights and the polynomial
determine every incidence of the forest up to a weight-preserving relabelling. -/
theorem forest_recover {F G : Forest} {W : Weights} (hF : regular W F) (hG : regular W G)
    (pool : weights F = weights G) (h : code F = code G) : same F G := by
  have he := matching_eq hF hG pool h
  cases F <;> cases G <;> simp only [matching] at he <;> try contradiction
  · exact pool
  · obtain ⟨_,am⟩ := hF
    obtain ⟨_,bn⟩ := hG
    exact single_recover am.pos bn.pos am.leaves bn.leaves am.nonempty bn.nonempty pool h
  · obtain ⟨am,bn,left⟩ := hF
    obtain ⟨cu,dv,right⟩ := hG
    exact double_visible am bn cu dv left right pool h

end D7.Zero
end

-- Original module D7.ForestMatch
/-!
# Match the weighted-forest normal forms to the two actual halves

One centre can be a leaf of the star centred at the other centre.
In particular, a one-edge component must keep the endpoints unordered.
-/
noncomputable section
open Polynomial
namespace D7.Trunk
open D7.Zero (Weights Forest Positive)

def zhead (s : Side) : Weights := if leaves s=0 then {degree s} else 0

def zside (s : Side) : Weights := zhead s + widths s

def onlyStar (s t : Side) : Forest :=
  if widths s=0 then .independent (zside s + widths t)
  else .single (widths t) (degree s) (widths s)

def twoHeads (s t : Side) : Forest :=
  if widths s=0 then .single 0 (degree t) (degree s ::ₘ widths t)
  else if widths t=0 then .single 0 (degree s) (degree t ::ₘ widths s)
  else .paired (degree s) (degree t) (widths s) (widths t)

def configuration (s t : Side) : Forest :=
  if leaves s=0 then
    if leaves t=0 then twoHeads s t else onlyStar s t
  else
    if leaves t=0 then onlyStar t s else .independent (widths s + widths t)

def nu (s t : Side) := Zero.matching (configuration s t)

def visible (s t : Side) :=
  Zero.rowWeights (degree s) (degree t) (children s).card (children t).card

lemma width_bound (s : Side) : (widths s).card ≤ (children s).card := by
  simp only [widths,zeroRows,Multiset.card_map]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

lemma width_pos_cons {s t : Side} (h : Alive s) : Positive (degree s ::ₘ widths t) := by
  intro p hp
  rcases Multiset.mem_cons.mp hp with rfl|hp
  · exact centre_positive h
  exact widths_positive t p hp

lemma wpos_add {a b : Weights} (ha : Positive a) (hb : Positive b) : Positive (a+b) := by
  intro p hp
  exact (Multiset.mem_add.mp hp).elim (ha p) (hb p)

lemma wpos_zero : Positive 0 := by simp [Positive]

lemma only_regular {s t : Side} (hs : Alive s) (W : Weights) : Zero.regular W (onlyStar s t) := by
  rw [onlyStar]
  split
  · apply wpos_add _ (widths_positive t)
    unfold zside
    apply wpos_add _ (widths_positive s)
    have hp : 0<degree s := centre_positive hs
    unfold zhead
    split <;> simp [Positive,hp]
  next h => exact ⟨widths_positive t,centre_positive hs,widths_positive s,h⟩

lemma configuration_regular {s t : Side} (hs : Alive s) (ht : Alive t) :
    Zero.regular (visible s t) (configuration s t) := by
  rw [configuration]
  split
  · split
    · rw [twoHeads]
      split
      · exact ⟨wpos_zero,centre_positive ht,width_pos_cons hs,Multiset.cons_ne_zero⟩
      next m =>
        split
        · exact ⟨wpos_zero,centre_positive hs,width_pos_cons ht,Multiset.cons_ne_zero⟩
        next n =>
          exact ⟨⟨centre_positive hs,widths_positive s,m⟩,⟨centre_positive ht,widths_positive t,n⟩,
            Zero.rows_visible m n (width_bound s) (width_bound t)⟩
    exact only_regular hs _
  split
  · exact only_regular ht _
  exact wpos_add (widths_positive s) (widths_positive t)

lemma config_pool (s t : Side) : Zero.weights (configuration s t)=zside s + zside t := by
  unfold configuration twoHeads onlyStar
  split_ifs <;>
    simp_all only [Zero.weights,Zero.bothWeights,zside,zhead,ite_true,ite_false,zero_add,add_zero,
      ←Multiset.singleton_add,Multiset.insert_eq_cons] <;> simp only [add_assoc,add_comm,add_left_comm]

lemma zswap (s t : Side) : zeroInv s t=zeroInv t s := by
  simp only [zeroInv,map_mul]
  ring

lemma only_code {s t : Side} (hs : leaves s=0) (ht : leaves t≠0) :
    Zero.code (onlyStar s t) = zeroInv s t := by
  by_cases m : widths s=0 <;>
    simp [onlyStar,m,Zero.code,zside,zhead,zeroInv,hs,ht,headTerm,Zero.head,Zero.factor,
      Zero.star] <;> ring

lemma two_code {s t : Side} (hs : leaves s=0) (ht : leaves t=0) :
    Zero.code (twoHeads s t)=zeroInv s t := by
  unfold twoHeads
  split
  next m =>
    simp [m,Zero.code,zeroInv,hs,ht,headTerm,Zero.head,Zero.factor,Zero.star]
    ring
  split
  next n =>
    simp [n,Zero.code,zeroInv,hs,ht,headTerm,Zero.head,Zero.factor,Zero.star]
    ring
  simp [Zero.code,Zero.double,zeroInv,headTerm,hs,ht]

lemma config_code (s t : Side) : Zero.code (configuration s t)=zeroInv s t := by
  by_cases a : leaves s=0
  · by_cases b : leaves t=0
    · simpa only [configuration,a,b,ite_true] using two_code a b
    simpa only [configuration,a,ite_true,ite_eq_right b] using only_code a b
  by_cases b : leaves t=0
  · rw [zswap]
    simpa only [configuration,b,ite_true,ite_eq_right a] using only_code b a
  simp [configuration,a,b,Zero.code,Zero.P_add,zeroInv,headTerm]

end D7.Trunk
end

-- Original module D7.Matching
/-!
# Reading the case number and the induced forest from unmarked cuts
-/
noncomputable section
namespace D7.Trunk
open D7.Zero (Weights)

def zeros (k : Multiset Kind) := (k.filter fun p => p.2=0).map Prod.fst

lemma zero_additive (x y : Multiset Kind) : zeros (x+y)=zeros x + zeros y := by
  simp [zeros]

lemma zeros_centre (s : Side) : zeros {centreType s}=zhead s := by
  by_cases h : leaves s=0
  · have a : (({centreType s} : Multiset Kind).filter fun p => p.2=0) = {centreType s} :=
      Multiset.filter_eq_self.mpr (by simp [centreType,h])
    rw [zeros,a,Multiset.map_singleton,zhead,ite_eq_left h]
    rfl
  simp [zeros,centreType,zhead,h]

lemma zeros_child (s : Side) : zeros ((childData s).map childType)=widths s := by
  simp only [zeros,childData,widths,zeroRows,Multiset.filter_map,Multiset.map_map]
  rfl

theorem zero_labels (s t : Side) : zeros (inner s t) = Zero.weights (configuration s t) := by
  rw [config_pool,inner,centres,allChildren,Multiset.map_add]
  simp only [zero_additive,zeros_centre,zeros_child,zside]
  ac_rfl

variable {s t u w : Side}

theorem Match.weights (m : Match s t u w) :
    Zero.weights (configuration s t) = Zero.weights (configuration u w) := by
  rw [←zero_labels,←zero_labels,m.interior]

theorem Match.encoding (m : Match s t u w) :
    Zero.code (configuration s t)=Zero.code (configuration u w) := by
  rw [config_code,config_code,m.zeroInvariant]

theorem Match.nu_eq (m : Match s t u w) : nu s t=nu u w :=
  Zero.matching_eq (configuration_regular m.left m.right)
    (configuration_regular m.left' m.right') m.weights m.encoding

theorem Match.forest (m : Match s t u w) (h : visible s t=visible u w) :
    Zero.same (configuration s t) (configuration u w) := by
  have a := configuration_regular m.left m.right
  rw [h] at a
  exact Zero.forest_recover a (configuration_regular m.left' m.right') m.weights m.encoding

lemma nu_cases (s t : Side) : nu s t=0 ∨ nu s t=1 ∨ nu s t=2 := by
  unfold nu
  cases configuration s t <;> simp [Zero.matching]

theorem nu_two (s t : Side) :
    nu s t=2 ↔ leaves s=0 ∧ leaves t=0 ∧ widths s≠0 ∧ widths t≠0 := by
  unfold nu configuration twoHeads onlyStar
  split_ifs <;> simp_all [Zero.matching]

theorem nu_zero (s t : Side) :
    nu s t=0 ↔ (leaves s≠0 ∨ leaves t≠0) ∧ (leaves s=0 → widths s=0) ∧
      (leaves t=0 → widths t=0) := by
  unfold nu configuration twoHeads onlyStar
  split_ifs <;> simp_all [Zero.matching]

theorem Match.both_bare (m : Match s t u w) (h : nu s t=2) :
    leaves s=0 ∧ leaves t=0 ∧ leaves u=0 ∧ leaves w=0 := by
  obtain ⟨a,b,_⟩ := (nu_two s t).mp h
  obtain ⟨c,d,_⟩ := (nu_two u w).mp (m.nu_eq.symm.trans h)
  exact ⟨a,b,c,d⟩

theorem Match.nonpaired (m : Match s t u w) (h : nu s t ≠ 2) :
    Zero.same (configuration s t) (configuration u w) := by
  have reg : Zero.regular (visible u w) (configuration s t) := by
    have g := configuration_regular m.left m.right
    unfold nu at h
    generalize configuration s t = F at g h ⊢
    cases F with
    | independent => exact g
    | single => exact g
    | paired => exact (h rfl).elim
  exact Zero.forest_recover reg (configuration_regular m.left' m.right') m.weights m.encoding

end D7.Trunk
end
