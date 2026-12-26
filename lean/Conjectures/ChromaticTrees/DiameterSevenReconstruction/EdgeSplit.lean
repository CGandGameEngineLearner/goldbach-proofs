import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

-- Copyright (c) 2026 Shuhao Yan (@top-ace).
-- Source v2.0.0, doi:10.5281/zenodo.25654164.
-- Imports and section boundaries adapted for the proof bundle.
-- Licensed under the Apache License, Version 2.0, reproduced in LICENSE.
-- https://www.apache.org/licenses/LICENSE-2.0

-- Original module D7.EdgeSplit
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the accompanying EdgeSplit proof for a distinguished edge.
-- Rooted shapes are unordered multisets of shapes at the preceding height.
-- The input includes the unassigned forest on the two sides of a distinguished edge.

noncomputable section
open Polynomial
namespace D7.Edges

abbrev R := Polynomial ℚ
abbrev P := Polynomial R
def y : R := X
def J : Ideal R := Ideal.span {y}

def Nice (p : P) : Prop := p.Monic ∧ p.IsWeaklyEisensteinAt J

lemma grow {p : P} (hp : Nice p) :
    Nice (X * p + C y) ∧ Irreducible (X * p + C y) := by
  have hd : (C y).natDegree < (X * p).natDegree := by
    rw [natDegree_C, natDegree_X_mul hp.1.ne_zero]
    exact Nat.succ_pos _
  have hm := (monic_X.mul hp.1).add_of_left (degree_lt_degree hd)
  have hdeg : (X * p + C y).natDegree = p.natDegree + 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt hd, natDegree_X_mul hp.1.ne_zero]
  have hC : (X * p + C y).coeff 0 = y := by simp
  have hw : (X * p + C y).IsWeaklyEisensteinAt J := by
    constructor
    intro i hi
    rw [hdeg] at hi
    cases i with
    | zero =>
      rw [hC]
      exact Ideal.subset_span (by simp)
    | succ i =>
      rw [coeff_add, coeff_X_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero _), add_zero]
      exact hp.2.mem (Nat.lt_of_succ_lt_succ hi)
  refine ⟨⟨hm,hw⟩, ?_⟩
  have hJ : J.IsPrime := (Ideal.span_singleton_prime (show y ≠ 0 from X_ne_zero)).mpr prime_X
  have he : (X * p + C y).IsEisensteinAt J := by
    constructor
    · rw [hm.leadingCoeff]
      exact hJ.one_notMem
    · exact fun h => hw.mem h
    · rw [hC, J, Ideal.span_singleton_pow, Ideal.mem_span_singleton, y, X_pow_dvd_iff]
      intro hh
      simpa using hh 1 (by decide)
  exact he.irreducible hJ hm.isPrimitive (hdeg ▸ Nat.succ_pos _)

lemma nice_prod {α : Type} (f : α → P) (h : ∀ a, Nice (f a)) (s : Multiset α) :
    Nice (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    refine ⟨monic_one, ⟨?_⟩⟩
    intro n hn
    simp at hn
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨(h x).1.mul ih.1,(h x).2.mul ih.2⟩

lemma multiset_injective {α : Type} (f : α → P) (hf : Function.Injective f)
    (hg : ∀ a, Nice (f a) ∧ Irreducible (f a)) :
    Function.Injective (fun s : Multiset α => (s.map f).prod) := by
  intro s t eq
  have hall (u : Multiset α) (a : P) (ha : a ∈ u.map f) : a.Monic ∧ Irreducible a := by
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨(hg b).1.1,(hg b).2⟩
  have rel := UniqueFactorizationMonoid.factors_unique (fun a h => (hall s a h).2)
    (fun a h => (hall t a h).2) (Associated.of_eq eq)
  apply Multiset.map_injective hf
  apply Multiset.rel_eq.mp
  exact rel.mono fun a ha b hb hab =>
    eq_of_monic_of_associated (hall s a ha).1 (hall t b hb).1 hab

/-- Height at most n, with the empty multiset representing a leaf at positive height. -/
def Shape : ℕ → Type
  | 0 => Unit
  | n+1 => Multiset (Shape n)

def code : (n : ℕ) → Shape n → P
  | 0, _ => X * 1 + C y
  | n+1, s => X * (Multiset.map (code n) s).prod + C y

theorem shape_factor (n : ℕ) (s : Shape n) :
    Nice (code n s) ∧ Irreducible (code n s) := by
  induction n with
  | zero =>
    apply grow (p := 1)
    refine ⟨monic_one, ⟨?_⟩⟩
    intro i hi
    simp at hi
  | succ n ih =>
    exact grow (nice_prod (code n) (fun t => (ih t).1) s)

theorem shape_injective (n : ℕ) : Function.Injective (code n) := by
  induction n with
  | zero =>
    intro a b _
    change Unit at a b
    exact Subsingleton.elim a b
  | succ n ih =>
    intro s t eq
    simp only [code, add_left_inj] at eq
    exact multiset_injective (code n) ih (shape_factor n)
      (mul_left_cancel₀ (X_ne_zero : (X : P) ≠ 0) eq)

def forest {n : ℕ} (s : Multiset (Shape n)) := (s.map (code n)).prod

theorem forest_injective (n : ℕ) : Function.Injective (forest (n := n)) :=
  multiset_injective _ (shape_injective n) (shape_factor n)

def exterior : (n : ℕ) → Shape n → P
  | 0, _ => C y * X
  | n+1, s => C y * X * forest (n := n) s + (Multiset.map (exterior n) s).sum

def value {n : ℕ} (s t : Multiset (Shape n)) : P :=
  ((s+t).map (exterior n)).sum + X*C y*(forest s+forest t) +
    X^2*(forest s*forest t)

lemma pair_eq {K : Type} [CommRing K] [IsDomain K] {a b c d : K}
    (hs : a+b=c+d) (hp : a*b=c*d) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  have h : (a-c)*(a-d)=0 := by linear_combination a*hs-hp
  rcases mul_eq_zero.mp h with h|h
  · have e := sub_eq_zero.mp h
    rw [e] at hs
    exact .inl ⟨e,add_left_cancel hs⟩
  · have e := sub_eq_zero.mp h
    rw [e,add_comm c d] at hs
    exact .inr ⟨e,add_left_cancel hs⟩

/-- The unassigned multiset and the connected-set polynomial identify both sides. -/
theorem separate {n : ℕ} (s t u v : Multiset (Shape n))
    (pool : s+t=u+v) (h : value s t=value u v) :
    s=u ∧ t=v ∨ s=v ∧ t=u := by
  have hp : forest s * forest t = forest u * forest v := by
    simpa only [forest, Multiset.map_add, Multiset.prod_add] using congrArg forest pool
  unfold value at h
  rw [pool, hp] at h
  have hxy : (X : P) * C y ≠ 0 :=
    mul_ne_zero X_ne_zero (C_ne_zero.mpr (show y ≠ 0 from X_ne_zero))
  have hs := mul_left_cancel₀ hxy (add_left_cancel (add_right_cancel h))
  rcases pair_eq hs hp with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨forest_injective n a,forest_injective n b⟩
  · exact .inr ⟨forest_injective n a,forest_injective n b⟩

end D7.Edges
end
