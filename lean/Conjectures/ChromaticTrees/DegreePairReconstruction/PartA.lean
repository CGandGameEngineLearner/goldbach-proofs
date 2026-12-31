import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Functor
import Mathlib.Data.QPF.Univariate.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Lattice
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Finset.Functor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Vandermonde

section
open Polynomial
noncomputable section

namespace PairRootCode

abbrev P := ℤ[X]

inductive Tree where
  | node (w n : ℕ) (kids : Fin n → Tree) : Tree

inductive Same : Tree → Tree → Prop where
  | node {w m n : ℕ} {a : Fin m → Tree} {b : Fin n → Tree}
      (e : Fin m ≃ Fin n) (h : ∀ i, Same (a i) (b (e i))) :
      Same (.node w m a) (.node w n b)

def code : Tree → P
  | .node w n f => X ^ (w + 1) * ∏ i : Fin n, (code (f i) + C 2)

def branch (t : Tree) : P := code t + C 2

private abbrev evenIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

private lemma xp_weak (d : ℕ) : IsWeaklyEisensteinAt ((X : P) ^ d) evenIdeal := by
  constructor
  intro n hn
  rw [natDegree_X_pow] at hn
  rw [coeff_X_pow, ite_eq_right (Nat.ne_of_lt hn)]
  exact evenIdeal.zero_mem

private lemma prod_weak {ι : Type} (s : Finset ι) (f : ι → P)
    (hf : ∀ i, IsWeaklyEisensteinAt (f i) evenIdeal) :
    IsWeaklyEisensteinAt (∏ i ∈ s, f i) evenIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using xp_weak 0
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem eisen (t : Tree) :
    (branch t).Monic ∧ IsEisensteinAt (branch t) evenIdeal ∧
    0 < (branch t).natDegree ∧ (branch t).coeff 0 = 2 := by
  induction t with
  | node w n f ih =>
    let p : P := ∏ i : Fin n, branch (f i)
    let r : P := X ^ (w+1) * p
    have pm : p.Monic := monic_prod_of_monic _ _ (fun i _ => (ih i).1)
    have rm : r.Monic := (monic_X_pow _).mul pm
    have pos : 0 < r.natDegree := by
      dsimp only [r]
      rw [natDegree_X_pow_mul _ pm.ne_zero]
      omega
    have r0 : r.coeff 0 = 0 := by
      rw [← X_dvd_iff]
      exact dvd_mul_of_dvd_left (dvd_pow_self X (Nat.succ_ne_zero w)) p
    have weak : IsWeaklyEisensteinAt r evenIdeal :=
      (xp_weak _).mul (prod_weak _ _ (fun i => (ih i).2.1.isWeaklyEisensteinAt))
    have mon : (r + C 2).Monic :=
      rm.add_of_left (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp pos))
    have c0 : (r + C 2).coeff 0 = 2 := by rw [coeff_add, r0, zero_add, coeff_C_zero]
    change (r + C 2).Monic ∧ IsEisensteinAt (r + C 2) evenIdeal ∧
      0 < (r + C 2).natDegree ∧ (r + C 2).coeff 0 = 2
    refine ⟨mon, ?_, by rw [natDegree_add_C]; exact pos, c0⟩
    have pr : evenIdeal.IsPrime :=
      (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    apply mon.isEisensteinAt_of_mem_of_notMem pr.ne_top
    · intro k hk
      rw [natDegree_add_C] at hk
      rw [coeff_add]
      apply evenIdeal.add_mem (weak.mem hk)
      by_cases he : k = 0
      · rw [he, coeff_C_zero]
        exact Ideal.mem_span_singleton.mpr (dvd_refl _)
      rw [coeff_C, ite_eq_right he]
      exact evenIdeal.zero_mem
    · rw [c0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      decide

theorem branch_prime (t : Tree) : Prime (branch t) := by
  obtain ⟨m,h,d,_⟩ := eisen t
  exact irreducible_iff_prime.mp (h.irreducible
    ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two)
    m.isPrimitive d)

theorem branch_ne_X (t : Tree) : branch t ≠ X := by
  intro e
  have h := (eisen t).2.2.2
  rw [e, coeff_X, ite_eq_right (by decide)] at h
  exact (by decide : (0 : ℤ) ≠ 2) h

private lemma prime_mem {p : P} (hp : Prime p) (s : Multiset P) (hd : p ∣ s.prod) :
    ∃ q ∈ s, p ∣ q := by
  induction s using Multiset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using hd)).elim
  | @cons a s ih =>
    rw [Multiset.prod_cons] at hd
    rcases hp.dvd_or_dvd hd with h | h
    · exact ⟨a, Multiset.mem_cons_self _ _, h⟩
    obtain ⟨q,hq,hpq⟩ := ih h
    exact ⟨q, Multiset.mem_cons_of_mem hq, hpq⟩

theorem primes_unique {s t : Multiset P}
    (hs : ∀ p ∈ s, p.Monic ∧ Prime p)
    (ht : ∀ p ∈ t, p.Monic ∧ Prime p) (e : s.prod = t.prod) : s = t := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    cases t using Multiset.induction_on with
    | empty => rfl
    | @cons a l =>
      have h := (ht a (Multiset.mem_cons_self _ _)).2
      apply False.elim
      apply h.not_dvd_one
      rw [← Multiset.prod_zero (M := P), e]
      exact Multiset.dvd_prod (Multiset.mem_cons_self _ _)
  | @cons a s ih =>
    obtain ⟨ma,pa⟩ := hs a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons] at e
    obtain ⟨b,hb,d⟩ := prime_mem pa t (e ▸ dvd_mul_right a s.prod)
    obtain ⟨mb,pb⟩ := ht b hb
    have he := eq_of_monic_of_associated ma mb
      (pa.irreducible.associated_of_dvd pb.irreducible d)
    subst b
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.prod_cons] at e
    exact congrArg (Multiset.cons a) (ih (fun p h => hs p (Multiset.mem_cons_of_mem h))
      (fun p h => ht p (Multiset.mem_cons_of_mem h)) (mul_left_cancel₀ pa.ne_zero e))

def factors (w : ℕ) (b : Multiset Tree) : Multiset P :=
  Multiset.replicate w X + b.map branch

theorem factors_ok (w : ℕ) (b : Multiset Tree) :
    ∀ p ∈ factors w b, p.Monic ∧ Prime p := by
  intro p hp
  rcases Multiset.mem_add.mp hp with h | h
  · have he := (Multiset.mem_replicate.mp h).2
    subst p
    exact ⟨monic_X, prime_X⟩
  obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨(eisen t).1, branch_prime t⟩

theorem split_factors {w v : ℕ} {a b : Multiset Tree}
    (e : (factors w a).prod = (factors v b).prod) :
    w = v ∧ a.map branch = b.map branch := by
  classical
  have eq := primes_unique (factors_ok w a) (factors_ok v b) e
  have out (s : Multiset Tree) : (X : P) ∉ s.map branch := by
    intro h
    obtain ⟨t,_,e⟩ := Multiset.mem_map.mp h
    exact branch_ne_X t e
  have c := congrArg (Multiset.count (X : P)) eq
  simp only [factors, Multiset.count_add, Multiset.count_replicate,
    ite_true, Multiset.count_eq_zero_of_notMem (out _), add_zero] at c
  subst v
  exact ⟨rfl, add_left_cancel eq⟩

theorem factor_prod (w : ℕ) (s : Multiset Tree) :
    (factors w s).prod = X ^ w * (s.map branch).prod := by
  rw [factors, Multiset.prod_add, Multiset.prod_replicate]

def children {n : ℕ} (f : Fin n → Tree) : Multiset Tree := Finset.univ.val.map f

theorem node_formula (w n : ℕ) (f : Fin n → Tree) :
    code (.node w n f) = (factors (w+1) (children f)).prod := by
  rw [factor_prod, children, Multiset.map_map, code, Finset.prod_eq_multiset_prod]
  rfl

theorem code_same {a b : Tree} (h : code a = code b) : Same a b := by
  classical
  induction a generalizing b with
  | node w n f ih =>
    cases b with
    | node v m g =>
      rw [node_formula, node_formula] at h
      obtain ⟨he,hb⟩ := split_factors h
      have wv : w = v := Nat.succ.inj he
      subst v
      rw [children, children, Multiset.map_map, Multiset.map_map] at hb
      have hc (p : P) : Fintype.card {i // branch (f i) = p} =
          Fintype.card {j // branch (g j) = p} := by
        have e := congrArg (Multiset.countP (fun z => z = p)) hb
        rw [Multiset.countP_map, Multiset.countP_map] at e
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact e
      let e := fun p => Fintype.equivOfCardEq (hc p)
      refine Same.node (Equiv.ofFiberEquiv e) (fun i => ih i ?_)
      have eq := (Equiv.ofFiberEquiv_map e i).symm
      exact add_right_cancel eq

end PairRootCode
end
end

section
open Polynomial
noncomputable section

namespace PairPath

section Algebra

variable {R : Type*} [CommRing R]

def pre : List R → R
  | [] => 0
  | a :: s => a * (1 + pre s)

def post : List R → R
  | [] => 0
  | a :: s => post s + a * s.prod

def intervals : List R → R
  | [] => 0
  | a :: s => intervals s + pre (a :: s)

def gaps : List R → R
  | [] => 0
  | a :: s => a * (gaps s + post s - (if s = [] then 0 else s.prod))

theorem pre_append (s t : List R) : pre (s ++ t) = pre s + s.prod * pre t := by
  induction s with
  | nil => simp [pre]
  | cons a s ih =>
    rw [List.cons_append, pre, pre, ih, List.prod_cons]
    ring

theorem pre_reverse (s : List R) : pre s.reverse = post s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.reverse_cons, pre_append, ih, List.prod_reverse, pre, pre, post]
    ring

theorem overlap (s : List R) :
    pre s * post s = gaps s + s.prod * (((s.length - 1 : ℕ) : R) + intervals s) := by
  induction s with
  | nil => simp [pre, post, gaps, intervals]
  | cons a s ih =>
    rw [intervals, pre, post, gaps, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    cases s with
    | nil => simp [pre, post, gaps, intervals]
    | cons b t =>
      rw [ite_eq_right (List.cons_ne_nil _ _), List.length_cons, Nat.cast_succ]
      rw [List.length_cons, Nat.add_sub_cancel] at ih
      calc
        _ = a * (pre (b :: t) * post (b :: t)) +
            a * post (b :: t) + a ^ 2 * (b :: t).prod * (1 + pre (b :: t)) := by ring
        _ = _ := by rw [ih]; ring

theorem split_pair [IsDomain R] {a b c d : R}
    (hs : a + b = c + d) (hp : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have t : (a - c) * (a - d) = 0 := by
    calc
      _ = a * a - a * (c + d) + c * d := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp t with e | e
  · obtain rfl := sub_eq_zero.mp e
    exact Or.inl ⟨rfl, add_left_cancel hs⟩
  obtain rfl := sub_eq_zero.mp e
  rw [add_comm c] at hs
  exact Or.inr ⟨rfl, add_left_cancel hs⟩

def separable (W : R → Prop) : Prop :=
  ∀ (a b : R) (s t : List R), W a → W b →
    (∀ z ∈ s, W z) → (∀ z ∈ t, W z) →
    a * s.prod = b * t.prod → a * (1 + pre s) = b * (1 + pre t) → a = b

theorem peel [IsDomain R] {W : R → Prop} (hn : ∀ a, W a → a ≠ 0)
    (hw : separable W) {s t : List R} (hs : ∀ z ∈ s, W z) (ht : ∀ z ∈ t, W z)
    (hl : s.length = t.length) (hp : s.prod = t.prod) (hq : pre s = pre t) :
    s = t := by
  induction s generalizing t with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have ha := hs a (List.mem_cons_self ..)
      have hb := ht b (List.mem_cons_self ..)
      have h1 : ∀ z ∈ s, W z := fun z h => hs z (List.mem_cons_of_mem _ h)
      have h2 : ∀ z ∈ t, W z := fun z h => ht z (List.mem_cons_of_mem _ h)
      rw [List.prod_cons, List.prod_cons] at hp
      rw [pre, pre] at hq
      obtain rfl := hw a b s t ha hb h1 h2 hp hq
      have nz := hn a ha
      exact congrArg (List.cons a) (ih h1 h2 (Nat.succ.inj hl)
        (mul_left_cancel₀ nz hp) (add_left_cancel (mul_left_cancel₀ nz hq)))

theorem recover [IsDomain R] {W : R → Prop} (hn : ∀ a, W a → a ≠ 0)
    (hw : separable W) {s t : List R} (hs : ∀ z ∈ s, W z) (ht : ∀ z ∈ t, W z)
    (hl : s.length = t.length) (hp : s.prod = t.prod)
    (hq : pre s + post s = pre t + post t)
    (hi : intervals s = intervals t) (hg : gaps s = gaps t) :
    s = t ∨ s = t.reverse := by
  have e : pre s * post s = pre t * post t := by
    rw [overlap, overlap, hl, hp, hi, hg]
  rcases split_pair hq e with h | h
  · exact Or.inl (peel hn hw hs ht hl hp h.1)
  exact Or.inr (peel hn hw hs (fun z hz => ht z (List.mem_reverse.mp hz))
    (by rwa [List.length_reverse]) (by rwa [List.prod_reverse]) (by rw [pre_reverse]; exact h.1))

end Algebra

open PairRootCode

def block (p : P) : Prop :=
  p.Monic ∧ constantCoeff p = 0 ∧ ∀ q : P, constantCoeff q = 1 → IsRelPrime p q

private lemma prime_avoids {p q : P} (hp : Prime p)
    (h : ¬ constantCoeff p ∣ (1 : ℤ)) (hq : constantCoeff q = 1) : IsRelPrime p q := by
  intro d hd he
  obtain ⟨u,hu⟩ := hd
  rcases hp.irreducible.isUnit_or_isUnit hu with e | e
  · exact e
  exfalso
  apply h
  rw [← hq]
  obtain ⟨v,hv⟩ := he
  obtain ⟨b,hb⟩ := e.dvd (a := v)
  exact ⟨constantCoeff b, by rw [hv, hb, hu, ← mul_assoc, map_mul]⟩

theorem code_block (t : Tree) : block (code t) := by
  cases t with
  | node w n f =>
    rw [node_formula, factor_prod]
    refine ⟨(monic_X_pow _).mul (monic_multiset_prod_of_monic _ _
      (fun t _ => (eisen t).1)), by simp, ?_⟩
    intro q hq
    refine IsRelPrime.mul_left
      (IsRelPrime.pow_left (prime_avoids prime_X (by simp) hq)) ?_
    apply Multiset.prod_induction (fun p => IsRelPrime p q) _
      (fun _ _ => IsRelPrime.mul_left) isRelPrime_one_left
    intro p hp
    obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hp
    apply prime_avoids (branch_prime z) _ hq
    rw [constantCoeff_apply, (eisen z).2.2.2]
    exact Int.prime_two.not_dvd_one

private lemma strip {s t : List P} {a b : P} (ha : block a)
    (ht : ∀ z ∈ t, block z)
    (hq : a * (1 + pre s) = b * (1 + pre t)) :
    a ∣ b := by
  have h0 : constantCoeff (pre t) = 0 := by
    cases t with
    | nil => simp [pre]
    | cons c t => rw [pre, map_mul, (ht c (List.mem_cons_self ..)).2.1, zero_mul]
  exact (ha.2.2 _ (by rw [map_add, map_one, h0, add_zero])).dvd_of_dvd_mul_right
    ⟨1 + pre s, hq.symm⟩

theorem block_separable : separable block := by
  intro a b s t ha hb hs ht _ hq
  exact eq_of_monic_of_associated ha.1 hb.1 (associated_of_dvd_dvd
    (strip ha ht hq) (strip hb hs hq.symm))

theorem path_same {s t : List Tree} (h : s.map PairRootCode.code = t.map PairRootCode.code) :
    List.Forall₂ Same s t := by
  induction s generalizing t with
  | nil =>
    have ht : t = [] := List.map_eq_nil_iff.mp h.symm
    subst t
    exact .nil
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact .cons (code_same h.1) (ih h.2)

end PairPath
end
end

section
open Polynomial PairPath

noncomputable section

namespace PairRootCode

abbrev ZP := Polynomial P

def blueEdge (s : ZP × ZP) : ZP := s.1 + 2 * X * s.2
def redEdge (s : ZP × ZP) : ZP := 2 * s.1 + s.2

def states : Tree → ZP × ZP
  | .node w n f =>
    (∏ i : Fin n, blueEdge (states (f i)),
      C ((X : P) ^ (w + 1)) * ∏ i : Fin n, redEdge (states (f i)))

def vertices : Tree → ℕ
  | .node _ n f => 1 + ∑ i : Fin n, vertices (f i)

theorem states_zero (t : Tree) :
    constantCoeff (states t).1 = 1 ∧ constantCoeff (states t).2 = code t := by
  induction t with
  | node w n f ih =>
    have hb (i : Fin n) : constantCoeff (blueEdge (states (f i))) = 1 := by
      rw [blueEdge, map_add, (ih i).1, map_mul, map_mul]
      simp
    have hr (i : Fin n) : constantCoeff (redEdge (states (f i))) = branch (f i) := by
      rw [redEdge, map_add, map_mul, (ih i).1, (ih i).2]
      simp [branch, add_comm]
    have hc (a : P) : constantCoeff (C a) = a := by simp
    simp only [states, map_prod, hb, Finset.prod_const_one, map_mul, hc, hr]
    exact ⟨trivial, rfl⟩

theorem same_counts {a b : Tree} (h : Same a b) :
    vertices a = vertices b ∧ states a = states b := by
  induction h with
  | node e _ ih =>
    rw [vertices, vertices, states, states]
    refine ⟨congrArg (1 + ·) (Fintype.sum_equiv e _ _ (fun i => (ih i).1)), ?_⟩
    exact Prod.ext (Fintype.prod_equiv e _ _ (fun i => congrArg blueEdge (ih i).2))
      (congrArg (_ * ·) (Fintype.prod_equiv e _ _ (fun i => congrArg redEdge (ih i).2)))

def weight : Tree → ℕ
  | .node w _ _ => w + 1

def twigs : Tree → Multiset Tree
  | .node _ _ f => children f

def mass (s : List Tree) : ℕ := (s.map weight).sum

def forest : List Tree → Multiset Tree
  | [] => 0
  | a :: s => twigs a + forest s

theorem whole (s : List Tree) :
    (s.map code).prod = (factors (mass s) (forest s)).prod := by
  induction s with
  | nil => simp [mass, forest, factor_prod]
  | cons t s ih =>
    cases t with
    | node w n f =>
      have hm : mass (.node w n f :: s) = w + 1 + mass s := by
        simp [mass, weight]
      rw [List.map_cons, List.prod_cons, ih, node_formula, factor_prod, factor_prod,
        factor_prod, hm, forest, twigs, Multiset.map_add, Multiset.prod_add, pow_add]
      ring

private theorem same_image {a b : Multiset Tree} (h : a.map branch = b.map branch)
    {α : Type} (f : Tree → α) (ok : ∀ {t u}, Same t u → f t = f u) :
    a.map f = b.map f := by
  apply Multiset.rel_eq.mp
  apply Multiset.rel_map.mpr
  exact (Multiset.rel_map.mp (Multiset.rel_eq.mpr h)).mono
    (fun _ _ _ _ e => ok (code_same (add_right_cancel e)))

def offSize (s : List Tree) : ℕ := ((forest s).map vertices).sum

def outside (s : List Tree) : P :=
  (((forest s).map (blueEdge ∘ states)).prod).coeff 1

def extra (s : List Tree) : P :=
  (C ((X : P) ^ mass s) * ((forest s).map (redEdge ∘ states)).prod).coeff 1

theorem contract {s t : List Tree} (h : (s.map code).prod = (t.map code).prod) :
    offSize s = offSize t ∧ outside s = outside t ∧ extra s = extra t := by
  rw [whole, whole] at h
  obtain ⟨hm,hf⟩ := split_factors h
  have hc := same_image hf vertices (fun h => (same_counts h).1)
  have hb := same_image hf (blueEdge ∘ states) (fun h => congrArg blueEdge (same_counts h).2)
  have hr := same_image hf (redEdge ∘ states) (fun h => congrArg redEdge (same_counts h).2)
  unfold offSize outside extra
  rw [hm, hc, hb, hr]
  exact ⟨rfl, rfl, rfl⟩

structure Profile where
  count : ℕ
  neither : P
  either : P
  both : P
  two : P

def read (s : List Tree) : Profile :=
  let l := s.map code
  ⟨s.length + offSize s,
    outside s + 4 * (intervals l - (pre l + post l) + l.prod),
    2 * ((pre l + post l) - 2 * l.prod),
    l.prod,
    extra s + 4 * gaps l⟩

theorem reconstruct {s t : List Tree} (h : read s = read t) :
    List.Forall₂ Same s t ∨ List.Forall₂ Same s t.reverse := by
  have hp : (s.map code).prod = (t.map code).prod := congrArg Profile.both h
  obtain ⟨hc,ho,he⟩ := contract hp
  have hl := congrArg Profile.count h
  have hq := congrArg Profile.either h
  have hi := congrArg Profile.neither h
  have hg := congrArg Profile.two h
  simp only [read, hc, hp, ho, he] at hl hq hi hg
  have lengthEq : s.length = t.length := Nat.add_right_cancel hl
  have ends := sub_left_inj.mp (mul_left_cancel₀ (by norm_num : (2 : P) ≠ 0) hq)
  rw [ends] at hi
  have inside := sub_left_inj.mp (add_right_cancel
    (mul_left_cancel₀ (by norm_num : (4 : P) ≠ 0) (add_left_cancel hi)))
  have middle := mul_left_cancel₀ (by norm_num : (4 : P) ≠ 0) (add_left_cancel hg)
  have good (l : List Tree) : ∀ z ∈ l.map code, block z := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact code_block v
  rcases recover (W := block) (fun _ h => h.1.ne_zero) block_separable
    (good s) (good t) (by simpa using lengthEq) hp ends inside middle with a | b
  · exact Or.inl (path_same a)
  exact Or.inr (path_same (by rwa [List.map_reverse]))

end PairRootCode
end
end

section
open Polynomial PairPath
noncomputable section
namespace PairRootCode

structure Walk where
  bb : ZP
  br : ZP
  rb : ZP
  rr : ZP

def first (a : Tree) : Walk := ⟨(states a).1, 0, 0, (states a).2⟩

def extend (a : Tree) (w : Walk) : Walk :=
  let b := (states a).1
  let r := (states a).2
  ⟨b * (w.bb + X * (2 * w.rb)), b * (w.br + 2 * w.rr),
    r * (2 * w.bb + w.rb), r * (X * (2 * w.br) + w.rr)⟩

def walk : List Tree → Walk
  | [] => ⟨1, 0, 0, 0⟩
  | [a] => first a
  | a :: b :: l => extend a (walk (b :: l))

def blues (s : List Tree) : ZP := (s.map fun a => (states a).1).prod
def reds (s : List Tree) : ZP := (s.map fun a => (states a).2).prod

theorem blues_forest (s : List Tree) :
    blues s = ((forest s).map (blueEdge ∘ states)).prod := by
  induction s with
  | nil => simp [blues, forest]
  | cons t s ih =>
    cases t with
    | node w n f =>
      unfold blues at *
      rw [List.map_cons, List.prod_cons, ih, forest, Multiset.map_add,
        Multiset.prod_add, twigs, children, Multiset.map_map, states]
      rw [Finset.prod_eq_multiset_prod]
      rfl

theorem reds_forest (s : List Tree) :
    reds s = C ((X : P) ^ mass s) * ((forest s).map (redEdge ∘ states)).prod := by
  induction s with
  | nil => simp [reds, forest, mass]
  | cons t s ih =>
    cases t with
    | node w n f =>
      unfold reds at *
      have hm : mass (.node w n f :: s) = w + 1 + mass s := by simp [mass, weight]
      rw [List.map_cons, List.prod_cons, ih, forest, Multiset.map_add,
        Multiset.prod_add, twigs, children, Multiset.map_map, hm, pow_add, map_mul, states]
      have aux : (∏ i : Fin n, redEdge (states (f i))) =
          (Finset.univ.val.map ((redEdge ∘ states) ∘ f)).prod := by
        rw [Finset.prod_eq_multiset_prod]
        rfl
      dsimp only
      rw [aux]
      ring

private lemma linear (p q : ZP) : (p*q).coeff 1 =
    constantCoeff p * q.coeff 1 + p.coeff 1 * constantCoeff q := by
  rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide]
  simp

structure Counts (s : List Tree) : Prop where
  b0 : constantCoeff (blues s) = 1
  r0 : constantCoeff (reds s) = (s.map code).prod
  aa : constantCoeff (walk s).bb = 1
  ab : constantCoeff (walk s).br = 2 * (post (s.map code) - (s.map code).prod)
  ba : constantCoeff (walk s).rb = 2 * (pre (s.map code) - (s.map code).prod)
  bb : constantCoeff (walk s).rr = (s.map code).prod
  a1 : (walk s).bb.coeff 1 = (blues s).coeff 1 +
    4 * (intervals (s.map code) - (pre (s.map code) + post (s.map code)) + (s.map code).prod)
  b1 : (walk s).rr.coeff 1 = (reds s).coeff 1 + 4 * gaps (s.map code)

private lemma two : constantCoeff (2 : ZP) = 2 := by simp

private lemma advance (a : Tree) {s : List Tree} (ne : s ≠ []) (h : Counts s) :
    Counts (a :: s) := by
  have hw : walk (a :: s) = extend a (walk s) := by
    cases s with
    | nil => contradiction
    | cons => rfl
  have hb : blues (a :: s) = (states a).1 * blues s := by
    simp only [blues, List.map_cons, List.prod_cons]
  have hr : reds (a :: s) = (states a).2 * reds s := by
    simp only [reds, List.map_cons, List.prod_cons]
  have nz : s.map code ≠ [] := by simpa
  have xa : constantCoeff (X : ZP) = 0 := by simp
  obtain ⟨b,r⟩ := states_zero a
  constructor <;>
    simp only [hw, extend, hb, hr, linear, coeff_add, coeff_X_one,
      map_add, map_mul, two, xa, b, r, h.b0, h.r0, h.aa, h.ab, h.ba, h.bb, h.a1, h.b1,
      List.map_cons, List.prod_cons, intervals, post, pre, gaps, ite_eq_right nz] <;> ring

theorem counts (s : List Tree) (hne : s ≠ []) : Counts s := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases e : s = []
    · subst s
      obtain ⟨b,r⟩ := states_zero a
      constructor <;>
        simp [walk, first, blues, reds, intervals, pre, post, gaps,
          -constantCoeff_apply, b, r]
    exact advance a e (ih e)

def observed (s : List Tree) : Profile :=
  let w := walk s
  ⟨s.length + offSize s, w.bb.coeff 1,
    constantCoeff w.br + constantCoeff w.rb, constantCoeff w.rr, w.rr.coeff 1⟩

theorem observed_eq (s : List Tree) (hne : s ≠ []) : observed s = read s := by
  have h := counts s hne
  simp only [observed, read, h.a1, h.b1, h.ab, h.ba, h.bb, blues_forest, reds_forest,
    outside, extra]
  congr 1
  ring

theorem recover_walk {s t : List Tree} (hs : 2 ≤ s.length) (ht : 2 ≤ t.length)
    (h : observed s = observed t) :
    List.Forall₂ Same s t ∨ List.Forall₂ Same s t.reverse := by
  rw [observed_eq s (by rintro rfl; simp at hs),
      observed_eq t (by rintro rfl; simp at ht)] at h
  exact reconstruct h

end PairRootCode
end
end

section
noncomputable section
section

namespace StanleyM3

scoped instance bagQPF : QPF Multiset where
  toFunctor := Multiset.functor
  P := ⟨ℕ, Fin⟩
  abs a := ↑(List.ofFn a.2)
  repr s := ⟨s.toList.length, s.toList.get⟩
  abs_repr s := by rw [List.ofFn_get, Multiset.coe_toList]
  abs_map f a := by
    rcases a with ⟨n, g⟩
    change (↑(List.ofFn (f ∘ g)) : Multiset _) = Multiset.map f ↑(List.ofFn g)
    simp

def RTree := QPF.Fix Multiset

namespace RTree

def node (s : Multiset RTree) : RTree := QPF.Fix.mk s
def children (x : RTree) : Multiset RTree := QPF.Fix.dest x
def fold {α : Type} (op : Multiset α → α) : RTree → α := QPF.Fix.rec op

@[simp] theorem children_node (s : Multiset RTree) : (node s).children = s :=
  QPF.Fix.dest_mk s

@[simp] theorem node_children (x : RTree) : node x.children = x :=
  QPF.Fix.mk_dest x

@[simp] theorem fold_node {α : Type} (op : Multiset α → α) (s : Multiset RTree) :
    fold op (node s) = op (s.map (fold op)) := QPF.Fix.rec_eq op s

theorem induction {motive : RTree → Prop}
    (h : ∀ s : Multiset RTree, (∀ y ∈ s, motive y) → motive (node s)) (x : RTree) :
    motive x := by
  refine QPF.Fix.ind (F := Multiset) motive (fun s hs => h s ?_) x
  obtain ⟨t, ht⟩ := hs
  change t.map Subtype.val = s at ht
  rw [← ht]
  intro y hy
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
  exact z.property

def order : RTree → ℕ := fold (fun s => s.sum + 1)
def total (s : Multiset RTree) : ℕ := (s.map order).sum

@[simp] theorem order_node (s : Multiset RTree) : (node s).order = total s + 1 :=
  fold_node _ s

theorem order_pos (x : RTree) : 0 < x.order := by
  rw [← node_children x, order_node]
  exact Nat.zero_lt_succ _

@[simp] theorem total_zero : total 0 = 0 := by simp [total]
@[simp] theorem total_cons (x : RTree) (s : Multiset RTree) :
    total (x ::ₘ s) = x.order + total s := by simp [total]

theorem order_le_total {x : RTree} {s : Multiset RTree} (hx : x ∈ s) :
    x.order ≤ total s := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [total_cons]
  exact Nat.le_add_right _ _

theorem child_lt {x y : RTree} (hy : y ∈ x.children) : y.order < x.order := by
  have h := order_le_total hy
  have e := order_node x.children
  rw [node_children] at e
  omega

end RTree
end StanleyM3
end
end
end

section
noncomputable section
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

structure Model where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  root : V
  src : E → V
  dst : E → V
  proper : ∀ e, src e ≠ dst e

instance instFintypeModelV (M : Model) : Fintype M.V := M.fv
instance instFintypeModelE (M : Model) : Fintype M.E := M.fe

abbrev leaf : Model where
  V := Unit
  E := Empty
  root := ()
  src := Empty.elim
  dst := Empty.elim
  proper e := e.elim

abbrev graft (G H : Model) : Model where
  V := G.V ⊕ H.V
  E := Option (G.E ⊕ H.E)
  root := Sum.inl G.root
  src
    | none => Sum.inl G.root
    | some (.inl e) => Sum.inl (G.src e)
    | some (.inr e) => Sum.inr (H.src e)
  dst
    | none => Sum.inr H.root
    | some (.inl e) => Sum.inl (G.dst e)
    | some (.inr e) => Sum.inr (H.dst e)
  proper e := by
    rcases e with _|e|e
    · simp
    · exact fun h => G.proper e (Sum.inl.inj h)
    · exact fun h => H.proper e (Sum.inr.inj h)

abbrev Mask (G : Model) := G.E → Bool
def edge (G : Model) (e : G.E) : Sym2 G.V := s(G.src e,G.dst e)
def kept (G : Model) (A : Mask G) := fromEdgeSet (edge G '' {e | A e = true})
def whole (G : Model) := kept G (fun _ => true)

variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}
def combine (b : Bool) (A : Mask G) (B : Mask H) : Mask (graft G H)
  | none => b
  | some (.inl e) => A e
  | some (.inr e) => B e

def masks (G H : Model) : (Bool × Mask G × Mask H) ≃ Mask (graft G H) where
  toFun x := combine x.1 x.2.1 x.2.2
  invFun f := (f none,fun e => f (some (.inl e)),fun e => f (some (.inr e)))
  left_inv _ := rfl
  right_inv f := by funext i; rcases i with _|e|e <;> rfl

theorem active {e : G.E} (h : A e = true) : (kept G A).Adj (G.src e) (G.dst e) :=
  (fromEdgeSet_adj _).mpr ⟨⟨e,h,rfl⟩,G.proper e⟩

theorem reachable_ind {x y : G.V} {P : G.V → G.V → Prop}
    (refl : ∀ v, P v v) (symm : ∀ {a b}, P a b → P b a)
    (trans : ∀ {a b c}, P a b → P b c → P a c)
    (step : ∀ e, A e = true → P (G.src e) (G.dst e))
    (h : (kept G A).Reachable x y) : P x y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact refl _
  | tail _ he ih =>
    apply trans ih
    obtain ⟨⟨e,h,e'⟩,_⟩ := (fromEdgeSet_adj _).mp he
    rcases Sym2.eq_iff.mp e' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [← h₁,← h₂]; exact step e h
    rw [← h₁,← h₂]; exact symm (step e h)

theorem move_reach (f : G.V → H.V)
    (step : ∀ e, A e = true → (kept H B).Reachable (f (G.src e)) (f (G.dst e)))
    {x y : G.V} (h : (kept G A).Reachable x y) : (kept H B).Reachable (f x) (f y) :=
  reachable_ind (P := fun x y => (kept H B).Reachable (f x) (f y)) (fun _ => .rfl)
    (fun h => h.symm) (fun h h' => h.trans h') step h

abbrev joined (b : Bool) (A : Mask G) (B : Mask H) := kept (graft G H) (combine b A B)

abbrev left (G H : Model) (x : G.V) : (graft G H).V := Sum.inl x
abbrev right (G H : Model) (x : H.V) : (graft G H).V := Sum.inr x

def retrL (G H : Model) : (graft G H).V → G.V := Sum.elim id (fun _ => G.root)
def retrR (G H : Model) : (graft G H).V → H.V := Sum.elim (fun _ => H.root) id

theorem projectL {x y} (h : (joined b A B).Reachable x y) :
    (kept G A).Reachable (retrL G H x) (retrL G H y) := by
  refine move_reach _ ?_ h
  intro i hi
  rcases i with _|e|e
  · exact .rfl
  · exact (active (G := G) (A := A) (e := e) hi).reachable
  exact .rfl

theorem projectR {x y} (h : (joined b A B).Reachable x y) :
    (kept H B).Reachable (retrR G H x) (retrR G H y) := by
  refine move_reach _ ?_ h
  intro i hi
  rcases i with _|e|e
  · exact .rfl
  · exact .rfl
  exact (active (G := H) (A := B) (e := e) hi).reachable

theorem insideL {x y} :
    (joined b A B).Reachable (left G H x) (left G H y) ↔ (kept G A).Reachable x y := by
  refine ⟨fun h => projectL h,move_reach _ ?_⟩
  intro e he
  exact (active (G := graft G H) (A := combine b A B) (e := some (.inl e)) he).reachable

theorem insideR {x y} :
    (joined b A B).Reachable (right G H x) (right G H y) ↔ (kept H B).Reachable x y := by
  refine ⟨fun h => projectR h,move_reach _ ?_⟩
  intro e he
  exact (active (G := graft G H) (A := combine b A B) (e := some (.inr e)) he).reachable

theorem across {x y} :
    (joined b A B).Reachable (left G H x) (right G H y) ↔
      b = true ∧ (kept G A).Reachable x G.root ∧ (kept H B).Reachable H.root y := by
  constructor
  · intro h
    refine ⟨?_,projectL h,projectR h⟩
    by_contra hb
    let tag : (graft G H).V → Bool := Sum.elim (fun _ => false) (fun _ => true)
    have hh : tag (left G H x) = tag (right G H y) := by
      refine reachable_ind (P := fun x y => tag x = tag y) (fun _ => rfl)
        (fun e => e.symm) (fun e e' => e.trans e') ?_ h
      intro i hi
      rcases i with _|e|e
      · exact (hb hi).elim
      · rfl
      rfl
    exact Bool.false_ne_true hh
  rintro ⟨h,h₁,h₂⟩
  have ht := (active (G := graft G H) (A := combine b A B) (e := none) h).reachable
  exact (insideL.mpr h₁).trans (ht.trans (insideR.mpr h₂))

end StanleyM3.Cuts
end
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}

inductive Realizes : Model → RTree → Prop
  | single : Realizes leaf (node 0)
  | attach {G H : Model} {s : Multiset RTree} {x : RTree} :
      Realizes G (node s) → Realizes H x → Realizes (graft G H) (node (x ::ₘ s))

variable {x : RTree}

theorem exists_model (x : RTree) : ∃ G, Realizes G x := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => exact ⟨_,.single⟩
    | cons x s h =>
      obtain ⟨G,hG⟩ := h (fun y hy => ih _ (Multiset.mem_cons_of_mem hy))
      obtain ⟨H,hH⟩ := ih x (Multiset.mem_cons_self ..)
      exact ⟨_,.attach hG hH⟩

theorem Realizes.sizes (h : Realizes G x) :
    Fintype.card G.V = x.order ∧ Fintype.card G.E + 1 = x.order := by
  induction h with
  | single => simp [leaf]
  | @attach G H s y _ _ hg hh =>
    change Fintype.card (G.V ⊕ H.V) = _ ∧ Fintype.card (Option (G.E ⊕ H.E)) + 1 = _
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_sum,order_node,total_cons]
    rw [order_node] at hg
    omega

theorem Realizes.all_reach (h : Realizes G x) :
    ∀ v, (whole G).Reachable G.root v := by
  induction h with
  | single => intro v; cases v; exact .rfl
  | @attach G H s y _ _ hg hh =>
    have e : whole (graft G H) = joined true (G := G) (H := H) (fun _ => true) (fun _ => true) := by
      unfold whole joined
      congr 1
      funext i
      rcases i with _|e|e <;> rfl
    rw [e]
    rintro (v|v)
    · exact insideL.mpr (hg v)
    exact across.mpr ⟨rfl,.rfl,hh v⟩

def edgeIndex (G : Model) (e : G.E) : (whole G).edgeSet :=
  ⟨edge G e,(whole G).mem_edgeSet.mpr (active (G := G) (A := fun _ => true) (e := e) rfl)⟩

theorem onto_edges (G : Model) : Function.Surjective (edgeIndex G) := by
  rintro ⟨e,he⟩
  rw [whole,kept,edgeSet_fromEdgeSet] at he
  obtain ⟨i,_,hi⟩ := he.1
  exact ⟨i,Subtype.ext hi⟩

theorem Realizes.connected (h : Realizes G x) : (whole G).Connected :=
  (connected_iff _).mpr ⟨fun u v => (h.all_reach u).symm.trans (h.all_reach v),⟨G.root⟩⟩

theorem Realizes.edge_card (h : Realizes G x) : Nat.card (whole G).edgeSet = Nat.card G.E := by
  have hn := h.connected.card_vert_le_card_edgeSet_add_one
  have he := Nat.card_le_card_of_surjective _ (onto_edges G)
  rw [Nat.card_eq_fintype_card,h.sizes.1] at hn
  rw [Nat.card_eq_fintype_card (α := G.E)] at he ⊢
  have := h.sizes.2
  omega

theorem Realizes.tree (h : Realizes G x) : (whole G).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  exact ⟨h.connected,by rw [h.edge_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    h.sizes.1,h.sizes.2]⟩

theorem Realizes.bijective (h : Realizes G x) : Function.Bijective (edgeIndex G) :=
  (Nat.bijective_iff_surjective_and_card _).mpr ⟨onto_edges G,h.edge_card.symm⟩
end StanleyM3.Cuts
end
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

variable {G : SimpleGraph V} {u v : V}
omit [Fintype V] in
theorem component_tree (h : G.IsAcyclic) {F : SimpleGraph V} (hf : F ≤ G)
    (s : Set V) (hs : ∀ w, w ∈ s ↔ F.Reachable u w) :
    (G.induce s).IsTree := by
  have he : s = (F.connectedComponentMk u).supp := by
    ext w
    rw [hs,ConnectedComponent.mem_supp_iff,eq_comm]
    exact ⟨ConnectedComponent.sound,ConnectedComponent.exact⟩
  rw [he]
  refine ⟨?_,h.induce _⟩
  apply (F.connectedComponentMk u).connected_toSimpleGraph.mono
  intro a b hab
  exact hf (show F.Adj a.val b.val from hab)

omit [Fintype V] in
theorem fork (h : G.Connected) (u v w : V) :
    (G.deleteEdges {s(u,v)}).Reachable u w ∨ (G.deleteEdges {s(u,v)}).Reachable v w := by
  have hh := h.preconnected u w
  rw [reachable_iff_reflTransGen] at hh
  induction hh with
  | refl => exact Or.inl .rfl
  | @tail a b _ he ih =>
    by_cases hd : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp hd with ⟨_,h⟩|⟨_,h⟩
      · exact .inr (by rw [h])
      exact .inl (by rw [h])
    have hr := (deleteEdges_adj.mpr ⟨he,show s(a,b) ∉ ({s(u,v)} : Set (Sym2 V)) from hd⟩).reachable
    exact ih.imp (fun h => h.trans hr) (fun h => h.trans hr)

omit [Fintype V] in
theorem split_tree (h : G.IsTree) (he : G.Adj u v) :
    ∃ s : Set V, u ∈ s ∧ v ∈ sᶜ ∧ (G.induce s).IsTree ∧ (G.induce sᶜ).IsTree ∧
      ∀ a ∈ s, ∀ b ∈ sᶜ, (G.Adj a b ↔ a = u ∧ b = v) := by
  let F := G.deleteEdges {s(u,v)}
  have hn : ¬ F.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic he)
  let S := {a | F.Reachable u a}
  have hS : ∀ w, w ∈ Sᶜ ↔ F.Reachable v w := by
    intro w
    exact ⟨fun hh => (fork h.connected u v w).resolve_left hh,fun hh h' => hn (h'.trans hh.symm)⟩
  refine ⟨S,Reachable.rfl,hn,component_tree h.isAcyclic (deleteEdges_le {s(u,v)}) S
    (u := u) (fun _ => Iff.rfl),component_tree h.isAcyclic (deleteEdges_le _) _ hS,?_⟩
  intro a ha b hb
  constructor
  · intro had
    have eq : s(a,b) = s(u,v) := by
      by_contra hne
      have h' : F.Adj a b := deleteEdges_adj.mpr ⟨had,hne⟩
      exact hb ((show F.Reachable u a from ha).trans h'.reachable)
    exact (Sym2.eq_iff.mp eq).resolve_right (fun hh => hn (hh.1 ▸ (show F.Reachable u a from ha)))
  rintro ⟨rfl,rfl⟩
  exact he

omit [Fintype V] in
theorem neighbor_or_single (h : G.Connected) (u : V) :
    (∃ v, G.Adj u v) ∨ (∀ v, v = u) := by
  by_cases hs : ∃ v, G.Adj u v
  · exact Or.inl hs
  right
  intro v
  obtain ⟨w⟩ := h.preconnected u v
  cases w with
  | nil => rfl
  | cons h _ => exact (hs ⟨_,h⟩).elim

end StanleyM3.Cuts
end

section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

variable {G H : Model} {F : SimpleGraph V} {s : Set V} {u v : V}

theorem adj_index {x y : G.V} : (whole G).Adj x y ↔ ∃ e, edge G e = s(x,y) := by
  rw [← mem_edgeSet]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := onto_edges G ⟨_,he⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  rintro ⟨e,he⟩
  rw [← he]
  exact (edgeIndex G e).property

theorem left_adj (x y : G.V) :
    (whole (graft G H)).Adj (left G H x) (left G H y) ↔ (whole G).Adj x y := by
  rw [adj_index,adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,left] at he
    exact ⟨e,Sym2.eq_iff.mpr he⟩
  rintro ⟨e,he⟩
  exact ⟨some (.inl e),congrArg (Sym2.map (left G H)) he⟩

theorem right_adj (x y : H.V) :
    (whole (graft G H)).Adj (right G H x) (right G H y) ↔ (whole H).Adj x y := by
  rw [adj_index,adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,right] at he
    exact ⟨e,Sym2.eq_iff.mpr he⟩
  rintro ⟨e,he⟩
  exact ⟨some (.inr e),congrArg (Sym2.map (right G H)) he⟩

theorem bridge_adj (x : G.V) (y : H.V) :
    (whole (graft G H)).Adj (left G H x) (right G H y) ↔ x = G.root ∧ y = H.root := by
  rw [adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,right,left] at he
    exact ⟨he.1.symm,he.2.symm⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨none,rfl⟩

omit [Fintype V] in
theorem glue (a : whole G ≃g F.induce s) (b : whole H ≃g F.induce sᶜ)
    (ha : (a G.root).val = u) (hb : (b H.root).val = v)
    (hc : ∀ x ∈ s, ∀ y ∈ sᶜ, (F.Adj x y ↔ x = u ∧ y = v)) :
    ∃ e : whole (graft G H) ≃g F, e (graft G H).root = u := by
  let e : (graft G H).V ≃ V :=
    (Equiv.sumCongr a.toEquiv b.toEquiv).trans (Equiv.Set.sumCompl s)
  have el (x : G.V) : e (left G H x) = (a x).val := rfl
  have er (y : H.V) : e (right G H y) = (b y).val := rfl
  have cross (x : G.V) (y : H.V) :
      F.Adj (e (left G H x)) (e (right G H y)) ↔
        (whole (graft G H)).Adj (left G H x) (right G H y) := by
    rw [el,er,hc _ (a x).property _ (b y).property,bridge_adj,← ha,← hb,
      Subtype.val_inj,Subtype.val_inj,a.injective.eq_iff,b.injective.eq_iff]
  refine ⟨⟨e,?_⟩,ha⟩
  rintro (x|x) (y|y)
  · exact (a.map_adj_iff).trans (left_adj _ _).symm
  · exact cross x y
  · exact (F.adj_comm _ _).trans ((cross y x).trans ((whole _).adj_comm _ _))
  exact (b.map_adj_iff).trans (right_adj _ _).symm

end StanleyM3.Cuts
end

section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

def Represents (F : SimpleGraph V) (u : V) (x : RTree) :=
  ∃ G, Realizes G x ∧ ∃ e : whole G ≃g F, e G.root = u

variable {F : SimpleGraph V} {u : V} {x : RTree}

omit [Fintype V] in
theorem isolated (h : ∀ v, v = u) : Represents F u (node 0) := by
  let f : leaf.V ≃ V := {
    toFun := fun _ => u
    invFun := fun _ => ()
    left_inv := fun x => by cases x; rfl
    right_inv := fun x => (h x).symm }
  refine ⟨leaf,.single,⟨f,?_⟩,rfl⟩
  rintro ⟨⟩ ⟨⟩
  exact iff_of_false (F.loopless.irrefl _) ((whole leaf).loopless.irrefl _)

theorem from_graph (F : SimpleGraph V) (u : V) (h : F.IsTree) :
    ∃ x, Represents F u x := by
  suffices ∀ n : ℕ, ∀ (W : Type) [Fintype W], Fintype.card W < n →
      ∀ (J : SimpleGraph W) (v : W), J.IsTree → ∃ x, Represents J v x by
    exact this _ V (Nat.lt_succ_self _) F u h
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro W inst hw J r ht
    rcases neighbor_or_single ht.connected r with ⟨v,hv⟩|hs
    · obtain ⟨s,hr,hv',hl,hr',hc⟩ := split_tree ht hv
      have h₁ : Fintype.card s < Fintype.card W :=
        Fintype.card_subtype_lt (p := fun x => x ∈ s) (x := v) hv'
      have h₂ : Fintype.card (sᶜ : Set W) < Fintype.card W :=
        Fintype.card_subtype_lt (p := fun x => x ∈ sᶜ) (x := r) (fun h => h hr)
      obtain ⟨x,G,hG,a,ha⟩ := ih s (by omega) (J.induce s) ⟨r,hr⟩ hl
      obtain ⟨y,H,hH,b,hb⟩ := ih (sᶜ : Set W) (by omega) (J.induce sᶜ) ⟨v,hv'⟩ hr'
      obtain ⟨e,he⟩ := glue a b (congrArg Subtype.val ha) (congrArg Subtype.val hb) hc
      have hg : Realizes G (node x.children) := by rwa [node_children]
      exact ⟨_,_,.attach hg hH,e,he⟩
    exact ⟨_,isolated hs⟩

end StanleyM3.Cuts
end
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {G H J L : Model} {x : RTree}

def Same (G H : Model) : Prop := ∃ e : whole G ≃g whole H, e G.root = H.root

theorem Same.refl (G : Model) : Same G G := ⟨Iso.refl,rfl⟩

theorem Same.trans (h : Same G H) (h' : Same H J) : Same G J := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨RelIso.trans a b,(congrArg b ha).trans hb⟩

theorem Same.symm (h : Same G H) : Same H G := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a.symm,by rw [← ha]; exact a.toEquiv.symm_apply_apply _⟩

theorem Same.attach (h : Same G J) (h' : Same H L) : Same (graft G H) (graft J L) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  let e := Equiv.sumCongr a.toEquiv b.toEquiv
  have cross (x : G.V) (y : H.V) :
      (whole (graft J L)).Adj (left J L (a x)) (right J L (b y)) ↔
        (whole (graft G H)).Adj (left G H x) (right G H y) := by
    rw [bridge_adj,bridge_adj,← ha,← hb,a.injective.eq_iff,b.injective.eq_iff]
  refine ⟨⟨e,?_⟩,congrArg (left J L) ha⟩
  rintro (x|x) (y|y)
  · exact (left_adj (G:=J) (H:=L) (a x) (a y)).trans (a.map_adj_iff.trans (left_adj _ _).symm)
  · exact cross x y
  · exact (adj_comm _ _ _).trans ((cross y x).trans (adj_comm _ _ _))
  exact (right_adj (G:=J) (H:=L) (b x) (b y)).trans (b.map_adj_iff.trans (right_adj _ _).symm)

def switch (G H J : Model) : (graft (graft G H) J).V ≃ (graft (graft G J) H).V where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr x
    | .inr x => .inl (.inr x)
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr x
    | .inr x => .inl (.inr x)
  left_inv := by rintro ((x|x)|x) <;> rfl
  right_inv := by rintro ((x|x)|x) <;> rfl

theorem switch_adj {a b : (graft (graft G H) J).V}
    (h : (whole (graft (graft G H) J)).Adj a b) :
    (whole (graft (graft G J) H)).Adj (switch G H J a) (switch G H J b) := by
  obtain ⟨i,hi⟩ := adj_index.mp h
  rw [adj_index]
  change ∃ e, edge _ e = Sym2.map (switch G H J) s(a,b)
  rw [← hi]
  rcases i with _|(_|e|e)|e
  · exact ⟨some (.inl none),rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some (.inl (some (.inl e))),rfl⟩
  · exact ⟨some (.inr e),rfl⟩
  exact ⟨some (.inl (some (.inr e))),rfl⟩

theorem Same.swap (G H J : Model) :
    Same (graft (graft G H) J) (graft (graft G J) H) := by
  refine ⟨⟨switch G H J,?_⟩,rfl⟩
  intro a b
  refine ⟨fun h => ?_, switch_adj⟩
  have hs := switch_adj (G:=G) (H:=J) (J:=H) h
  have he (x : (graft (graft G H) J).V) : switch G J H (switch G H J x) = x := by
    rcases x with (x|x)|x <;> rfl
  rwa [he,he] at hs

theorem Realizes.extract (h : Realizes G x) :
    ∀ (y : RTree) (s : Multiset RTree), x = node (y ::ₘ s) →
      ∃ A B, Realizes A (node s) ∧ Realizes B y ∧ Same G (graft A B) := by
  induction h with
  | single =>
    intro y s e
    have h := congrArg children e
    simp at h
  | @attach G H l z hg hh ih _ =>
    intro y s e
    have hs := congrArg children e
    rw [children_node,children_node] at hs
    rcases Multiset.cons_eq_cons.mp hs with ⟨rfl,rfl⟩|⟨_,m,rfl,rfl⟩
    · exact ⟨_,_,hg,hh,Same.refl _⟩
    obtain ⟨A,B,ha,hb,hs⟩ := ih y m rfl
    exact ⟨_,_,.attach ha hh,hb,(hs.attach (Same.refl H)).trans (Same.swap ..)⟩

theorem Realizes.unique (h : Realizes G x) (h' : Realizes H x) : Same G H := by
  induction h generalizing H with
  | single =>
    have hr : ∀ A t, Realizes A t → t = node 0 → Same leaf A := by
      intro A t ht he
      cases ht with
      | single => exact Same.refl _
      | attach _ _ => have h := congrArg children he; simp at h
    exact hr _ _ h' rfl
  | @attach G J s y _ _ ih ij =>
    obtain ⟨A,B,ha,hb,hs⟩ := h'.extract y s rfl
    exact ((ih ha).attach (ij hb)).trans hs.symm

variable {V W : Type} {F : SimpleGraph V} {U : SimpleGraph W} {v : V} {u : W}

theorem Represents.iso (h : Represents F v x) (h' : Represents U u x) :
    ∃ e : F ≃g U, e v = u := by
  obtain ⟨G,hg,a,rfl⟩ := h
  obtain ⟨H,hh,b,rfl⟩ := h'
  obtain ⟨c,hc⟩ := hg.unique hh
  refine ⟨RelIso.trans (RelIso.trans a.symm c) b,?_⟩
  change b (c (a.toEquiv.symm (a.toEquiv G.root))) = b _
  rw [Equiv.symm_apply_apply,hc]

end StanleyM3.Cuts
end
end
end

section
open Polynomial StanleyM3 StanleyM3.Cuts PairRootCode
open scoped Classical
noncomputable section

namespace PairGraph

def vertex : Bool → ZP
  | false => 1
  | true => X * C (X : P)

def link : Bool → Bool → ZP
  | false, false => X
  | true, true => 1
  | _, _ => 2 * X

def weight (G : Model) (c : G.V → Bool) : ZP :=
  (∏ v, vertex (c v)) * ∏ e, link (c (G.src e)) (c (G.dst e))

def colors (G : Model) (f : (G.V → Bool) → ZP) := ∑ c, f c

def point (G : Model) (a : Bool) : ZP :=
  colors G fun c => if c G.root = a then weight G c else 0

def grid (G : Model) (v : G.V) (a b : Bool) : ZP :=
  colors G fun c => if c G.root = a ∧ c v = b then weight G c else 0

variable {G H : Model}

theorem point_total (G : Model) (v : G.V) (a : Bool) :
    point G a = grid G v a false + grid G v a true := by
  unfold point grid colors
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  cases c v <;> simp

theorem graft_weight (x : G.V → Bool) (y : H.V → Bool) :
    weight (graft G H) (Sum.elim x y) =
    weight G x * (link (x G.root) (y H.root) * weight H y) := by
  unfold weight
  rw [Fintype.prod_sum_type, Fintype.prod_option, Fintype.prod_sum_type]
  change ((∏ v, vertex (x v)) * ∏ v, vertex (y v)) *
      (link (x G.root) (y H.root) * ((∏ e, link (x (G.src e)) (x (G.dst e))) *
        ∏ e, link (y (H.src e)) (y (H.dst e)))) = _
  ring

theorem fold_colors (G H : Model) (F : ((graft G H).V → Bool) → ZP) :
    colors (graft G H) F = ∑ x : G.V → Bool, ∑ y : H.V → Bool, F (Sum.elim x y) := by
  let e := (Equiv.sumArrowEquivProdArrow G.V H.V Bool).symm
  let _ : Fintype ((graft G H).V → Bool) :=
    (fun M : Model => (inferInstance : Fintype (M.V → Bool))) (graft G H)
  change (∑ c, F c) = _
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  rfl

theorem attach_point (G H : Model) (a : Bool) :
    point (graft G H) a = point G a *
      (link a false * point H false + link a true * point H true) := by
  unfold point
  rw [fold_colors G H]
  unfold colors
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  change (if x G.root = a then weight (graft G H) (Sum.elim x y) else 0) = _
  rw [graft_weight]
  by_cases hx : x G.root = a <;> cases y H.root <;> simp [hx]

theorem attach_left (G H : Model) (v : G.V) (a b : Bool) :
    grid (graft G H) (.inl v) a b = grid G v a b *
      (link a false * point H false + link a true * point H true) := by
  unfold grid point
  rw [fold_colors G H]
  unfold colors
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  change (if x G.root = a ∧ x v = b then weight (graft G H) (Sum.elim x y) else 0) = _
  rw [graft_weight]
  by_cases hx : x G.root = a <;> by_cases hv : x v = b <;>
    cases y H.root <;> simp [hx, hv]

theorem attach_right (G H : Model) (v : H.V) (a b : Bool) :
    grid (graft G H) (.inr v) a b = point G a *
      (link a false * grid H v false b + link a true * grid H v true b) := by
  unfold grid point
  rw [fold_colors G H]
  unfold colors
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  change (if x G.root = a ∧ y v = b then weight (graft G H) (Sum.elim x y) else 0) = _
  rw [graft_weight]
  by_cases hx : x G.root = a <;> by_cases hv : y v = b <;>
    cases y H.root <;> simp [hx, hv]

def plain : Tree → RTree
  | .node _ n f => RTree.node (∑ i : Fin n, ({plain (f i)} : Multiset RTree))

theorem plain_same {t v : Tree} (h : Same t v) : plain t = plain v := by
  induction h with
  | node e _ ih =>
    rw [plain, plain]
    exact congrArg RTree.node (Fintype.sum_equiv e _ _ (fun i => by rw [ih i]))

def twig : Tree := .node 0 0 Fin.elim0

def grow : Tree → Tree → Tree
  | .node w n f, b => .node w (n+1) (Fin.cons (α := fun _ => Tree) b f)

theorem grow_plain (t v : Tree) : plain (grow t v) =
    RTree.node (plain v ::ₘ (plain t).children) := by
  cases t with
  | node w n f =>
    rw [grow, plain, plain, RTree.children_node, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Multiset.singleton_add]

theorem grow_vertices (t v : Tree) : vertices (grow t v) = vertices t + vertices v := by
  cases t with
  | node w n f =>
    rw [grow, vertices, vertices, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

theorem grow_states (t v : Tree) :
    states (grow t v) = ((states t).1 * blueEdge (states v),
      (states t).2 * redEdge (states v)) := by
  cases t with
  | node w n f =>
    rw [grow, states, states]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

def tone (t : Tree) : Bool → ZP
  | false => (states t).1
  | true => X * (states t).2

def lead (G : Model) : ZP := X ^ Fintype.card G.E

theorem lead_join (G H : Model) : lead (graft G H) = lead G * lead H * X := by
  unfold lead
  change (X : ZP) ^ Fintype.card (Option (G.E ⊕ H.E)) = _
  rw [Fintype.card_option, Fintype.card_sum, pow_succ, pow_add]

theorem card_join (G H : Model) :
    Fintype.card (graft G H).V = Fintype.card G.V + Fintype.card H.V :=
  Fintype.card_sum

structure Planted (G : Model) (x : RTree) (t : Tree) : Prop where
  root : plain t = x
  count : vertices t = Fintype.card G.V
  row : ∀ a, point G a = lead G * tone t a

theorem planted {x : RTree} (h : Realizes G x) : ∃ t, Planted G x t := by
  induction h with
  | single =>
    refine ⟨twig, ?_, ?_, ?_⟩
    · simp [twig, plain]
    · simp [twig, vertices, leaf]
    · intro a
      let e : Bool ≃ (Unit → Bool) :=
        ⟨fun b _ => b, fun f => f (), fun _ => rfl, fun _ => by funext i; cases i; rfl⟩
      have col (f : (leaf.V → Bool) → ZP) : colors leaf f =
          f (fun _ => true) + f (fun _ => false) := by
        let _ : Fintype (leaf.V → Bool) :=
          (fun M : Model => (inferInstance : Fintype (M.V → Bool))) leaf
        change (∑ c : leaf.V → Bool, f c) = _
        have h : (∑ c, f c) = ∑ b : Bool, f (e b) :=
          (Equiv.sum_comp e f).symm
        rw [h, Fintype.sum_bool]
        rfl
      unfold point
      rw [col]
      cases a <;> simp [weight, lead, leaf, vertex, tone, states, twig]
  | @attach G H s x _ _ ih ik =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨v,hv⟩ := ik
    refine ⟨grow t v, ?_, ?_, ?_⟩
    · rw [grow_plain, ht.root, hv.root, RTree.children_node]
    · rw [grow_vertices, ht.count, hv.count, card_join]
    intro a
    rw [attach_point, lead_join, ht.row, hv.row, hv.row]
    cases a <;> simp only [tone, grow_states, link, blueEdge, redEdge] <;> ring

end PairGraph
end
end

section
open Polynomial StanleyM3 StanleyM3.Cuts PairRootCode
open scoped Classical
noncomputable section
namespace PairGraph

def shade (w : Walk) : Bool → Bool → ZP
  | false, false => w.bb
  | false, true => X * w.br
  | true, false => X * w.rb
  | true, true => X * w.rr

def orderOf (s : List Tree) := s.length + offSize s

theorem order_cons (t : Tree) (s : List Tree) : orderOf (t :: s) = vertices t + orderOf s := by
  cases t with
  | node w n f =>
    unfold orderOf offSize
    rw [List.length_cons, forest, twigs, children, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, vertices, Finset.sum_eq_multiset_sum]
    change s.length + 1 + ((Finset.univ.val.map (vertices ∘ f)).sum +
      ((forest s).map vertices).sum) =
      1 + (Finset.univ.val.map (vertices ∘ f)).sum + (s.length + ((forest s).map vertices).sum)
    omega

theorem extend_twig (t v : Tree) (s : List Tree) (a b : Bool) :
    shade (walk (t :: s)) a b *
      (link a false * tone v false + link a true * tone v true) =
    X * shade (walk (grow t v :: s)) a b := by
  cases s <;> cases a <;> cases b <;>
    simp only [walk, extend, first, shade, link, tone, grow_states, blueEdge, redEdge] <;> ring

theorem extend_path (t v : Tree) (s : List Tree) (a b : Bool) :
    tone t a * (link a false * shade (walk (v :: s)) false b +
        link a true * shade (walk (v :: s)) true b) =
    X * shade (walk (t :: v :: s)) a b := by
  rw [walk]
  cases a <;> cases b <;> simp only [shade, extend, link, tone] <;> ring

structure Meets (G : Model) (v : G.V) (s : List Tree) : Prop where
  count : orderOf s = Fintype.card G.V
  first : v ≠ G.root → 2 ≤ s.length
  color : ∀ a b, grid G v a b = lead G * shade (walk s) a b

variable {G H : Model}

theorem meets_left {v : G.V} {t u : Tree} {s : List Tree} {y : RTree}
    (h : Meets G v (t :: s)) (k : Planted H y u) :
    Meets (graft G H) (.inl v) (grow t u :: s) := by
  constructor
  · have ht := h.count
    rw [order_cons] at ht
    rw [order_cons, grow_vertices, card_join, k.count]
    omega
  · intro ne
    exact h.first (fun e => ne (congrArg Sum.inl e))
  intro a b
  rw [attach_left, h.color, k.row, k.row, lead_join]
  calc
    _ = lead G * lead H * (shade (walk (t :: s)) a b *
        (link a false * tone u false + link a true * tone u true)) := by ring
    _ = _ := by rw [extend_twig]; ring

theorem meets_right {v : H.V} {t u : Tree} {s : List Tree} {x : RTree}
    (h : Planted G x t) (k : Meets H v (u :: s)) :
    Meets (graft G H) (.inr v) (t :: u :: s) := by
  constructor
  · rw [order_cons, h.count, k.count, card_join]
  · simp
  intro a b
  rw [attach_right, h.row, k.color, k.color, lead_join]
  calc
    _ = lead G * lead H * (tone t a *
      (link a false * shade (walk (u :: s)) false b +
       link a true * shade (walk (u :: s)) true b)) := by ring
    _ = _ := by rw [extend_path]; ring

theorem path_exists {x : RTree} (h : Realizes G x) (v : G.V) :
    ∃ (t : Tree) (s : List Tree), Meets G v (t :: s) := by
  induction h with
  | single =>
    obtain ⟨t,ht⟩ := planted Realizes.single
    refine ⟨t, [], ?_, ?_, ?_⟩
    · rw [order_cons, ht.count]
      simp [orderOf, offSize, forest]
    · cases v
      exact fun e => (e rfl).elim
    intro a b
    cases v
    change grid leaf leaf.root a b = _
    by_cases e : a = b
    · subst b
      have q : grid leaf leaf.root a a = point leaf a := by simp [grid, point]
      rw [q, ht.row]
      cases a <;> rfl
    have q : grid leaf leaf.root a b = 0 := by
      unfold grid colors
      apply Finset.sum_eq_zero
      exact fun c _ => ite_eq_right (fun r => e (r.1.symm.trans r.2))
    rw [q]
    cases a <;> cases b <;> simp [shade, walk, first] at *
  | @attach G H s x hg hh ih ik =>
    cases v with
    | inl v =>
      obtain ⟨t,l,h⟩ := ih v
      obtain ⟨u,k⟩ := planted hh
      exact ⟨_,_,meets_left h k⟩
    | inr v =>
      obtain ⟨u,l,k⟩ := ik v
      obtain ⟨t,h⟩ := planted hg
      exact ⟨_,_,meets_right h k⟩

end PairGraph
end
end

section
noncomputable section
namespace UniformPendant
open Finset SimpleGraph
open scoped Topology
variable {l n m r : ℕ}

def substW (r : ℕ) (x : Fin l → ℝ) (i : Fin l) : ℝ :=
  x i * ((∑ j, x j) - x i)^r

theorem localRange (hr : 1 ≤ r) (hl : r+1 < l) :
    Set.range (substW (l := l) r) ∈ 𝓝 (substW r (1 : Fin l → ℝ)) := by
  let P (i : Fin l) : (Fin l → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let S := ∑ i, P i
  have sumS (x : Fin l → ℝ) : S x = ∑ i, x i := by
    rw [show S = ∑ i, P i from rfl, ContinuousLinearMap.sum_apply]
    rfl
  let a : ℝ := ((l:ℝ)-1)^r - r*((l:ℝ)-1)^(r-1)
  let b : ℝ := r*((l:ℝ)-1)^(r-1)
  have hl' : (r:ℝ) + 1 < l := by exact_mod_cast hl
  have lp : 0 < (l:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have pa : 0 < a := by
    have e : a = ((l:ℝ)-1-r)*((l:ℝ)-1)^(r-1) := by
      unfold a
      conv_lhs =>
        lhs
        rw [← Nat.sub_add_cancel hr, pow_succ]
      ring
    rw [e]
    exact mul_pos (by linarith) (pow_pos lp _)
  have pb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg lp.le _)
  let D (i : Fin l) := a • P i + b • S
  let L := ContinuousLinearMap.pi D
  have diff : HasStrictFDerivAt (substW r) L (1 : Fin l → ℝ) := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    have hp := (P i).hasStrictFDerivAt (x := (1 : Fin l → ℝ))
    have hs := S.hasStrictFDerivAt (x := (1 : Fin l → ℝ))
    have h := hp.mul ((hs.sub hp).pow r)
    have f : (fun x : Fin l → ℝ => substW r x i) =
        (⇑(P i)) * (fun x => ((⇑S - ⇑(P i)) x)^r) := by
      funext x
      simp [substW,sumS,P]
    rw [f]
    apply h.congr_fderiv
    ext x
    simp [D,P,sumS, a,b, nsmul_eq_mul,smul_eq_mul]
    ring
  have inj : Function.Injective L := by
    intro x y eq
    have hw (i : Fin l) : a*x i + b*S x = a*y i + b*S y := by
      have := congrFun eq i
      simpa [L,D,P,smul_eq_mul] using this
    have all := Finset.sum_congr (s₁ := univ) rfl (fun i _ => hw i)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,Fintype.card_fin,
      nsmul_eq_mul] at all
    rw [← sumS x,← sumS y] at all
    have t : (a + l*b)*S x = (a + l*b)*S y := by
      simp only [add_mul,mul_assoc]
      rw [mul_left_comm b (l:ℝ) (S x), mul_left_comm b (l:ℝ) (S y)] at all
      exact all
    have e := mul_left_cancel₀
      (ne_of_gt (add_pos_of_pos_of_nonneg pa (mul_nonneg (Nat.cast_nonneg l) pb))) t
    funext i
    have u := hw i
    rw [e] at u
    exact mul_left_cancel₀ pa.ne' (add_right_cancel u)
  have sur : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)
  rw [← diff.map_nhds_eq_of_surj sur]
  rw [Filter.mem_map]
  exact Filter.mem_of_superset Filter.univ_mem (fun x _ => ⟨x,rfl⟩)

def χ (G : SimpleGraph (Fin n)) (l : ℕ) : MvPolynomial (Fin l) ℤ := by
  classical
  exact ∑ c : (Fin n → Fin l), if (∀ u v, G.Adj u v → c u ≠ c v) then
    ∏ v : Fin n, MvPolynomial.X (c v) else 0

def wt (G : SimpleGraph (Fin n)) (x : Fin l → ℝ) : ℝ := by
  classical
  exact ∑ c : (Fin n → Fin l), if (∀ u v, G.Adj u v → c u ≠ c v) then
    ∏ v : Fin n, x (c v) else 0

theorem wt_eval (G : SimpleGraph (Fin n)) (x : Fin l → ℝ) :
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (χ G l)) = wt G x := by
  classical
  simp only [χ,wt,map_sum,map_prod,apply_ite,map_zero,MvPolynomial.map_X,MvPolynomial.eval_X]

def same (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) := ∀ l, χ G l = χ H l

theorem same.real {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (eq : same G H) (x : Fin l → ℝ) : wt G x = wt H x := by
  rw [← wt_eval, ← wt_eval, eq l]

theorem poly_of_open {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {y : Fin l → ℝ} (h : ∀ᶠ x in 𝓝 y, wt G x = wt H x) : χ G l = χ H l := by
  obtain ⟨ε,hε,u⟩ := Metric.mem_nhds_iff.mp h
  apply MvPolynomial.map_injective (Int.castRingHom ℝ) (by
    intro a b he
    change (a:ℝ) = b at he
    exact_mod_cast he)
  apply MvPolynomial.funext_set (fun i => Set.Ioo (y i - ε) (y i + ε))
    (fun i => Set.Ioo_infinite (by linarith))
  intro x hx
  rw [wt_eval,wt_eval]
  apply u
  rw [Metric.mem_ball,dist_pi_lt_iff hε]
  intro i
  obtain ⟨h1,h2⟩ := hx i (Set.mem_univ i)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem pad (G : SimpleGraph (Fin n)) {q : ℕ} (e : Fin l ↪ Fin q) (x : Fin l → ℝ) :
    wt G x = wt G (Function.extend e x 0) := by
  classical
  unfold wt
  let push : (Fin n → Fin l) → (Fin n → Fin q) := fun c i => e (c i)
  apply Fintype.sum_of_injective push (fun c d h => funext fun i => e.injective (congrFun h i))
  · intro d hd
    have miss : ∃ v, d v ∉ Set.range e := by
      by_contra! t
      choose c hc using t
      exact hd ⟨c,funext hc⟩
    obtain ⟨v,hv⟩ := miss
    split
    · exact prod_eq_zero (mem_univ v) (Function.extend_apply' _ _ _ hv)
    · rfl
  · intro c
    simp only [push,Ne,e.injective.eq_iff,e.injective.extend_apply]

theorem undo {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (hr : 1 ≤ r)
    (eq : ∀ (l : ℕ) (x : Fin l → ℝ), wt G (substW r x) = wt H (substW r x)) :
    same G H := by
  have big (q : ℕ) (hq : r+1 < q) : χ G q = χ H q := by
    apply poly_of_open (y := substW r (1 : Fin q → ℝ))
    filter_upwards [localRange hr hq] with y hy
    obtain ⟨x,rfl⟩ := hy
    exact eq q x
  intro l
  let e : Fin l ↪ Fin (l+r+2) := Fin.castLEEmb (by omega)
  apply poly_of_open (y := (0 : Fin l → ℝ))
  filter_upwards with x
  rw [pad G e,pad H e,← wt_eval,← wt_eval,big _ (by omega)]

def star (G : SimpleGraph (Fin n)) (r : ℕ) : SimpleGraph (Fin (n*(r+1))) :=
  SimpleGraph.fromRel fun x y =>
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm y
    (p.2.val = 0 ∧ q.2.val = 0 ∧ G.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ p.2.val = 0 ∧ q.2.val ≠ 0)

def v (r : ℕ) (i : Fin n) (a : Fin (r+1)) : Fin (n*(r+1)) := finProdFinEquiv (i,a)
def root (r : ℕ) (i : Fin n) := v r i 0
def leaf (i : Fin n) (a : Fin r) := v r i a.succ

@[simp] lemma veq {i j : Fin n} {a b : Fin (r+1)} :
    v r i a = v r j b ↔ i = j ∧ a = b := by simp [v]

@[simp] lemma req {i j : Fin n} : root r i = root r j ↔ i = j := by simp [root]
@[simp] lemma leq {i j : Fin n} {a b : Fin r} : leaf i a = leaf j b ↔ i = j ∧ a = b := by
  simp [leaf]
@[simp] lemma lr (i j : Fin n) (a : Fin r) : leaf i a ≠ root r j := by simp [root,leaf]
@[simp] lemma rl (i j : Fin n) (a : Fin r) : root r i ≠ leaf j a := (lr _ _ _).symm

lemma casesV (x : Fin (n*(r+1))) : (∃ i, x = root r i) ∨ ∃ i a, x = leaf i a := by
  obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := r+1)).surjective x
  cases a using Fin.cases with
  | zero => exact Or.inl ⟨i,rfl⟩
  | succ a => exact Or.inr ⟨i,a,rfl⟩

variable (G : SimpleGraph (Fin n))

@[simp] lemma rrAdj (i j : Fin n) :
    (star G r).Adj (root r i) (root r j) ↔ G.Adj i j := by
  simp only [star, root, v,SimpleGraph.fromRel_adj,Equiv.symm_apply_apply]
  simp
  exact ⟨fun e => e.2.elim id Adj.symm, fun e => ⟨e.ne,.inl e⟩⟩

@[simp] lemma lrAdj (i j : Fin n) (a : Fin r) :
    (star G r).Adj (leaf i a) (root r j) ↔ i = j := by
  simp only [star,leaf,root,v,eq_comm,SimpleGraph.fromRel_adj,Equiv.symm_apply_apply]
  simp
@[simp] lemma rlAdj (i j : Fin n) (a : Fin r) :
    (star G r).Adj (root r i) (leaf j a) ↔ i = j := by
  rw [adj_comm,lrAdj,eq_comm]
@[simp] lemma llAdj (i j : Fin n) (a b : Fin r) :
    ¬ (star G r).Adj (leaf i a) (leaf j b) := by
  simp only [star,leaf,v,SimpleGraph.fromRel_adj,Equiv.symm_apply_apply]
  simp

theorem proper (c : Fin (n*(r+1)) → Fin l) :
    (∀ u w, (star G r).Adj u w → c u ≠ c w) ↔
      (∀ i j, G.Adj i j → c (root r i) ≠ c (root r j)) ∧
      (∀ i a, c (root r i) ≠ c (leaf i a)) := by
  constructor
  · intro H
    exact ⟨fun i j e => H _ _ ((rrAdj G i j).mpr e),fun i a => H _ _ (by simp)⟩
  · rintro ⟨A,B⟩ u w e
    rcases casesV u with ⟨i,rfl⟩|⟨i,a,rfl⟩ <;>
      rcases casesV w with ⟨j,rfl⟩|⟨j,b,rfl⟩
    · exact A i j ((rrAdj G i j).mp e)
    · obtain rfl := (rlAdj G i j b).mp e
      exact B i b
    · obtain rfl := (lrAdj G i j a).mp e
      exact (B i a).symm
    · exact False.elim (llAdj G i j a b e)

def splitColors (n l r : ℕ) :
    (Fin (n*(r+1)) → Fin l) ≃ ((Fin n → Fin l) × (Fin n → Fin r → Fin l)) where
  toFun c := (fun i => c (root r i), fun i a => c (leaf i a))
  invFun p x :=
    let t : Fin n × Fin (r+1) := finProdFinEquiv.symm x
    Fin.cons (α := fun _ => Fin l) (p.1 t.1) (p.2 t.1) t.2
  left_inv c := by
    funext x
    rcases casesV x with ⟨i,rfl⟩ | ⟨i,a,rfl⟩ <;> simp [leaf,root,v]
  right_inv p := by ext <;> simp [leaf,root,v]

lemma byStars (x : Fin l → ℝ) (c : Fin (n*(r+1)) → Fin l) :
    (∏ z, x (c z)) = (∏ i, x (c (root r i))) * ∏ i, ∏ a : Fin r, x (c (leaf i a)) := by
  rw [← Equiv.prod_comp (finProdFinEquiv (m := n) (n := r+1)) (fun z => x (c z)),
    Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact prod_congr rfl (fun i _ => Fin.prod_univ_succ _)

lemma leafSum (x : Fin l → ℝ) (r : ℕ) (c : Fin n → Fin l) :
    (∑ d : Fin n → Fin r → Fin l,
      if ∀ i a, c i ≠ d i a then ∏ i, ∏ a, x (d i a) else 0) =
      ∏ i, ((∑ j, x j) - x (c i))^r := by
  classical
  have one (i : Fin n) :
      (∑ j, if c i ≠ j then x j else 0) = (∑ j, x j) - x (c i) := by
    rw [← sum_filter]
    have e : (univ.filter fun j => c i ≠ j) = univ.erase (c i) := by ext; simp [eq_comm]
    rw [e,eq_sub_iff_add_eq]
    exact sum_erase_add _ x (mem_univ _)
  have single (i : Fin n) : ((∑ j, x j) - x (c i))^r =
      ∑ u : Fin r → Fin l, if ∀ a, c i ≠ u a then ∏ a, x (u a) else 0 := by
    have h := Fintype.prod_sum (κ := fun _ : Fin r => Fin l)
      (fun _ j => if c i ≠ j then x j else 0)
    simp only [one,prod_const,card_univ,Fintype.card_fin,Fintype.prod_ite_zero] at h
    rw [h]
    apply sum_congr rfl
    intro u _
    split_ifs <;> rfl
  simp_rw [single]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro d _
  rw [Fintype.prod_ite_zero]
  split_ifs <;> rfl

lemma substitution (x : Fin l → ℝ) (r : ℕ) :
    wt (star G r) x = wt G (substW r x) := by
  classical
  let val (p : (Fin n → Fin l) × (Fin n → Fin r → Fin l)) :=
    if ∀ i j, G.Adj i j → p.1 i ≠ p.1 j then
      (∏ i, x (p.1 i)) * (if ∀ i a, p.1 i ≠ p.2 i a then ∏ i, ∏ a, x (p.2 i a) else 0)
    else 0
  calc
    _ = ∑ p, val p := by
      unfold wt
      apply Fintype.sum_equiv (splitColors n l r)
      intro c
      simp only [proper,byStars,val,splitColors,Equiv.coe_fn_mk]
      split_ifs <;> first | rfl | simp_all
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold wt
      apply sum_congr rfl
      intro c _
      by_cases hc : ∀ i j, G.Adj i j → c i ≠ c j
      · simp only [val,ite_eq_left hc,← mul_sum,leafSum,substW,prod_mul_distrib]
      · simp [val,hc]

theorem same_star_iff (H : SimpleGraph (Fin m)) (hr : 1 ≤ r) :
    same G H ↔ same (star G r) (star H r) := by
  constructor
  · intro e k
    apply poly_of_open (y := (0 : Fin k → ℝ))
    filter_upwards with x
    rw [substitution,substitution,e.real]
  · intro e
    apply undo hr
    intro k x
    rw [← substitution,← substitution,e.real]

open scoped Classical

lemma sumV (F : Fin (n*(r+1)) → ℕ) : (∑ x, F x) =
    (∑ i, F (root r i)) + ∑ i, ∑ a : Fin r, F (leaf i a) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := r+1)) F,
    Fintype.sum_prod_type, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => Fin.sum_univ_succ _)

lemma countV (P : Fin (n*(r+1)) → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun i => P (root r i)).card +
      ∑ i, (univ.filter fun a : Fin r => P (leaf i a)).card := by
  simp only [card_filter]
  exact sumV _

lemma leafOnly (i : Fin n) (a : Fin r) {x : Fin (n*(r+1))} :
    (star G r).Adj (leaf i a) x ↔ x = root r i := by
  rcases casesV x with ⟨j,rfl⟩|⟨j,b,rfl⟩ <;> simp [eq_comm]

@[simp] lemma leafDeg (i : Fin n) (a : Fin r) : (star G r).degree (leaf i a) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  exact ⟨root r i,by simp,fun _ h => (leafOnly G i a).mp h⟩

lemma deg_formula {z : ℕ} (T : SimpleGraph (Fin z)) (x : Fin z) :
    (univ.filter fun y => T.Adj x y).card = T.degree x := by
  rw [← T.neighborFinset_eq_filter]
  rfl

lemma leaves (i : Fin n) : (∑ j : Fin n, (univ.filter fun _a : Fin r => i = j).card) = r := by
  simp [apply_ite Finset.card]

@[simp] lemma rootDeg (i : Fin n) : (star G r).degree (root r i) = G.degree i + r := by
  rw [← deg_formula,countV]
  simp only [rrAdj,rlAdj,deg_formula,leaves]

lemma rootGe (hG : G.IsTree) (hr : 1 ≤ r) (hn : 2 ≤ n) (i : Fin n) :
    2 ≤ (star G r).degree (root r i) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  have w := hG.connected.preconnected.degree_pos_of_nontrivial i
  rw [rootDeg]
  omega

theorem properStar (hr : 1 ≤ r) :
    (∀ x, (star G r).degree x = 1 ∨ ∃ u, (star G r).Adj x u ∧ (star G r).degree u = 1) ∧
    (∀ x, 2 ≤ (star G r).degree x →
      (univ.filter fun y => (star G r).Adj x y ∧ (star G r).degree y = 1).card = r) := by
  constructor
  · intro x
    rcases casesV x with ⟨i,rfl⟩|⟨i,a,rfl⟩
    · exact Or.inr ⟨leaf i (⟨0,hr⟩ : Fin r),by simp⟩
    · exact Or.inl (leafDeg G i a)
  · intro x hx
    rcases casesV x with ⟨i,rfl⟩|⟨i,a,rfl⟩
    · rw [countV]
      have e : (univ.filter fun j => (star G r).Adj (root r i) (root r j) ∧
          (star G r).degree (root r j) = 1) = ∅ := by
        ext j
        simp only [mem_filter,mem_univ,true_and,rrAdj,rootDeg,notMem_empty,iff_false]
        rintro ⟨a,b⟩
        have := a.degree_pos_right
        omega
      rw [e,card_empty,zero_add]
      simp only [rlAdj,leafDeg,and_true,leaves]
    · simp at hx

theorem branches (hG : G.IsTree) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (univ.filter fun x => 2 ≤ (star G r).degree x ∧
      3 ≤ (univ.filter fun y => (star G r).Adj x y ∧ 2 ≤ (star G r).degree y).card).card =
    (univ.filter fun i => 3 ≤ G.degree i).card := by
  have e (i : Fin n) :
      (univ.filter fun y => (star G r).Adj (root r i) y ∧ 2 ≤ (star G r).degree y).card =
      G.degree i := by
    rw [countV]
    simp only [rootGe G hG hr hn, rrAdj, and_true,deg_formula,leafDeg]
    simp
  rw [countV]
  simp only [e,rootGe G hG hr hn,true_and,leafDeg]
  simp

def inclusion (r : ℕ) : G →g star G r where
  toFun := root r
  map_rel' := fun {_ _} h => (rrAdj G _ _).mpr h

theorem connectedStar (hG : G.IsTree) (r : ℕ) : (star G r).Connected := by
  obtain ⟨i⟩ := hG.connected.nonempty
  refine (star G r).connected_iff_exists_forall_reachable.mpr ⟨root r i,?_⟩
  have h (j : Fin n) : (star G r).Reachable (root r i) (root r j) :=
    (hG.connected i j).map (inclusion G r)
  intro x
  rcases casesV x with ⟨j,rfl⟩|⟨j,a,rfl⟩
  · exact h j
  · exact (h j).trans ((rlAdj G j j a).mpr rfl).reachable

theorem treeStar (hG : G.IsTree) (r : ℕ) : (star G r).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connectedStar G hG r,?_⟩
  rw [Nat.card_eq_fintype_card,card_edgeSet,Nat.card_eq_fintype_card,Fintype.card_fin]
  have degree := (star G r).sum_degrees_eq_twice_card_edges
  rw [sumV] at degree
  simp only [rootDeg,leafDeg,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,G.sum_degrees_eq_twice_card_edges] at degree
  have edges := hG.card_edgeFinset
  rw [Fintype.card_fin] at edges
  have sz : n*(r+1) = n*r+n := by ring
  omega

def base (n r : ℕ) (x : Fin (n*(r+1))) : Fin n := (finProdFinEquiv.symm x).1

@[simp] lemma base_root (i : Fin n) : base n r (root r i) = i := by
  simp only [base,root,v,Equiv.symm_apply_apply]
@[simp] lemma base_leaf (i : Fin n) (a : Fin r) : base n r (leaf i a) = i := by
  simp only [base,leaf,v,Equiv.symm_apply_apply]

lemma projAdj {x y : Fin (n*(r+1))} (h : (star G r).Adj x y) :
    G.dist (base n r x) (base n r y) ≤ 1 := by
  rcases casesV x with ⟨i,rfl⟩|⟨i,a,rfl⟩ <;>
    rcases casesV y with ⟨j,rfl⟩|⟨j,b,rfl⟩
  · rw [base_root,base_root,dist_eq_one_iff_adj.mpr ((rrAdj G i j).mp h)]
  · obtain rfl := (rlAdj G i j b).mp h
    simp
  · obtain rfl := (lrAdj G i j a).mp h
    simp
  · exact False.elim (llAdj G i j a b h)

lemma projection (hG : G.IsTree) {x y : Fin (n*(r+1))} (p : (star G r).Walk x y) :
    G.dist (base n r x) (base n r y) ≤ p.length := by
  induction p with
  | nil => simp
  | cons e w ih =>
    rw [Walk.length_cons,add_comm]
    exact hG.connected.dist_triangle.trans (Nat.add_le_add (projAdj G e) ih)

theorem rootDist (hG : G.IsTree) (r : ℕ) (i j : Fin n) :
    (star G r).dist (root r i) (root r j) = G.dist i j := by
  refine le_antisymm ((inclusion G r).dist_le (hG.connected i j)) ?_
  obtain ⟨p,hp⟩ := (connectedStar G hG r).exists_walk_length_eq_dist (root r i) (root r j)
  simpa only [base_root,hp] using projection G hG p

theorem leafDist (hG : G.IsTree) (i : Fin n) (a : Fin r) (y : Fin (n*(r+1)))
    (ne : leaf i a ≠ y) :
    (star G r).dist (leaf i a) y = (star G r).dist (root r i) y + 1 := by
  have c := connectedStar G hG r
  apply le_antisymm
  · have t := c.dist_triangle (u := leaf i a) (v := root r i) (w := y)
    rw [dist_eq_one_iff_adj.mpr ((lrAdj G i i a).mpr rfl)] at t
    omega
  · obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist (leaf i a) y
    rw [← hp]
    cases p with
    | nil => contradiction
    | cons e w =>
      rw [← (leafOnly G i a).mp e,Walk.length_cons]
      exact Nat.add_le_add_right (dist_le w) _

theorem diamStar (hG : G.IsTree) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (star G r).diam = G.diam + 2 := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  have c := connectedStar G hG r
  have ne := c.nonempty
  have gtop := connected_iff_ediam_ne_top.mp hG.connected
  have stop := connected_iff_ediam_ne_top.mp c
  have close (x : Fin (n*(r+1))) : (star G r).dist x (root r (base n r x)) ≤ 1 := by
    rcases casesV x with ⟨i,rfl⟩ | ⟨i,a,rfl⟩
    · simp
    · rw [base_leaf,dist_eq_one_iff_adj.mpr ((lrAdj G i i a).mpr rfl)]
  apply le_antisymm
  · obtain ⟨x,y,e⟩ := (star G r).exists_dist_eq_diam
    have cx := close x
    have cy := close y
    rw [dist_comm] at cy
    have t1 := c.dist_triangle (u := x) (v := root r (base n r x)) (w := y)
    have t2 := c.dist_triangle (u := root r (base n r x)) (v := root r (base n r y)) (w := y)
    rw [rootDist G hG] at t2
    have h := dist_le_diam (u := base n r x) (v := base n r y) gtop
    omega
  · obtain ⟨i,j,e⟩ := G.exists_dist_eq_diam
    have ij : i ≠ j := by
      intro h
      subst j
      exact diam_ne_zero_of_ediam_ne_top gtop (by simpa using e.symm)
    let a : Fin r := ⟨0,hr⟩
    have u := dist_le_diam (u := leaf i a) (v := leaf j a) stop
    rw [leafDist G hG i a _ (by simp [ij]),dist_comm,
      leafDist G hG j a _ (lr _ _ _),rootDist G hG,dist_comm,e] at u
    exact u

theorem iso_iff (H : SimpleGraph (Fin m)) (hG : G.IsTree) (hr : 1 ≤ r) :
    Nonempty (G ≃g H) ↔ Nonempty (star G r ≃g star H r) := by
  constructor
  · rintro ⟨f⟩
    let g : Fin (n*(r+1)) ≃ Fin (m*(r+1)) :=
      finProdFinEquiv.symm.trans
        ((f.toEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    have h1 (i : Fin n) : g (root r i) = root r (f i) := by
      simp only [g,root,v,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
      rfl
    have h2 (i : Fin n) (a : Fin r) : g (leaf i a) = leaf (f i) a := by
      simp only [g,leaf,v,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
      rfl
    refine ⟨⟨g,?_⟩⟩
    intro x y
    rcases casesV x with ⟨i,rfl⟩|⟨i,a,rfl⟩ <;>
      rcases casesV y with ⟨j,rfl⟩|⟨j,b,rfl⟩ <;> simp [h1,h2,f.map_adj_iff]
  · rintro ⟨f⟩
    have eq : n = m := by
      have c := f.card_eq
      rw [Fintype.card_fin,Fintype.card_fin] at c
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r+1) c
    subst m
    by_cases hn : 2 ≤ n
    · have existsRoot (i : Fin n) : ∃ j, f (root r i) = root r j := by
        rcases casesV (f (root r i)) with w|⟨j,a,e⟩
        · exact w
        · have t := f.degree_eq (root r i)
          rw [e,leafDeg] at t
          have := rootGe G hG hr hn i
          omega
      choose g hg using existsRoot
      have gi : Function.Injective g := by
        intro x y e
        exact req.mp (f.injective ((hg x).trans (by rw [e,hg y])))
      let E := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,rfl⟩)
      refine ⟨⟨E,?_⟩⟩
      intro i j
      change H.Adj (g i) (g j) ↔ G.Adj i j
      rw [← rrAdj (r := r) H,← hg,← hg,f.map_adj_iff,rrAdj]
    · refine ⟨⟨Equiv.refl _,?_⟩⟩
      intro i j
      have : i = j := by omega
      subst j
      change H.Adj i i ↔ G.Adj i i
      simp

end UniformPendant
open UniformPendant

theorem Conjectures.ChromaticTrees.ProperRootedProductReduction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  let leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
  let IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
  let IsKWeightedProper {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    IsProperTree T ∧ ∀ v : Fin n, (2 ≤ T.degree v → leafNeighborCount T v = k - 1)
  let coreBranchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n =>
      2 ≤ T.degree v ∧
      3 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card).card
  let leafExtend {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin (n * k)) :=
    SimpleGraph.fromRel fun x y =>
      let p := finProdFinEquiv.symm x
      let q := finProdFinEquiv.symm y
      (p.2.val = 0 ∧ q.2.val = 0 ∧ T.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ p.2.val = 0 ∧ q.2.val ≠ 0)
  exact ∀ (n m k : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    2 ≤ k → T.IsTree → T'.IsTree →
      (leafExtend T k).IsTree ∧
      IsKWeightedProper (leafExtend T k) k ∧
      (2 ≤ n → (leafExtend T k).diam = T.diam + 2 ∧ coreBranchCount (leafExtend T k) = branchCount T) ∧
      (Nonempty (T ≃g T') ↔ Nonempty (leafExtend T k ≃g leafExtend T' k)) ∧
      (OrdinaryCSFEq T T' ↔ OrdinaryCSFEq (leafExtend T k) (leafExtend T' k))) := by
  classical
  intro chromSymPoly OrdinaryCSFEq branchCount leafNeighborCount IsProperTree
    IsKWeightedProper coreBranchCount leafExtend n m k T U hk ht hu
  cases k with
  | zero => omega
  | succ r =>
    have hr : 1 ≤ r := by omega
    refine ⟨treeStar T ht r,properStar T hr,?_,iso_iff T U ht hr,same_star_iff T U hr⟩
    intro hn
    exact ⟨diamStar T ht hr hn,branches T ht hr hn⟩
end
end
