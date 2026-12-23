import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book010
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.EReal.Operations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α β R : Type*} [CommRing R]

theorem contract_skip (f : α → R) (P : List α → R) (s : β → α) (b : List β)
    (l : List α) (h : ∀ p y q, b = p ++ y :: q → f (s y) * P ((p ++ q).map s ++ l) = 0) :
    contract f P (b.map s ++ l) =
      (-1 : R) ^ b.length * contract f (fun xs => P (b.map s ++ xs)) l := by
  induction b generalizing P with
  | nil => simp
  | cons y b ih =>
    have hz := h [] y b rfl
    simp only [List.nil_append] at hz
    have e := ih (fun xs => P (s y :: xs))
      (fun p z q he => h (y :: p) z q (congrArg (y :: ·) he))
    simp only [List.map_cons, List.cons_append, contract_cons, hz, zero_sub, e,
      List.length_cons, pow_succ, mul_neg_one, neg_mul]

variable [DecidableEq β] (k : α → α → R) (t s : β → α) (w : β → ℝ) (valid : β → Prop)
    (hw : ∀ x, valid x → 0 < w x) (ht : ∀ x y, k (t x) (t y) = 0)
    (hp : ∀ x y, valid x → valid y → w y ≤ w x → k (t x) (s y) = if x = y then 1 else 0)

omit [DecidableEq β] in
include ht in
private theorem wick_test (x : β) (a b : List β) :
    wick k ((x :: a).map t ++ b.map s) =
      (-1 : R) ^ a.length * contract (k (t x)) (fun u => wick k (a.map t ++ u)) (b.map s) := by
  rw [List.map_cons, List.cons_append, wick_cons]
  exact contract_skip _ _ t a _ (fun _ _ _ _ => by rw [ht, zero_mul])

include hw ht hp in
private theorem nonzero_perm (a b : List β) (va : ∀ x ∈ a, valid x) (vb : ∀ x ∈ b, valid x)
    (le : (b.map w).sum ≤ (a.map w).sum) (ne : wick k (a.map t ++ b.map s) ≠ 0) :
    a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b =>
      have hy := hw y (vb y (by simp))
      have h : 0 ≤ (b.map w).sum := List.sum_nonneg (by
        simp only [List.forall_mem_map]
        exact fun z hz => (hw z (vb _ (by simp [hz]))).le)
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at le
      linarith
  | cons x a ih =>
    by_contra hn
    apply ne
    rw [wick_test k t s ht]
    have v : ∀ p y q, b = p ++ y :: q →
        k (t x) (s y) * wick k (a.map t ++ (p ++ q).map s) = 0 := by
      intro p y q e
      have perm : b.Perm (y :: (p ++ q)) := by rw [e]; exact List.perm_middle
      have bound : w y + ((p ++ q).map w).sum ≤ w x + (a.map w).sum := by
        rw [(perm.map w).sum_eq] at le
        exact le
      have vx := va x (by simp)
      have vy := vb y (perm.mem_iff.mpr (by simp))
      by_cases h : w y < w x
      · have he : x ≠ y := by rintro rfl; exact h.false
        rw [hp x y vx vy h.le, ite_eq_right he, zero_mul]
      by_cases h' : wick k (a.map t ++ (p ++ q).map s) = 0
      · rw [h', mul_zero]
      have e' : a.Perm (p ++ q) := ih _ (fun z hz => va z (by simp [hz]))
        (fun z hz => vb z (perm.mem_iff.mpr (by simp [hz]))) (by linarith) h'
      have he : x ≠ y := by
        rintro rfl
        exact hn ((e'.cons x).trans perm.symm)
      rw [hp x y vx vy (by linarith [(e'.map w).sum_eq]), ite_eq_right he, zero_mul]
    have h := contract_skip (k (t x)) (fun u => wick k (a.map t ++ u)) s b []
      (by simpa only [List.append_nil] using v)
    simp only [List.append_nil, contract_nil, mul_zero] at h
    rw [h, mul_zero]

include hw ht hp in
private theorem wick_diag (a : List β) (va : ∀ x ∈ a, valid x) (ha : a.Nodup) :
    wick k (a.map t ++ a.reverse.map s) = 1 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.nodup_cons] at ha
    rw [List.forall_mem_cons] at va
    rw [wick_test k t s ht, List.reverse_cons, List.map_append, List.map_singleton]
    have v : ∀ p y q, a.reverse = p ++ y :: q →
        k (t x) (s y) * wick k (a.map t ++ ((p ++ q).map s ++ [s x])) = 0 := by
      intro p y q e
      have perm : a.Perm (y :: (p ++ q)) := by
        apply (List.reverse_perm a).symm.trans
        rw [e]
        exact List.perm_middle
      have hy : y ∈ a := perm.mem_iff.mpr (by simp)
      by_cases h : w y ≤ w x
      · have he : x ≠ y := fun e => ha.1 (e ▸ hy)
        rw [hp x y va.1 (va.2 y hy) h, ite_eq_right he, zero_mul]
      let b := (p ++ q) ++ [x]
      have vb : ∀ z ∈ b, valid z := by
        intro z hz
        rcases List.mem_append.mp hz with h₁ | h₂
        · exact va.2 z (perm.mem_iff.mpr (.tail _ h₁))
        · exact (List.mem_singleton.mp h₂).symm ▸ va.1
      have bound : (b.map w).sum ≤ (a.map w).sum := by
        rw [(perm.map w).sum_eq]
        simp only [b, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil]
        linarith
      have z : wick k (a.map t ++ b.map s) = 0 := by
        by_contra he
        have e' := nonzero_perm k t s w valid hw ht hp a b va.2 vb bound he
        exact ha.1 (e'.mem_iff.mpr (by simp [b]))
      simpa only [b, List.map_append, List.map_singleton, mul_zero] using congrArg (k (t x) (s y) * ·) z
    rw [contract_skip _ _ _ _ _ v, List.length_reverse, contract_cons, contract_nil,
      sub_zero, List.append_nil, hp x x va.1 va.1 le_rfl, ite_eq_left rfl, ih va.2 ha.2]
    simp [← mul_pow]

include hw ht hp in

theorem wick_pivot (a b : List β) (va : ∀ x ∈ a, valid x) (vb : ∀ x ∈ b, valid x)
    (ha : a.Nodup) (hc : a.Perm b → a = b) (le : (b.map w).sum ≤ (a.map w).sum) :
    wick k (a.reverse.map t ++ b.map s) = if a = b then 1 else 0 := by
  have vr : ∀ x ∈ a.reverse, valid x := by simpa using va
  by_cases he : a = b
  · subst b
    simpa using wick_diag k t s w valid hw ht hp a.reverse vr ((List.reverse_perm a).nodup_iff.mpr ha)
  rw [ite_eq_right he]
  by_contra hn
  have e := nonzero_perm k t s w valid hw ht hp a.reverse b vr vb (by simpa using le) hn
  exact he (hc ((List.reverse_perm a).symm.trans e))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α R : Type*} [CommRing R] {r : ℕ} {k : α → α → R}

private theorem contract_last (f : α → R) (P : List α → R) (p : List α) (y : α)
    (h : ∀ z ∈ p, f z = 0) :
    contract f P (p ++ [y]) = (-1 : R) ^ p.length * (f y * P p) := by
  induction p generalizing P with
  | nil => simp [contract_cons]
  | cons x p ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.cons_append, contract_cons, h.1, zero_mul, zero_sub, ih _ h.2,
      List.length_cons, pow_succ, mul_neg_one, neg_mul]

theorem wick_last (x y : α) (p : List α) (h : ∀ z ∈ p, k x z = 0) :
    wick k (x :: (p ++ [y])) = k x y * wick k p := by
  rw [wick_cons, contract_last _ _ _ _ h]
  by_cases he : p.length % 2 = 1
  · rw [wick_odd he, mul_zero, mul_zero]
  · have e : Even p.length := ⟨p.length / 2, by omega⟩
    rw [e.neg_one_pow, one_mul]

theorem wick_unpaired (skew : ∀ x y, k y x = -k x y)
    (p s : List α) (x : α) (h : ∀ y ∈ p ++ s, k x y = 0) :
    wick k (p ++ x :: s) = 0 := by
  have e := wick_swap_blocks skew [] p [x] s
  simp only [List.nil_append, List.append_assoc, List.singleton_append] at e
  rw [e, List.cons_append, wick_cons, contract_vanish _ _ _ h, mul_zero]

theorem wick_dual (skew : ∀ x y, k y x = -k x y) (A B : Mode r → α)
    (hA : ∀ x y, k (A x) (A y) = 0) (hB : ∀ x y, k (B x) (B y) = 0)
    (hAB : ∀ x y, k (A x) (B y) = if x = y then 1 else 0)
    (a b : Wedge r) :
    wick k (a.val.map A ++ b.val.reverse.map B) = if a.val = b.val then 1 else 0 := by
  have left (x : Mode r) (a b : List (Mode r)) (hx : x ∉ b) :
      ∀ z ∈ a.map A ++ b.reverse.map B, k (A x) z = 0 := by
    simp only [List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
    refine ⟨fun z _ => hA _ _, fun z hz => ?_⟩
    rw [hAB, ite_eq_right (show x ≠ z from fun e => hx (e ▸ hz))]
  have right (y : Mode r) (a b : List (Mode r)) (hy : y ∉ a) :
      wick k (a.map A ++ (y :: b).reverse.map B) = 0 := by
    rw [List.reverse_cons, List.map_append, List.map_singleton, ← List.append_assoc]
    apply wick_unpaired skew
    simp only [List.append_nil, List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
    refine ⟨fun z hz => ?_, fun z _ => hB _ _⟩
    rw [skew, hAB, ite_eq_right (show z ≠ y from fun e => hy (e ▸ hz)), neg_zero]
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change wick k (a.map A ++ b.reverse.map B) = if a = b then 1 else 0
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons y b => rw [right _ _ _ (by simp)]; simp
  | cons x a ih =>
    cases b with
    | nil =>
      rw [List.map_cons, List.cons_append, wick_cons, contract_vanish _ _ _ (left _ _ _ (by simp))]
      simp
    | cons y b =>
      rw [List.pairwise_cons] at ha hb
      rcases lt_trichotomy (toLex x) (toLex y) with h | h | h
      · have hx : x ∉ y :: b := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h.ne (congrArg toLex e), fun e => h.asymm (hb.1 _ e)⟩
        rw [List.map_cons, List.cons_append, wick_cons, contract_vanish _ _ _ (left _ _ _ hx)]
        simp [show x ≠ y from fun e => hx (by simp [e])]
      · have h' := toLex.injective h
        subst y
        have hx : x ∉ b := fun e => (hb.1 _ e).false
        rw [List.map_cons, List.cons_append, List.reverse_cons, List.map_append, ← List.append_assoc,
          List.map_singleton, wick_last _ _ _ (left _ _ _ hx), hAB, ite_eq_left rfl, one_mul, ih ha.2 b hb.2]
        simp
      · have hy : y ∉ x :: a := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h.ne (congrArg toLex e), fun e => h.asymm (ha.1 _ e)⟩
        rw [right _ _ _ hy]
        simp [show x ≠ y from fun e => hy (by simp [e])]

theorem fusion_empty (R : Type*) [CommRing R] {r : ℕ} (a b : Wedge r) :
    fusion R a.val [] b.val = if a.val = b.val then 1 else 0 := by
  simp only [fusion, marks, List.map_nil, List.append_nil]
  apply wick_dual (pairing_skew R)
  · intro x y
    change (if x.1 = y.1 then (0 : R) else 0) = 0
    simp
  · intro x y
    change (if x.1 = y.1 then (0 : R) else 0) = 0
    simp
  · intro x y
    change (if x.1 = y.1 then (if x.2 = y.2 then (1 : R) else 0) else 0) = _
    simp only [Prod.ext_iff, ite_and]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset

abbrev Probe (n d : ℕ) :=
  {w : Wedge n // (∀ x ∈ w.val, x.2 = 0) ∧ w.val.length ≤ d ∧ w.val.length % 2 = 0}

variable {F A I : Type*} [Field F] {n d : ℕ}

def mark (a : A → F × ℕ) (i : A) : Site F 1 := ((a i).1, 0, (a i).2)

def probeEval (a : A → F × ℕ) (z : Fin n → F) (w : Probe n d) (xs : List A) : F :=
  wick fieldKernel (w.val.val.map (fun j => (z j.1, 0, j.2)) ++ xs.map (mark a))

private theorem ordered_mem (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (p : List (Fin n)) (hp : p.length ≤ d) :
    (fun i => wick fieldKernel (p.map (fun j => (z j, 0, 0)) ++ (xs i).map (mark a))) ∈ M := by
  classical
  by_cases ho : p.length % 2 = 0
  · let q := p.map (fun j => (j, 0))
    let g (j : Mode n) : Site F 1 := (z j.1, 0, j.2)
    obtain ⟨v, hv, h⟩ := normalize F q
    have ok (w : Wedge n) (hw : w ∈ v.support) :
        (fun i => wick fieldKernel (w.val.map g ++ (xs i).map (mark a))) ∈ M := by
      have hperm := hv w hw
      have hl : w.val.length = p.length := by rw [← hperm.length_eq]; simp [q]
      have hz (x) (hx : x ∈ w.val) : x.2 = 0 := by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mpr hx)
        rfl
      exact hM ⟨w, hz, hl.trans_le hp, by rw [hl, ho]⟩
    convert M.sum_mem (fun w hw => M.smul_mem (v w) (ok w hw)) using 1
    funext i
    simpa [q, g, Function.comp_def, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
      using h _ (alternates_map fieldKernel_skew fieldKernel_self g ((xs i).map (mark a)))
  · convert M.zero_mem using 1
    funext i
    apply wick_odd
    simp only [List.length_append, List.length_map]
    have := heven i
    omega

private abbrev Entry (A F : Type*) := (A → F) ⊕ A

private def test (a : A → F × ℕ) : Entry A F → Entry A F → F
  | .inl _, .inl _ => 0
  | .inl f, .inr j => -f j
  | .inr j, .inl f => f j
  | .inr i, .inr j => fieldKernel (mark a i) (mark a j)

private theorem test_skew (a : A → F × ℕ) (x y : Entry A F) :
    test a y x = - test a x y := by
  cases x <;> cases y <;> simp [test]
  exact fieldKernel_skew _ _

private def pole (a : A → F × ℕ) (z : F) (i : A) : F :=
  (z - (a i).1)⁻¹ ^ ((a i).2 + 1)

private theorem pole_eq (a : A → F × ℕ) (z : F) (i : A) :
    fieldKernel (mark a i) (z, 0, 0) = pole a z i := by
  simp [fieldKernel, coeff, mark, pole]

private theorem remove_pairs (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (p : List (Fin n)) (hp : p.length ≤ d) :
    (fun i => wick (test a)
      (p.map (fun j => .inl (pole a (z j))) ++ (xs i).map .inr)) ∈ M := by
  let f : Fin n ⊕ A → Site F 1 := Sum.elim (fun j => (z j, 0, 0)) (mark a)
  let g : Fin n ⊕ A → Entry A F := Sum.elim (fun j => .inl (pole a (z j))) .inr
  let k x y := fieldKernel (f x) (f y)
  let l x y := test a (g x) (g y) - k x y
  let X (i : I) : List (Fin n ⊕ A) := (xs i).map .inr
  let Y : List (Fin n ⊕ A) := p.map .inl
  have skip (i : I) (x y : Fin n ⊕ A) (hy : y ∈ X i) : l x y = 0 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    cases x with
    | inl j =>
      change -pole a (z j) s - fieldKernel (z j, 0, 0) (mark a s) = 0
      rw [fieldKernel_skew, pole_eq, sub_self]
    | inr j => exact sub_self _
  have hv := partial_mem M l (fun i q => wick k (q ++ X i)) Y (by
    intro q hq
    obtain ⟨q, hqp, rfl⟩ := List.sublist_map_iff.mp hq
    have hw := ordered_mem a z xs M heven hM q (hqp.length_le.trans hp)
    convert hw using 1
    funext i
    unfold k
    rw [← wick_map fieldKernel f]
    simp [X, f, Function.comp_def])
  convert hv using 1
  funext i
  rw [← wick_add_append l k _ _ (skip i)]
  simp only [l, sub_add_cancel]
  rw [← wick_map (test a) g]
  simp [X, Y, g, Function.comp_def]

private theorem covectors_mem (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (q : List (A → F)) (hc : ∀ f ∈ q, f ∈ Submodule.span F (Set.range (fun j => pole a (z j))))
    (p : List (Fin n)) (hp : p.length + q.length ≤ d) :
    (fun i => wick (test a) (p.map (fun j => .inl (pole a (z j))) ++ q.map .inl ++
      (xs i).map .inr)) ∈ M := by
  classical
  induction q generalizing p with
  | nil => simpa using remove_pairs a z xs M heven hM p hp
  | cons f q ih =>
    obtain ⟨hf, hq⟩ := List.forall_mem_cons.mp hc
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hf
    have he (s : Entry A F) :
        test a (.inl f) s = ∑ j, c j * test a (.inl (pole a (z j))) s := by
      cases s with
      | inl _ => simp [test]
      | inr i =>
        simpa [test, Finset.sum_apply] using congrArg Neg.neg (congrFun hc.symm i)
    have hj (j : Fin n) : (p ++ [j]).length + q.length ≤ d := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hp ⊢
      omega
    convert M.sum_mem (fun j (_ : j ∈ univ) => M.smul_mem (c j) (ih hq _ (hj j))) using 1
    funext i
    simpa [Finset.sum_apply] using wick_linear (test_skew a) he
      (p.map (fun j => .inl (pole a (z j)))) (q.map .inl ++ (xs i).map .inr)

private def delta [DecidableEq A] (i j : A) : F := if i = j then -1 else 0

private def dualRow [DecidableEq A] (i : A) : Entry A F := .inl (delta i)

private theorem detect_self [DecidableEq A] (a : A → F × ℕ) (s : List A) (hs : s.Nodup) :
    wick (test a) (s.map dualRow ++ s.reverse.map .inr) = 1 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.nodup_cons] at hs
    rw [List.map_cons, List.cons_append, List.reverse_cons, List.map_append, ← List.append_assoc,
      List.map_singleton, wick_last, ih hs.2, mul_one]
    · simp [test, dualRow, delta]
    · simp only [List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
      refine ⟨fun _ _ => rfl, fun b hb => ?_⟩
      have h : x ≠ b := fun e => hs.1 (e ▸ hb)
      simp [test, dualRow, delta, h]

private theorem detect_other [DecidableEq A] (a : A → F × ℕ) (s t : List A) (h : ¬s ⊆ t) :
    wick (test a) (s.reverse.map dualRow ++ t.map .inr) = 0 := by
  obtain ⟨x, hx, hy⟩ : ∃ x, x ∈ s ∧ x ∉ t := by simpa [List.subset_def, not_forall] using h
  obtain ⟨p, q, he⟩ := List.append_of_mem (List.mem_reverse.mpr hx)
  rw [he, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  apply wick_unpaired (test_skew a)
  simp only [List.forall_mem_append, List.forall_mem_map]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun b hb => ?_⟩
  have hn : x ≠ b := fun e => hy (e ▸ hb)
  simp [test, dualRow, delta, hn]

private theorem probe_span [Fintype I]
    (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (hc : Submodule.span F (Set.range (fun j => pole a (z j))) = ⊤)
    (heven : ∀ i, (xs i).length % 2 = 0) (hw : ∀ i, (xs i).length ≤ d)
    (hn : ∀ i, (xs i).Nodup) (hinj : ∀ i j, (xs i).Perm (xs j) → i = j) :
    Submodule.span F (Set.range (fun (w : Probe n d) i => probeEval a z w (xs i))) = ⊤ := by
  classical
  apply span_of_separates
  intro c h
  by_contra hne
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    contrapose! hne
    funext i
    have : i ∉ s := by rw [hne]; simp
    simpa [s] using this
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => (xs j).length) hs
  let L : (I → F) →ₗ[F] F :=
    { toFun := fun x => ∑ j, c j * x j
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  have hM (w : Probe n d) : (fun j => probeEval a z w (xs j)) ∈ L.ker := h w
  have h' := covectors_mem a z xs L.ker heven hM ((xs i).reverse.map delta)
    (by rw [hc]; simp) []
    (by simpa using hw i)
  simp only [List.map_nil, List.nil_append, List.map_map, Function.comp_def] at h'
  change (∑ j, c j * wick (test a) ((xs i).reverse.map dualRow ++ (xs j).map .inr)) = 0 at h'
  have he : wick (test a) ((xs i).reverse.map dualRow ++ (xs i).map .inr) = 1 := by
    simpa using detect_self a (xs i).reverse (List.nodup_reverse.mpr (hn i))
  rw [Fintype.sum_eq_single i, he, mul_one] at h'
  · exact (mem_filter.mp hi).2 h'
  · intro j hj
    by_cases hz : c j = 0
    · simp [hz]
    · have hnsub : ¬ xs i ⊆ xs j := fun sub =>
        hj (hinj i j (((hn i).subperm sub).perm_of_length_le
          (hmax j (mem_filter.mpr ⟨mem_univ _, hz⟩)))).symm
      rw [detect_other a _ _ hnsub, mul_zero]

theorem auxiliary_marks [Fintype A] [Fintype I] (a : A ↪ F × ℕ) (z : Fin n ↪ F) (q : ℕ)
    (ha : ∀ i, (a i).2 < q) (hz : ∀ j i, z j ≠ (a i).1)
    (hcard : (1 + Fintype.card A) * q < n)
    (xs : I → List A) (hw : ∀ i, (xs i).length ≤ d)
    (hn : ∀ i, (xs i).Nodup) (hinj : ∀ i j, (xs i).Perm (xs j) → i = j)
    (v : I → F) (hv : ∀ i, (xs i).length % 2 = 1 → v i = 0) :
    ∃ c : Probe n d →₀ F, ∀ i, ∑ w ∈ c.support, c w * probeEval a z w (xs i) = v i := by
  classical
  let E := {i : I // (xs i).length % 2 = 0}
  have hc : Submodule.span F (Set.range (fun j => pole a (z j))) = ⊤ :=
    cauchy_span a z q ha hz (by simpa using hcard)
  let T (w : Probe n d) (j : E) := probeEval a z w (xs j.val)
  have h : (fun j : E => v j.val) ∈ (Finsupp.linearCombination F T).range := by
    rw [Finsupp.range_linearCombination, probe_span a z (fun j : E => xs j.val) hc
      (fun j => j.property) (fun j => hw j.val) (fun j => hn j.val)
      (fun i j he => Subtype.ext (hinj i.val j.val he))]
    trivial
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun i => ?_⟩
  by_cases hi : (xs i).length % 2 = 0
  · simpa [T, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using
      congrFun hc ⟨i, hi⟩
  · rw [hv i (by omega)]
    apply sum_eq_zero
    intro w _
    have he : probeEval a z w (xs i) = 0 := by
      apply wick_odd
      simp only [List.length_append, List.length_map]
      have := w.property.2.2
      omega
    rw [he, mul_zero]

theorem weighted_probe [DecidableEq A] (a : A → F × ℕ) (z : Fin n → F) (w : A → ℝ)
    (hw : ∀ i, 0 < w i) (xs : List A) (hn : xs.Nodup) (hl : xs.length ≤ d)
    (he : xs.length % 2 = 0) (row : A → A → F)
    (hr : ∀ i j, w j ≤ w i → -row i j = if i = j then 1 else 0)
    (hc : ∀ i ∈ xs, ∃ c : Fin n → F, ∀ j, ∑ k, c k * (z k - (a j).1)⁻¹ ^ ((a j).2 + 1) = row i j) :
    ∃ c : Probe n d →₀ F, ∀ ys : List A, (xs.Perm ys → xs = ys) →
      (ys.map w).sum ≤ (xs.map w).sum →
      ∑ p ∈ c.support, c p * probeEval a z p ys = if xs = ys then 1 else 0 := by
  classical
  let E := {s : List A // s.length % 2 = 0}
  let T (p : Probe n d) (ys : E) := probeEval a z p ys.val
  let M := (Finsupp.linearCombination F T).range
  have hM (p : Probe n d) : T p ∈ M := by
    refine ⟨Finsupp.single p 1, ?_⟩
    simp
  have mem : ∀ f ∈ xs.reverse.map row, f ∈ Submodule.span F (Set.range (fun j => pole a (z j))) := by
    simp only [List.forall_mem_map, List.mem_reverse]
    intro i hi
    obtain ⟨c, he⟩ := hc i hi
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, funext fun j => ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pole] using he j
  obtain ⟨c, h⟩ := covectors_mem a z (fun y : E => y.val) M (fun y => y.property)
    hM (xs.reverse.map row) mem [] (by simpa using hl)
  refine ⟨c, fun ys hp hs => ?_⟩
  by_cases hy : ys.length % 2 = 0
  · have piv := wick_pivot (test a) (fun i => .inl (row i)) .inr w (fun _ => True)
      (fun i _ => hw i) (fun _ _ => rfl) (fun i j _ _ => hr i j)
      xs ys (by simp) (by simp) hn hp hs
    rw [← piv]
    simpa [T, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Function.comp_def]
      using congrFun h ⟨ys, hy⟩
  · have ne : xs ≠ ys := fun e => hy (e ▸ he)
    rw [ite_eq_right ne]
    refine sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_
    apply wick_odd
    simp only [List.length_append, List.length_map]
    have := p.property.2.2
    omega

universe u

theorem probe_extension {F : Type u} [Field F] [Fintype A] (a : A ↪ F × ℕ) (q n : ℕ)
    (ha : ∀ i, (a i).2 < q) (hcard : (1 + Fintype.card A) * q < n) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : Module.Finite F K)
      (z : Fin n ↪ K),
      (∀ j i, z j ≠ algebraMap F K (a i).1) ∧
      ∀ (I : Type*) (_ : Fintype I) (xs : I → List A) (d : ℕ),
        (∀ i, (xs i).length ≤ d) → (∀ i, (xs i).Nodup) →
        (∀ i j, (xs i).Perm (xs j) → i = j) → ∀ (v : I → K),
        (∀ i, (xs i).length % 2 = 1 → v i = 0) →
        ∃ c : Probe n d →₀ K, ∀ i, ∑ w ∈ c.support,
          c w * probeEval (fun j => (algebraMap F K (a j).1, (a j).2)) z w (xs i) = v i := by
  classical
  let poles : Set (AlgebraicClosure F) := Set.range (fun i => algebraMap F _ (a i).1)
  have h : polesᶜ.Infinite := (Set.finite_range _).infinite_compl
  let y : Fin n ↪ ↥polesᶜ := Fin.valEmbedding.trans (Set.Infinite.natEmbedding _ h)
  let t := Set.range (fun j => (y j).val)
  let K := IntermediateField.adjoin F t
  have : Finite t := Set.finite_coe_iff.mpr (Set.finite_range _)
  have hK : Module.Finite F K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let z : Fin n ↪ K :=
    ⟨fun j => ⟨(y j).val, IntermediateField.subset_adjoin F t ⟨j, rfl⟩⟩,
      fun _ _ e => y.injective (Subtype.ext (congrArg (fun x : K => x.val) e))⟩
  have hz (j i) : z j ≠ algebraMap F K (a i).1 :=
    fun e => (y j).property ⟨i, (congrArg (fun x : K => x.val) e).symm⟩
  refine ⟨K, inferInstance, inferInstance, hK, z, hz, ?_⟩
  intro I _ xs d hw hn hinj v hv
  let k : F ↪ K := ⟨algebraMap F K, (algebraMap F K).injective⟩
  exact auxiliary_marks (a.trans (k.prodMap (.refl ℕ))) z q ha hz hcard xs hw hn hinj v hv

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

def Crossing (K : Type*) [Field K] (a b p q : ℕ) : Prop :=
  ∃ (A B : Fin a → Fin b → Fin p → K) (C D : Fin a → Fin b → Fin q → K),
    ∀ i i' j j', (if i = i' ∧ j = j' then 1 else 0) =
      (∑ z, A i j z * B i' j' z) + (∑ z, C i j' z * D i' j z)

def ShiftedCrossing (K : Type*) [Field K] : Prop :=
  ∀ t u α β : ℝ, 0 < t → 0 < u → 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
    ∀ N : ℝ, ∃ (n : ℝ) (a b p q : ℕ),
      N ≤ n ∧ 0 < p ∧ 0 < q ∧ Real.exp (t * n) ≤ a ∧ Real.exp (u * n) ≤ b ∧
      (p : ℝ) ≤ Real.exp (α * n) ∧ (q : ℝ) ≤ Real.exp (β * n) ∧ Crossing K a b p q

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {A F R : Type*} [CommRing R] [Field F] [Algebra F R] {r : ℕ}

open Classical in
noncomputable def clusterKernel (u : R) (N : ℕ) (center offset : A → F)
    (x y : A × Mode r) : R :=
  let Δ := center y.1 - center x.1
  let δ := offset y.1 - offset x.1
  coeff x.2 y.2 (if Δ = 0 then algebraMap F R δ⁻¹
    else u ^ 2 * shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {r : ℕ}

def translate (x : Site F r) (y : Mode r) : F :=
  if x.2.1 = y.1 then y.2.choose x.2.2 * x.1 ^ (y.2 - x.2.2) else 0

def blockPair : Site F r ⊕ Mode r → Site F r ⊕ Mode r → F
  | .inl x, .inl y => fieldKernel x y
  | .inl x, .inr y => translate x y
  | .inr x, .inl y => -translate y x
  | .inr _, .inr _ => 0

def blockCoeff (xs : List (Site F r)) (b : Wedge r) : F :=
  wick blockPair (xs.map Sum.inl ++ b.val.reverse.map Sum.inr)

namespace Cluster

inductive Leg (F : Type*) (r : ℕ) where
  | moving (c : F) (x : Site F r)
  | fused (x : Site F r)
  | test (center : F) (x : Mode r)

def weight (u : R) (x : Mode r) : R := u ^ (2 * x.2 + 1)

def sep (u : R) (N : ℕ) (c d a b : F) : R :=
  shifted u (algebraMap F R (d - c)⁻¹) (algebraMap F R (a - b)) N

open Classical in
def dualCoeff (x : Site F r) (c : F) (y : Mode r) : R :=
  if x.1 = c then (if x.2 = y then 1 else 0)
  else algebraMap F R (translate (x.1 - c, x.2) y)

open Classical in
def movingDual (u : R) (N : ℕ) (c : F) (x : Site F r) (d : F) (y : Mode r) : R :=
  if c = d then weight u y * algebraMap F R (translate x y)
  else ∑ f ∈ Finset.range N,
    (u ^ (2 * f + 1) * (f.choose x.2.2 : R) * algebraMap F R x.1 ^ (f - x.2.2)) *
      dualCoeff (c, x.2.1, f) d y

open Classical in
def pair (u : R) (N : ℕ) : Leg F r → Leg F r → R
  | .moving c x, .moving d y =>
      if c = d then algebraMap F R (fieldKernel x y) else
      weight u x.2 * weight u y.2 * coeff x.2 y.2 (sep u N c d x.1 y.1)
  | .moving c x, .fused y => weight u x.2 * coeff x.2 y.2 (sep u N c y.1 x.1 0)
  | .fused x, .moving d y => weight u y.2 * coeff x.2 y.2 (sep u N x.1 d 0 y.1)
  | .fused x, .fused y => algebraMap F R (fieldKernel x y)
  | .moving c x, .test d y => movingDual u N c x d y
  | .test d x, .moving c y => -movingDual u N c y d x
  | .fused x, .test d y => dualCoeff x d y
  | .test d x, .fused y => -dualCoeff y d x
  | .test _ _, .test _ _ => 0

variable (u : R) (N : ℕ)

private theorem sep_skew (c d a b : F) : sep u N d c b a = -sep u N c d a b := by
  unfold sep shifted
  rw [← neg_sub d c, ← neg_sub a b, inv_neg, map_neg, map_neg]
  simp only [neg_mul, mul_neg, neg_neg]

theorem pair_skew (x y : Leg F r) : pair u N y x = -pair u N x y := by
  classical
  rcases x with ⟨c, x⟩|x|⟨_, x⟩ <;> rcases y with ⟨d, y⟩|y|⟨_, y⟩ <;> simp only [pair, neg_neg, neg_zero]
  · by_cases h : c = d
    · simp only [ite_eq_left h, ite_eq_left h.symm, fieldKernel_skew x y, map_neg]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sep_skew u N c d, coeff_skew, mul_neg, mul_comm (weight u y.2)]
  · rw [sep_skew u N c y.1, coeff_skew, mul_neg]
  · rw [sep_skew u N x.1 d, coeff_skew, mul_neg]
  · rw [fieldKernel_skew x y, map_neg]

theorem pair_self (x : Leg F r) : pair u N x x = 0 := by
  cases x <;> simp [pair, fieldKernel_self]

private theorem field_map (x y : Site F r) :
    algebraMap F R (fieldKernel x y) = coeff x.2 y.2 (algebraMap F R (y.1 - x.1)⁻¹) := by
  unfold fieldKernel coeff
  split_ifs <;> simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_zero]

theorem pair_moving (c d : F) (x y : Site F r) :
    pair u N (.moving c x) (.moving d y) =
      clusterKernel u N Prod.fst Prod.snd ((c, x.1), x.2) ((d, y.1), y.2) := by
  classical
  simp only [pair, clusterKernel, sub_eq_zero, neg_sub]
  by_cases h : c = d
  · simp only [ite_eq_left h, ite_eq_left h.symm, field_map]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    unfold weight coeff sep
    split_ifs
    · rw [mul_pow, ← pow_mul, ← pow_add]
      have he : 2 * x.2.2 + 1 + (2 * y.2.2 + 1) = 2 * (x.2.2 + y.2.2 + 1) := by omega
      rw [he]
      ring
    · simp

variable (c : F)

def belongs : Leg F r → Prop
  | .moving d _ => c = d
  | _ => False

open Classical in
private def exposed (x y : Leg F r) :=
  if belongs c x ∧ belongs c y then 0 else pair u N x y

private theorem exposed_skew (x y : Leg F r) :
    exposed u N c y x = -exposed u N c x y := by
  by_cases h : belongs c x ∧ belongs c y
  · simp [exposed, h]
  · have ht : ¬ (belongs c y ∧ belongs c x) := fun hy => h hy.symm
    simp only [exposed, h, ht, ↓reduceIte, pair_skew u N x y]

private theorem exposed_self (x : Leg F r) : exposed u N c x x = 0 := by
  simp [exposed, pair_self]

private theorem translate_row (hu : u ^ N = 0) (x : Site F r) (y : Leg F r) :
    exposed u N c (.moving c x) y = ∑ f ∈ Finset.range N,
      (u ^ (2 * f + 1) * (f.choose x.2.2 : R) * algebraMap F R x.1 ^ (f - x.2.2)) *
        exposed u N c (.fused (c, x.2.1, f)) y := by
  classical
  cases y with
  | test d y =>
    by_cases hd : c = d
    swap
    · simp only [exposed, belongs, and_false, ↓reduceIte, pair, movingDual, ite_eq_right hd]
    subst d
    obtain ⟨i, b⟩ := y
    simp only [exposed, belongs, and_false, ↓reduceIte, pair, movingDual, dualCoeff, translate, weight, Prod.mk.injEq]
    by_cases hi : x.2.1 = i
    · simp only [hi, ↓reduceIte, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_range, map_mul, map_pow, map_natCast]
      split_ifs with hb
      · exact (mul_assoc _ _ _).symm
      · rw [pow_eq_zero_of_le (by omega : N ≤ 2 * b + 1) hu, zero_mul]
    · simp [hi]
  | fused y =>
    simp only [exposed, belongs, and_false, ↓reduceIte, pair, field_map, sep, sub_zero, weight]
    exact coeff_shifted _ _ _ _ hu _ _
  | moving d y =>
    simp only [exposed, belongs, true_and, false_and, ↓reduceIte, pair]
    by_cases h : c = d
    · subst d
      simp [sep, shifted, coeff]
    · simp only [ite_eq_right h]
      have sep_eq : sep u N c d x.1 y.1 =
          shifted u (sep u N c d 0 y.1) (algebraMap F R x.1) N := by
        unfold sep
        rw [shifted_add _ _ _ _ _ hu, ← map_add, zero_sub, neg_add_eq_sub]
      rw [sep_eq, mul_comm (weight u x.2), mul_assoc, weight, weight,
        coeff_shifted _ _ _ _ hu, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private theorem weight_prod (xs : List (Mode r)) :
    (xs.map (weight u)).prod = u ^ energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, weight, ← pow_add]
    rfl

private theorem probe (xs : List (Site F r)) (b : Wedge r) :
    wick (pair u N) (xs.map (Leg.moving c) ++ b.val.reverse.map (Leg.test c)) =
      u ^ energy b.val * algebraMap F R (blockCoeff xs b) := by
  let label : Site F r ⊕ Mode r → Leg F r := Sum.elim (Leg.moving c) (Leg.test c)
  let s : Site F r ⊕ Mode r → R := Sum.elim (fun _ => 1) (weight u)
  have e (x y : Site F r ⊕ Mode r) :
      pair u N (label x) (label y) = s x * s y * algebraMap F R (blockPair x y) := by
    cases x <;> cases y <;> simp [label, pair, movingDual, s, blockPair]
  let z := xs.map Sum.inl ++ b.val.reverse.map Sum.inr
  have he : z.map label = xs.map (Leg.moving c) ++ b.val.reverse.map (Leg.test c) := by
    simp [z, label, Function.comp_def]
  rw [← he, wick_map]
  simp only [e, wick_scale_rows, ← wick_hom]
  congr 1
  simpa [z, s, Function.comp_def] using weight_prod u b.val

private theorem center_probe (a b : Wedge r) :
    wick (pair u N) (a.val.map (fun i => .fused (c, i)) ++ b.val.reverse.map (Leg.test c)) =
      if a.val = b.val then 1 else 0 := by
  apply wick_dual (pair_skew u N)
  · intro x y
    simp [pair, fieldKernel, coeff]
  · intro x y; rfl
  · intro x y; simp only [pair, dualCoeff, ↓reduceIte]

private theorem factor (hu : u ^ N = 0) (xs : List (Site F r)) :
    ∃ v : Wedge r →₀ R,
      ∀ ys : List (Leg F r), (∀ y ∈ ys, ¬ belongs c y) →
      wick (pair u N) (xs.map (Leg.moving c) ++ ys) =
        ∑ b ∈ v.support, v b * wick (pair u N) (b.val.map (fun i => .fused (c, i)) ++ ys) := by
  let internal (x y : Leg F r) := pair u N x y - exposed u N c x y
  obtain ⟨v, hv⟩ := wick_factor internal (exposed_skew u N c) (exposed_self u N c)
    (fun i => .fused (c, i)) (xs.map (Leg.moving c)) (by
      simp only [List.forall_mem_map]
      intro x _
      exact ⟨Finset.range N, _, _, translate_row u N c hu x⟩)
  refine ⟨v, fun ys hy => ?_⟩
  have h := hv ys (fun x y h => by simp [internal, exposed, hy y h])
  have e (b : Wedge r) :
      wick (exposed u N c) (b.val.map (fun i => .fused (c, i)) ++ ys) =
        wick (pair u N) (b.val.map (fun i => .fused (c, i)) ++ ys) := by
    apply wick_eq_on
    have hm : ∀ z ∈ b.val.map (fun i => Leg.fused (c, i)) ++ ys, ¬ belongs c z := by
      simp only [List.forall_mem_append, List.forall_mem_map]
      exact ⟨fun _ _ => not_false, hy⟩
    exact fun x hx y _ => by simp [exposed, hm x hx]
  simpa only [internal, sub_add_cancel, e] using h

private theorem block_front (hu : u ^ N = 0) (xs : List (Site F r))
    (ys : List (Leg F r)) (hy : ∀ y ∈ ys, ¬ belongs c y) :
    wick (pair u N) (xs.map (Leg.moving c) ++ ys) =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (blockCoeff xs b.val) *
        wick (pair u N) (b.val.val.map (fun i => .fused (c, i)) ++ ys) := by
  classical
  obtain ⟨v, hv⟩ := factor u N c hu xs
  have val (b : Wedge r) : v b = u ^ energy b.val * algebraMap F R (blockCoeff xs b) := by
    have h := hv (b.val.reverse.map (Leg.test c)) (by simp only [List.forall_mem_map, belongs, not_false_eq_true, implies_true])
    simp only [probe, center_probe] at h
    have eq (z : Wedge r) : z.val = b.val ↔ z = b := Subtype.ext_iff.symm
    simp only [eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h
    by_cases hb : b ∈ v.support <;> simpa [hb, Finsupp.notMem_support_iff.mp] using h.symm
  have sub : v.support ⊆ Finset.univ.image (fun b : LevelLE r N => b.val) := by
    intro b hb
    have he : energy b.val ≤ N := by
      by_contra hn
      rw [Finsupp.mem_support_iff, val, pow_eq_zero_of_le (by omega : N ≤ energy b.val) hu,
        zero_mul] at hb
      exact hb rfl
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨b, he⟩ : LevelLE r N))
  rw [hv ys hy, Finset.sum_subset sub (fun b _ hb => by rw [Finsupp.notMem_support_iff.mp hb, zero_mul]),
    Finset.sum_image Subtype.val_injective.injOn]
  simp only [val]

theorem blockCoeff_parity (xs : List (Site F r)) (b : Wedge r)
    (h : blockCoeff xs b ≠ 0) : xs.length % 2 = b.val.length % 2 := by
  by_contra hn
  apply h
  apply wick_odd
  simp only [List.length_append, List.length_map, List.length_reverse]
  omega

theorem block (hu : u ^ N = 0) (xs : List (Site F r)) (pre post : List (Leg F r))
    (hpre : ∀ y ∈ pre, ¬ belongs c y) (hpost : ∀ y ∈ post, ¬ belongs c y) :
    wick (pair u N) (pre ++ xs.map (Leg.moving c) ++ post) =
      ∑ b : LevelLE r N, u ^ energy b.val.val * algebraMap F R (blockCoeff xs b.val) *
        wick (pair u N) (pre ++ b.val.val.map (fun i => .fused (c, i)) ++ post) := by
  classical
  have move (s : List (Leg F r)) :
      wick (pair u N) (pre ++ s ++ post) =
        (-1 : R) ^ (s.length * pre.length) * wick (pair u N) (s ++ (pre ++ post)) := by
    simpa only [List.nil_append, List.append_assoc, Nat.mul_comm] using
      wick_swap_blocks (pair_skew u N) [] pre s post
  rw [move, block_front u N c hu xs _ (List.forall_mem_append.mpr ⟨hpre, hpost⟩), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : blockCoeff xs b.val = 0
  · simp [hb]
  · have sign : (-1 : R) ^ xs.length = (-1 : R) ^ b.val.val.length := by
      rw [neg_one_pow_eq_pow_mod_two xs.length, blockCoeff_parity xs b.val hb,
        ← neg_one_pow_eq_pow_mod_two]
    rw [move]
    simp only [List.length_map, pow_mul, sign]
    exact mul_left_comm _ _ _

end Cluster
end OAI.LinearAlgebra.MatrixExponent.Sphere
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable (R : Type*) [CommRing R]

def width (e g : ℕ) : ℝ := (Real.sqrt e + Real.sqrt g) ^ 2 + (Real.sqrt e + Real.sqrt g)

namespace Width

variable (w : Bool → ℝ)

private abbrev Label := Slot ⊕ Mark 1

private def K : Label → Label → R
  | .inl _, .inl _ => 0
  | .inl x, .inr y => test R (start w x) (order w x) y
  | .inr x, .inl y => -test R (start w y) (order w y) x
  | .inr x, .inr y => pairing R x y

private theorem skew (x y : Label) : K R w y x = -K R w x y := by
  cases x <;> cases y <;> simp only [K, neg_zero, neg_neg]
  exact pairing_skew R _ _

private theorem diag (x : Label) : K R w x x = 0 := by
  cases x <;> simp [K, pairing_self]

private def source (i : Mode 1) : Label := .inr (.origin, i)

private def dest (i : Slot) : Label := .inr (mark i)

private theorem evaluate (c a b : Wedge 1) :
    wick (K R w) (c.val.map source ++ (slots a b).map dest) =
      fusion R c.val a.val b.val := by
  have he : c.val.map source ++ (slots a b).map dest =
      (marks .origin c.val ++ marks .middle a.val ++ marks .infinity b.val.reverse).map Sum.inr := by
    simp [slots, source, dest, mark, marks, Function.comp_def]
  rw [he, wick_map]
  rfl

private theorem tests (xs : List Slot) :
    ∃ v : Wedge 1 →₀ R, (∀ y ∈ v.support, energy y.val ≤ (xs.map (cost w)).sum ∧
      y.val.length = xs.length) ∧
      ∀ a b : Wedge 1,
        Finsupp.linearCombination R (fun t => fusion R t.val a.val b.val) v =
          wick (K R w) (xs.map Sum.inl ++ (slots a b).map dest) := by
  obtain ⟨v, hv, he⟩ := substitute_modes (skew R w) (diag R w) Sum.inl source (cost w) (by
    intro x
    refine ⟨Finset.range (order w x + 1), fun i => (-1) ^ i * (order w x).choose i,
      fun i => (0, start w x + i), ?_, ?_⟩
    · simp only [Finset.mem_range, cost]
      omega
    · rintro (y | y)
      · simp [K, source, test_origin]
      · rfl) xs []
  refine ⟨v, fun y hy => ?_, fun a b => ?_⟩
  · simpa [energy] using hv y hy
  · simpa only [List.nil_append, List.map_nil, evaluate] using
      (he [] ((slots a b).map dest)).symm

end Width

open Width Classical

theorem fusion_width_length (a b : Wedge 1) :
    ∃ v : Wedge 1 →₀ R,
      (∀ t ∈ v.support, (energy t.val : ℝ) ≤ width (energy a.val) (energy b.val) ∧
        t.val.length = a.val.length + b.val.length) ∧
      ∀ a' b' : Wedge 1, energy a'.val = energy a.val → energy b'.val = energy b.val →
        Finsupp.linearCombination R (fun t => fusion R t.val a'.val b'.val) v =
          if a = a' ∧ b = b' then 1 else 0 := by
  let w (s : Bool) := if s then Real.sqrt (energy b.val) else Real.sqrt (energy a.val)
  obtain ⟨v, hv, he⟩ := tests R w (Width.slots a b).reverse
  refine ⟨v, ?_, ?_⟩
  · intro t ht
    obtain ⟨h, hlen⟩ := hv t ht
    rw [List.map_reverse, List.sum_reverse] at h
    exact ⟨(Nat.cast_le.mpr h).trans (slots_cost w a b rfl rfl), by simpa [Width.slots, Nat.add_comm] using hlen⟩
  · intro a' b' ha hb
    have wa : w false = Real.sqrt (energy a'.val) := by rw [ha]; rfl
    have wb : w true = Real.sqrt (energy b'.val) := by rw [hb]; rfl
    have hp (h : (Width.slots a b).Perm (Width.slots a' b')) := slots_inj h
    have hc : Width.slots a b = Width.slots a' b' ↔ a = a' ∧ b = b' :=
      ⟨fun h => hp (by rw [h]), fun ⟨h, i⟩ => by rw [h, i]⟩
    rw [he]
    have h := wick_pivot (K R w) Sum.inl dest (Width.weight w) (fun x => 0 < w x.1)
      (fun _ hx => weight_pos w hx) (fun _ _ => rfl) (test_pivot R w)
      (Width.slots a b) (Width.slots a' b') (slots_valid w a b rfl rfl) (slots_valid w a' b' wa wb)
      (slots_nodup a b) (fun h => hc.mpr (hp h))
      (by rw [slots_weight w a b rfl rfl, slots_weight w a' b' wa wb])
    simpa only [hc] using h

theorem fusion_width (a b : Wedge 1) :
    ∃ v : Wedge 1 →₀ R,
      (∀ t ∈ v.support, (energy t.val : ℝ) ≤ width (energy a.val) (energy b.val)) ∧
      ∀ a' b' : Wedge 1, energy a'.val = energy a.val → energy b'.val = energy b.val →
        Finsupp.linearCombination R (fun t => fusion R t.val a'.val b'.val) v =
          if a = a' ∧ b = b' then 1 else 0 := by
  obtain ⟨v, hv, he⟩ := fusion_width_length R a b
  exact ⟨v, fun t ht => (hv t ht).1, he⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere
end
end

section

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Polynomial
open scoped Classical

variable {F B : Type*} [Field F]

def jetAt (N : ℕ) (d : Option F) (i : ℕ) : F[X] →ₗ[F] F :=
  match d with
  | none => lcoeff F (N - i)
  | some s => (lcoeff F i).comp (taylor (-s))

private def firstOrder (N : ℕ) (P : F[X]) : Option F → ℕ
  | none => N - P.natDegree
  | some s => P.rootMultiplicity (-s)

private theorem jet_first (P : F[X]) {N : ℕ} (hP : P ≠ 0) (hN : P.natDegree ≤ N)
    (d : Option F) : jetAt N d (firstOrder N P d) P ≠ 0 := by
  cases d with
  | none =>
    change P.coeff (N - (N - P.natDegree)) ≠ 0
    rw [Nat.sub_sub_self hN, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  | some s =>
    change ((taylor (-s)) P).coeff (P.rootMultiplicity (-s)) ≠ 0
    rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply, coeff_natTrailingDegree_ne_zero]
    simpa using hP

private theorem sum_first (P : F[X]) {N : ℕ} (hN : P.natDegree ≤ N)
    (D : Finset (Option F)) : ∑ d ∈ D, firstOrder N P d ≤ N := by
  have hs : D ⊆ insertNone (eraseNone D) := by
    intro d hd
    cases d <;> simp [hd]
  let S := (eraseNone D).image Neg.neg
  have h : ∑ z ∈ S, P.roots.count z ≤ P.natDegree := calc
    _ ≤ ∑ z ∈ S ∪ P.roots.toFinset, P.roots.count z := sum_le_sum_of_subset subset_union_left
    _ = P.roots.card := Multiset.sum_count_eq_card (fun _ hz => mem_union_right _ (Multiset.mem_toFinset.mpr hz))
    _ ≤ _ := card_roots' _
  rw [show S = _ from rfl, sum_image neg_injective.injOn] at h
  simp_rw [count_roots] at h
  apply le_trans (sum_le_sum_of_subset hs)
  rw [sum_insertNone]
  change N - P.natDegree + (∑ z ∈ eraseNone D, P.rootMultiplicity (-z)) ≤ N
  omega

variable [Fintype B]

private theorem scalarize (f : (B → F) →ₗ[F] F) (P : B → F[X]) {N : ℕ}
    (hn : ∀ b, (P b).natDegree ≤ N) :
    ∃ Q : F[X], Q.natDegree ≤ N ∧ ∀ g : F[X] →ₗ[F] F, g Q = f (fun b => g (P b)) := by
  let c (b : B) := f (Pi.single b 1)
  refine ⟨∑ b, c b • P b, ?_, fun g => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    exact (natDegree_smul_le _ _).trans (hn b)
  rw [map_sum, ← univ_sum_single (fun b => g (P b)), map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul]
  dsimp only [c]
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem select_fusions {T : Option F → Type*} [∀ d, Nonempty (T d)] (D : Finset (Option F)) (P : B → F[X]) (N : ℕ)
    (term : ∀ d, T d → B → F) (cost : ∀ d, T d → ℕ)
    (hn : ∀ b, (P b).natDegree ≤ N)
    (hjet : ∀ d ∈ D, ∀ i ≤ N, (fun b => jetAt N d i (P b)) ∈
      Submodule.span F {v | ∃ t : T d, cost d t ≤ 2 * i ∧ term d t = v})
    (W : Submodule F (B → F)) (s : F) (he : (fun b => (P b).eval s) ∉ W) :
    ∃ t : ∀ d, T d, (∀ d ∈ D, term d (t d) ∉ W) ∧
      ∑ d ∈ D, cost d (t d) ≤ 2 * N := by
  have h := mt (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp he
  push Not at h
  obtain ⟨f, hf, hval⟩ := h
  obtain ⟨Q, hN, hQ⟩ := scalarize f P hn
  have hne : Q ≠ 0 := by
    intro hz
    apply hval
    simpa [hz] using (hQ (leval s)).symm
  have hsum := sum_first Q hN D
  have ex (d : Option F) (hd : d ∈ D) :
      ∃ t, cost d t ≤ 2 * firstOrder N Q d ∧ term d t ∉ W := by
    have hm : firstOrder N Q d ≤ N :=
      (single_le_sum (fun _ _ => Nat.zero_le _) hd).trans hsum
    by_contra! hall
    have hw : (fun b => jetAt N d (firstOrder N Q d) (P b)) ∈ W := by
      apply (Submodule.span_le.mpr ?_) (hjet d hd _ hm)
      rintro _ ⟨t, ht, rfl⟩
      exact hall t ht
    apply jet_first Q hne hN d
    rw [hQ]
    exact (Submodule.mem_dualAnnihilator f).mp hf _ hw
  choose! t ht ht' using ex
  refine ⟨t, ht', (sum_le_sum ht).trans ?_⟩
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ hsum

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset

variable {Y : Type*} [MetricSpace Y]

theorem secant_comparison {E : Type*} (C : Comparison Y) (S : Finset E)
    (x : E → Y) (o z : Y) (b : ℝ)
    (h : ∀ m : Y, (∑ i ∈ S, dist o (x i) ^ 2) ≤
      b * dist o m + ∑ i ∈ S, dist o (x i) * dist m (x i)) :
    (∑ i ∈ S, dist o (x i) ^ 2) + S.card * dist o z ^ 2 ≤
      (∑ i ∈ S, dist (x i) z ^ 2) + 2 * b * dist o z := by
  let B := (S.card : ℝ) * dist o z ^ 2
  have hB : 0 ≤ B := by positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := min 1 (ε / (1 + B))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have he : t * B ≤ ε := calc
    _ ≤ t * (1 + B) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨m, hm, hcmp⟩ := C o z t ht.le (min_le_left _ _)
  have hl := h m
  rw [hm] at hl
  have hu : ∑ i ∈ S, 2 * (dist o (x i) * dist m (x i)) ≤
      ∑ i ∈ S, ((2 - t) * dist o (x i) ^ 2 + t * dist (x i) z ^ 2 -
        t * (1 - t) * dist o z ^ 2) := by
    apply sum_le_sum
    intro i _
    rw [dist_comm (x i) z]
    nlinarith only [hcmp (x i), sq_nonneg (dist o (x i) - dist m (x i))]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hu
  have hh : (∑ i ∈ S, dist o (x i) ^ 2) + B ≤
      (∑ i ∈ S, dist (x i) z ^ 2) + 2 * b * dist o z + t * B := by
    refine le_of_mul_le_mul_left ?_ ht
    dsimp [B]
    linarith only [hu, hl]
  exact hh.trans (add_le_add_right he _)

variable {A L E : Type*} [Fintype L] [Fintype E] [DecidableEq L]

theorem incidence_of_widths (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) (b : L → ℝ) {s : ℕ} (hs : 0 < s)
    (hc : ∀ k, #{i | l i = k} = s)
    (transport : ∀ k m, (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      b k * dist o m + ∑ i with l i = k, dist o (x (p i)) * dist m (x (p i)))
    {t : ℝ} (ht : 0 ≤ t)
    (budget : t ^ 2 * ∑ k, b k ^ 2 ≤ (s : ℝ) * ∑ i, dist o (x (p i)) ^ 2) :
    (t - 1) * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      t * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have step (k : L) :
      (s : ℝ) * ((t - 1) *
        ∑ i with l i = k, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) +
        s * (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      s * (t * ∑ i with l i = k, dist (x (p i)) (y (l i)) ^ 2) + t ^ 2 * b k ^ 2 := by
    have eqn (f : E → L → ℝ) :
        ∑ i with l i = k, f i (l i) = ∑ i with l i = k, f i k :=
      sum_congr rfl (fun i hi => congrArg (f i) (mem_filter.mp hi).2)
    rw [eqn (fun i v => dist o (x (p i)) ^ 2 + dist o (y v) ^ 2),
      eqn (fun i v => dist (x (p i)) (y v) ^ 2), sum_add_distrib, sum_const, hc, nsmul_eq_mul]
    have h := secant_comparison C {i | l i = k} (fun i => x (p i)) o (y k) (b k) (transport k)
    rw [hc] at h
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hs'.le ht),
      sq_nonneg ((s : ℝ) * dist o (y k) - t * b k)]
  have htotal := sum_le_sum (s := univ) (fun k _ => step k)
  simp only [sum_add_distrib, ← mul_sum, sum_fiberwise] at htotal
  refine le_of_mul_le_mul_left ?_ hs'
  rw [sum_add_distrib]
  linarith only [htotal, budget]

variable [Fintype A]

def SecantBound (p : E → A) (l : E → L) (x : A → Y) (o : Y) (n : ℕ) : Prop :=
  ∃ b : L → ℝ, (∑ k, b k ^ 2) ≤ n * ∑ a, dist o (x a) ^ 2 ∧
    ∀ k m, (∑ i with l i = k, dist o (x (p i)) ^ 2) ≤
      b k * dist o m + ∑ i with l i = k, dist o (x (p i)) * dist m (x (p i))

variable [DecidableEq A]

theorem uniform_sum (p : E → A) {j : ℕ} (hp : ∀ a, #{i | p i = a} = j) (f : A → ℝ) :
    ∑ i, f (p i) = j * ∑ a, f a := by
  rw [← sum_fiberwise univ p, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ i with p i = a, f a :=
      sum_congr rfl (fun i hi => congrArg f (mem_filter.mp hi).2)
    _ = _ := by rw [sum_const, hp, nsmul_eq_mul]

theorem regular_incidence (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) {j s n q : ℕ} (hs : 0 < s)
    (hp : ∀ a, #{i | p i = a} = j) (hl : ∀ k, #{i | l i = k} = s)
    (hd : q * n ≤ j * s) (h : SecantBound p l x o n) :
    (Real.sqrt q - 1) * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      Real.sqrt q * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  obtain ⟨b, hb, htrans⟩ := h
  apply incidence_of_widths C p l x y o b hs hl htrans (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Nat.cast_nonneg _), uniform_sum p hp (fun a => dist o (x a) ^ 2)]
  calc
    _ ≤ q * (n * ∑ a, dist o (x a) ^ 2) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ ≤ (j : ℝ) * s * (∑ a, dist o (x a) ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    _ = _ := by ring

theorem incidence_bound (C : Comparison Y) (p : E → A) (l : E → L)
    (x : A → Y) (y : L → Y) (o : Y) {j s n : ℕ} (hs : 0 < s)
    (hp : ∀ a, #{i | p i = a} = j) (hl : ∀ k, #{i | l i = k} = s)
    (hd : 100 * n ≤ j * s) (h : SecantBound p l x o n) :
    9 * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      10 * ∑ i, dist (x (p i)) (y (l i)) ^ 2 := by
  have e := regular_incidence C p l x y o hs hp hl hd h
  have hr : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hr] at e
  exact e

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def projection (a : Fin 2 → V) : Option K → V
  | none => a 0
  | some t => a 1 - t • a 0

def affineGraph (i : (Fin 2 → V) × Option K) : Option K × V :=
  (i.2, projection i.1 i.2)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset
open scoped Classical

variable {F : Type*} [Field F]

def through (a b : Fin 2 → F) : Option F × F :=
  if a 0 = b 0 then (none, a 0)
  else
    let d := (a 1 - b 1) / (a 0 - b 0)
    (some d, a 1 - d * a 0)

theorem through_left (a b : Fin 2 → F) :
    projection a (through a b).1 = (through a b).2 := by
  unfold through
  split <;> rfl

theorem through_right (a b : Fin 2 → F) :
    projection b (through a b).1 = (through a b).2 := by
  unfold through
  split
  · rename_i h
    exact h.symm
  · rename_i h
    simp only [projection, smul_eq_mul]
    linear_combination div_mul_cancel₀ (a 1 - b 1) (sub_ne_zero.mpr h)

theorem eq_through {a b : Fin 2 → F} {k : Option F × F} (h : a ≠ b)
    (ha : projection a k.1 = k.2) (hb : projection b k.1 = k.2) : k = through a b := by
  obtain ⟨_ | d, z⟩ := k
  · change a 0 = z at ha
    change b 0 = z at hb
    simp [through, ha, hb]
  · change a 1 - d * a 0 = z at ha
    change b 1 - d * b 0 = z at hb
    have h₀ : a 0 ≠ b 0 := by
      intro he
      rw [he] at ha
      have h₁ := sub_left_inj.mp (ha.trans hb.symm)
      apply h
      funext i
      fin_cases i <;> assumption
    have hd : d = (a 1 - b 1) / (a 0 - b 0) := by
      apply (eq_div_iff (sub_ne_zero.mpr h₀)).mpr
      linear_combination hb - ha
    simp [through, h₀, ← hd, ha]

variable {A : Type*} [Fintype A]

def secantLines (a : A → Fin 2 → F) : Finset (Option F × F) :=
  ({i : A × A | i.1 ≠ i.2} : Finset _).image (fun i => through (a i.1) (a i.2))

theorem mem_secantLines {a : A → Fin 2 → F} (ha : Function.Injective a) (k : Option F × F) :
    k ∈ secantLines a ↔ ∃ i j, i ≠ j ∧ projection (a i) k.1 = k.2 ∧
      projection (a j) k.1 = k.2 := by
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp h
    exact ⟨i, j, (mem_filter.mp hij).2, through_left _ _, through_right _ _⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩,
      (eq_through (ha.ne hij) hi hj).symm⟩

def pointSecants (a : A → Fin 2 → F) (i : A) : Finset (Option F × F) :=
  (secantLines a).filter fun k => projection (a i) k.1 = k.2

def Secants (F Y : Type*) [Field F] [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] (a : A → Fin 2 → F), Function.Injective a →
    ∀ n : ℕ, (∀ i, (pointSecants a i).card ≤ n + 1) →
    ∀ (x : A → Y) (o : Y), Bary x o →
    ∃ b : Option F × F → ℝ, (∑ k ∈ secantLines a, b k ^ 2) ≤ n * ∑ i, dist o (x i) ^ 2 ∧
      ∀ k ∈ secantLines a, ∀ m : Y, (∑ i with projection (a i) k.1 = k.2, dist o (x i) ^ 2) ≤
        b k * dist o m + ∑ i with projection (a i) k.1 = k.2, dist o (x i) * dist m (x i)

theorem Secants.widths {A L E : Type} [Fintype A] [Fintype L] [Fintype E] [DecidableEq L]
    {Y : Type*} [MetricSpace Y] (S : Secants F Y)
    (a : A → Fin 2 → F) (k : L → Option F × F)
    (ha : Function.Injective a) (hk : Function.Injective k)
    {n : ℕ} (hn : ∀ i, (pointSecants a i).card ≤ n + 1)
    (hmem : ∀ t, k t ∈ secantLines a) (p : E → A) (l : E → L)
    (he : Function.Injective fun i => (p i, l i))
    (hi : ∀ j t, projection (a j) (k t).1 = (k t).2 ↔ ∃ i, p i = j ∧ l i = t)
    (x : A → Y) (o : Y) (ho : Bary x o) : SecantBound p l x o n := by
  obtain ⟨b, hb, ht⟩ := S a ha n hn x o ho
  refine ⟨fun t => b (k t), ?_, fun t m => ?_⟩
  · refine le_trans ?_ hb
    rw [← sum_image (s := univ) (f := fun q => b q ^ 2) hk.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun t _ => hmem t)
      (fun _ _ _ => sq_nonneg _)
  · have eqn (f : A → ℝ) :
        ∑ i with l i = t, f (p i) = ∑ j with projection (a j) (k t).1 = (k t).2, f j := by
      refine sum_bij (fun i _ => p i) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun i h => mem_filter.mpr ⟨mem_univ _, (hi _ _).mpr ⟨i, rfl, (mem_filter.mp h).2⟩⟩
      · exact fun i h j h' e => he (Prod.ext e ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))
      · intro j h
        obtain ⟨i, hp, hl⟩ := (hi _ _).mp (mem_filter.mp h).2
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hl⟩, hp⟩
    rw [eqn (fun j => dist o (x j) ^ 2), eqn (fun j => dist o (x j) * dist m (x j))]
    exact ht _ (hmem t) m

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset
open scoped Classical

variable {F Y : Type*} [Field F] [MetricSpace Y] {A : Type} [Fintype A]

def directions (a : A → Fin 2 → F) : Finset (Option F) :=
  insert none ((secantLines a).image Prod.fst)

def blocks (a : A → Fin 2 → F) : Finset (Option F × F) :=
  (directions a ×ˢ univ).image (fun i => (i.1, projection (a i.2) i.1))

def pointsOn (a : A → Fin 2 → F) (k : Option F × F) : Finset A :=
  {i | projection (a i) k.1 = k.2}

theorem mem_blocks {a : A → Fin 2 → F} {k : Option F × F} :
    k ∈ blocks a ↔ k.1 ∈ directions a ∧ (pointsOn a k).Nonempty := by
  constructor
  · intro hk
    obtain ⟨⟨d, i⟩, hd, rfl⟩ := mem_image.mp hk
    exact ⟨(mem_product.mp hd).1, i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  · rintro ⟨hd, i, hi⟩
    exact mem_image.mpr ⟨(k.1, i), mem_product.mpr ⟨hd, mem_univ _⟩,
      Prod.ext rfl (mem_filter.mp hi).2⟩

theorem secants_subset_blocks (a : A → Fin 2 → F) (ha : Function.Injective a) :
    secantLines a ⊆ blocks a := by
  intro k hk
  obtain ⟨i, _, _, hi, _⟩ := (mem_secantLines ha k).mp hk
  exact mem_blocks.mpr ⟨mem_insert_of_mem (mem_image_of_mem Prod.fst hk),
    i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

private theorem blocks_per_point (a : A → Fin 2 → F) (i : A) :
    #((blocks a).filter (fun k => projection (a i) k.1 = k.2)) = (directions a).card := by
  let f (d : Option F) := (d, projection (a i) d)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  rw [← card_image_of_injective _ hf]
  congr 1
  ext k
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hk, hi⟩
    exact ⟨k.1, (mem_blocks.mp hk).1, Prod.ext rfl hi⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨mem_blocks.mpr ⟨hd, i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, rfl⟩

private theorem total_on_lines (a : A → Fin 2 → F) (r : A → ℝ)
    (s : Finset (Option F × F)) :
    ∑ k ∈ s, ∑ i ∈ pointsOn a k, r i =
      ∑ i, #({k ∈ s | projection (a i) k.1 = k.2}) * r i := by
  unfold pointsOn
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

def CollisionBound (F Y : Type*) [Field F] [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] (a : A → Fin 2 → F), Function.Injective a → 1 < Fintype.card A →
    ∀ (x : A → Y) (o : Y), Bary x o →
    ∃ b : Option F × F → ℝ,
      (∑ k ∈ blocks a, b k ^ 2) ≤ ((directions a).card - 1 : ℝ) * ∑ i, dist o (x i) ^ 2 ∧
      ∀ k ∈ blocks a, ∀ m : Y, (∑ i ∈ pointsOn a k, dist o (x i) ^ 2) ≤
        b k * dist o m + ∑ i ∈ pointsOn a k, dist o (x i) * dist m (x i)

theorem CollisionBound.secants (H : CollisionBound F Y) : Secants F Y := by
  intro A _ a ha n hn x o ho
  rcases (secantLines a).eq_empty_or_nonempty with hempty | ⟨k, hk⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [hempty, sum_empty]
      positivity
    · simp [hempty]
  obtain ⟨i, j, hij, _⟩ := (mem_secantLines ha k).mp hk
  have hcard : 1 < Fintype.card A := one_lt_card.mpr ⟨i, mem_univ _, j, mem_univ _, hij⟩
  obtain ⟨b, hbudget, ht⟩ := H a ha hcard x o ho
  have hsub := secants_subset_blocks a ha
  refine ⟨b, ?_, fun k hk => ht k (hsub hk)⟩
  let r (i : A) := dist o (x i) ^ 2
  let mass (k : Option F × F) := ∑ i ∈ pointsOn a k, r i
  have hall : ∑ k ∈ blocks a, mass k = (directions a).card * ∑ i, r i := by
    simp [mass, total_on_lines, blocks_per_point, ← mul_sum]
  have hsec : ∑ k ∈ secantLines a, mass k ≤ ((n : ℝ) + 1) * ∑ i, r i := by
    simp only [mass, total_on_lines, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hn i
  have hsing : ∑ k ∈ blocks a \ secantLines a, mass k ≤
      ∑ k ∈ blocks a \ secantLines a, b k ^ 2 := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hb, hs⟩ := mem_sdiff.mp hk
    obtain ⟨i, hi⟩ := (mem_blocks.mp hb).2
    have he : pointsOn a k = {i} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
      by_contra hne
      exact hs ((mem_secantLines ha k).mpr ⟨j, i, hne, (mem_filter.mp hj).2, (mem_filter.mp hi).2⟩)
    have hc := ht k hb (x i)
    simp only [he, sum_singleton, dist_self, mul_zero, add_zero] at hc
    simp only [mass, he, sum_singleton, r]
    nlinarith only [hc, sq_nonneg (b k - dist o (x i))]
  rw [← sum_sdiff hsub] at hall hbudget
  change _ ≤ (n : ℝ) * ∑ i, r i
  change _ ≤ _ * ∑ i, r i at hbudget
  linarith only [hall, hsec, hsing, hbudget]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Polynomial Sphere
open scoped Classical

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]
variable {A : Type} [Fintype A] {r : ℕ}

def linearFactor (X Y : R) : Option F → R
  | none => Y
  | some s => X + algebraMap F R s * Y

def collisionOffset (a : Fin 2 → F) : Option F → F
  | none => a 1
  | some _ => a 0

def position (a : Fin 2 → F) (X Y : R) : R :=
  algebraMap F R (a 0) * X + algebraMap F R (a 1) * Y

def denominator (D : Finset (Option F)) (X Y : R) : R :=
  ∏ d ∈ D, linearFactor X Y d

def pole (a b : Fin 2 → F) := (through a b).1

def reciprocalPoly (D : Finset (Option F)) (a b : Fin 2 → F) (X Y : R) : R :=
  let d := pole a b
  algebraMap F R (collisionOffset b d - collisionOffset a d)⁻¹ * denominator (D.erase d) X Y

def polynomialKernel (a : A → Fin 2 → F) (X Y : R) (i j : A × Mode r) : R :=
  Sphere.coeff i.2 j.2 (reciprocalPoly (directions a) (a i.1) (a j.1) X Y)

def correlatorPoly (a : A → Fin 2 → F) (X Y : R) (xs : List (A × Mode r)) : R :=
  wick (polynomialKernel a X Y) xs

private theorem pole_comm (a b : Fin 2 → F) : pole b a = pole a b := by
  by_cases h : a = b
  · rw [h]
  exact congrArg Prod.fst (eq_through h (through_right b a) (through_left b a))

theorem polynomial_skew (a : A → Fin 2 → F) (x y : A × Mode r) :
    polynomialKernel a (Polynomial.X : Polynomial F) 1 y x =
      -polynomialKernel a Polynomial.X 1 x y := by
  unfold polynomialKernel reciprocalPoly
  rw [pole_comm (a x.1) (a y.1)]
  dsimp only
  rw [← neg_sub (collisionOffset (a y.1) _) (collisionOffset (a x.1) _), inv_neg, map_neg, neg_mul, coeff_skew]

theorem pole_mem (a : A → Fin 2 → F) (i j : A) : pole (a i) (a j) ∈ directions a := by
  by_cases h : i = j
  · simp [h, pole, through, directions]
  · exact mem_insert_of_mem (mem_image_of_mem Prod.fst
      (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩))

private theorem form_factor (d : Option F) :
    BinaryForm 1 (linearFactor (X : F[X]) 1 d) (linearFactor 1 X d) := by
  cases d with
  | none => simp [linearFactor, BinaryForm, reflect_one]
  | some s =>
    simp [linearFactor, BinaryForm, reflect_add, reflect_C]

private theorem form_denominator (D : Finset (Option F)) :
    BinaryForm D.card (denominator D (X : F[X]) 1) (denominator D 1 X) := by
  induction D using Finset.induction_on with
  | empty => simpa [denominator] using BinaryForm.const (1 : F)
  | @insert d D hd ih =>
    simpa [denominator, hd, Nat.add_comm] using (form_factor d).mul ih

theorem correlator_form (a : A → Fin 2 → F) (xs : List (A × Mode r)) :
    BinaryForm (((directions a).card - 1) * (weight xs / 2))
      (correlatorPoly a (X : F[X]) 1 xs) (correlatorPoly a 1 X xs) := by
  apply wick_form
  intro i j
  let D := directions a
  let d := pole (a i.1) (a j.1)
  let c := (collisionOffset (a j.1) d - collisionOffset (a i.1) d)⁻¹
  have hr := (BinaryForm.const c).mul (form_denominator (D.erase d))
  rw [zero_add, card_erase_of_mem (pole_mem a _ _)] at hr
  unfold polynomialKernel Sphere.coeff
  split
  · have ht := (BinaryForm.const
      ((-1 : F) ^ j.2.2 * (i.2.2 + j.2.2).choose j.2.2)).mul (hr.pow (i.2.2 + j.2.2 + 1))
    simpa [reciprocalPoly, c, d, D] using ht
  · exact BinaryForm.zero _

theorem correlator_map {S : Type*} [CommRing S] [Algebra F S] (f : R →ₐ[F] S)
    (a : A → Fin 2 → F) (X Y : R) (xs : List (A × Mode r)) :
    f (correlatorPoly a X Y xs) = correlatorPoly a (f X) (f Y) xs := by
  have hf (d : Option F) : f (linearFactor X Y d) = linearFactor (f X) (f Y) d := by
    cases d <;> simp [linearFactor]
  unfold correlatorPoly
  change f.toRingHom (wick _ _) = _
  rw [wick_hom]
  apply wick_eq_on
  intro i _ j _
  change f (polynomialKernel a X Y i j) = _
  simp only [polynomialKernel, Sphere.coeff]
  split <;> simp [reciprocalPoly, denominator, hf]

private theorem offset_ne (a b : Fin 2 → F) (h : a ≠ b) :
    collisionOffset b (pole a b) - collisionOffset a (pole a b) ≠ 0 := by
  by_cases h₀ : a 0 = b 0
  · have h₁ : a 1 ≠ b 1 := by
      intro he
      apply h
      funext j
      fin_cases j <;> assumption
    simpa [collisionOffset, pole, through, h₀] using sub_ne_zero.mpr h₁.symm
  · simpa [collisionOffset, pole, through, h₀] using sub_ne_zero.mpr (Ne.symm h₀)

private theorem factorization (a b : Fin 2 → F) (X Y : R) :
    let d := pole a b
    position b X Y - position a X Y =
      algebraMap F R (collisionOffset b d - collisionOffset a d) * linearFactor X Y d := by
  have eq : projection b (pole a b) = projection a (pole a b) :=
    (through_right a b).trans (through_left a b).symm
  generalize pole a b = d at *
  cases d with
  | none =>
    change b 0 = a 0 at eq
    simp only [collisionOffset, position, linearFactor, map_sub, eq]
    ring
  | some s =>
    change b 1 - s * b 0 = a 1 - s * a 0 at eq
    have e := congrArg (algebraMap F R) eq
    simp only [map_sub, map_mul] at e
    simp only [collisionOffset, position, linearFactor, map_sub]
    linear_combination Y * e

private theorem reciprocal_mul (D : Finset (Option F)) (a b : Fin 2 → F) (X Y : R)
    (h : a ≠ b) (hd : pole a b ∈ D) :
    reciprocalPoly D a b X Y * (position b X Y - position a X Y) = denominator D X Y := by
  rw [factorization]
  unfold reciprocalPoly
  dsimp only
  rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ (offset_ne a b h), map_one, one_mul]
  exact prod_erase_mul _ _ hd

private theorem coeff_scale (x y : Mode r) (u v : R) :
    Sphere.coeff x y (u * v) = u ^ (x.2 + y.2 + 1) * Sphere.coeff x y v := by
  unfold Sphere.coeff
  split <;> simp [mul_pow, mul_left_comm, mul_assoc]

theorem correlator_specialize {E : Type*} [Field E] [Algebra F E] (a : A → Fin 2 → F) (X Y : E)
    (hD : denominator (directions a) X Y ≠ 0) (xs : List (A × Mode r)) :
    correlatorPoly a X Y xs = denominator (directions a) X Y ^ (weight xs / 2) *
      wick (fun i j => fieldKernel (position (a i.1) X Y, i.2) (position (a j.1) X Y, j.2)) xs := by
  rw [← wick_scale_energy]
  unfold correlatorPoly
  apply wick_eq_on
  intro i _ j _
  unfold polynomialKernel fieldKernel
  rw [← coeff_scale]
  congr 1
  by_cases h : a i.1 = a j.1
  · simp [h, reciprocalPoly]
  · have hm := reciprocal_mul (directions a) _ _ X Y h (pole_mem a _ _)
    have hn : position (a j.1) X Y - position (a i.1) X Y ≠ 0 := by
      intro hz
      exact hD (by rw [← hm, hz, mul_zero])
    exact (eq_mul_inv_iff_mul_eq₀ hn).mpr hm

def localX (z : R) : Option F → R
  | none => 1
  | some d => z - algebraMap F R d

def localY (z : R) : Option F → R
  | none => z
  | some _ => 1

theorem local_position (a : Fin 2 → F) (d : Option F) (z : R) :
    position a (localX z d) (localY z d) =
      algebraMap F R (projection a d) + z * algebraMap F R (collisionOffset a d) := by
  cases d <;> simp [position, projection, localX, localY, collisionOffset] <;> ring

private theorem shifted_inverse (u : R) (N : ℕ) (hu : u ^ N = 0) (δ Δ : F) (h : Δ ≠ 0) :
    (algebraMap F R Δ + u ^ 2 * algebraMap F R δ) *
      shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N = 1 := by
  have he : algebraMap F R Δ⁻¹ * algebraMap F R Δ = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h, map_one]
  rw [mul_comm, show algebraMap F R Δ + u ^ 2 * algebraMap F R δ =
    (1 - algebraMap F R (-δ) * u ^ 2 * algebraMap F R Δ⁻¹) * algebraMap F R Δ by
      rw [sub_mul, mul_assoc _ (algebraMap F R Δ⁻¹), he, map_neg]
      ring, ← mul_assoc, shifted_mul _ _ _ N hu, he]

private theorem local_reciprocal (D : Finset (Option F)) (a b : Fin 2 → F)
    (d : Option F) (hd : d ∈ D) (hp : pole a b ∈ D) (u : R) (N : ℕ) (hu : u ^ N = 0) :
    let X := localX (u ^ 2) d
    let Y := localY (u ^ 2) d
    let Δ := projection b d - projection a d
    let δ := collisionOffset b d - collisionOffset a d
    reciprocalPoly D a b X Y = denominator (D.erase d) X Y *
      (if Δ = 0 then algebraMap F R δ⁻¹
        else u ^ 2 * shifted u (algebraMap F R Δ⁻¹) (algebraMap F R (-δ)) N) := by
  intro X Y Δ δ
  by_cases he : a = b
  · simp [he, reciprocalPoly, Δ, δ]
  by_cases h : Δ = 0
  · rw [ite_eq_left h]
    have hpole : d = pole a b := congrArg Prod.fst
      (eq_through (k := (d, projection a d)) he rfl (sub_eq_zero.mp h))
    simp [reciprocalPoly, ← hpole, δ, mul_comm]
  · rw [ite_eq_right h]
    have eq : position b X Y - position a X Y =
        algebraMap F R Δ + u ^ 2 * algebraMap F R δ := by
      simp only [X, Y, Δ, δ, local_position, map_sub]
      ring
    have hm := reciprocal_mul D a b X Y he hp
    rw [eq, show denominator D X Y = denominator (D.erase d) X Y * u ^ 2 by
      rw [denominator, ← prod_erase_mul D _ hd]
      congr 1
      cases d <;> simp [linearFactor, X, Y, localX, localY]] at hm
    rw [← mul_assoc, ← hm, mul_assoc, shifted_inverse u N hu _ _ h, mul_one]

theorem local_correlator (a : A → Fin 2 → F) (d : Option F) (hd : d ∈ directions a)
    (u : R) (N : ℕ) (hu : u ^ N = 0) (xs : List (A × Mode r)) :
    let X := localX (u ^ 2) d
    let Y := localY (u ^ 2) d
    correlatorPoly a X Y xs = denominator ((directions a).erase d) X Y ^ (weight xs / 2) *
      wick (clusterKernel u N (fun i => projection (a i) d) (fun i => collisionOffset (a i) d)) xs := by
  intro X Y
  rw [← wick_scale_energy]
  unfold correlatorPoly
  apply wick_eq_on
  intro i _ j _
  unfold polynomialKernel clusterKernel
  rw [local_reciprocal (directions a) _ _ d hd (pole_mem a _ _) u N hu, coeff_scale]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Polynomial Sphere Finset
open scoped Classical

variable {F : Type*} [Field F] {A : Type} [Fintype A] {r : ℕ}

private theorem jet_local (a : A → Fin 2 → F) (d : Option F) (xs : List (A × Mode r))
    {i N : ℕ} (hi : i ≤ N) (hN : ((directions a).card - 1) * (weight xs / 2) = N) :
    jetAt N d i (correlatorPoly a (X : F[X]) 1 xs) =
      (correlatorPoly a (localX (X ^ 2 : F[X]) d) (localY (X ^ 2) d) xs).coeff (2 * i) := by
  have he := correlator_map (expand F 2) a (localX (X : F[X]) d) (localY X d) xs
  have he' : expand F 2 (correlatorPoly a (localX (X : F[X]) d) (localY X d) xs) =
      correlatorPoly a (localX (X ^ 2 : F[X]) d) (localY (X ^ 2) d) xs := by
    cases d <;> simpa [localX, localY] using he
  rw [← he', coeff_expand_mul' (by decide : 0 < 2)]
  cases d with
  | none =>
    change _ = (correlatorPoly a 1 X xs).coeff i
    rw [← (correlator_form a xs).2, hN, coeff_reflect, revAt_le hi]
    rfl
  | some s =>
    change ((taylor (-s)) (correlatorPoly a X 1 xs)).coeff i = _
    have hc := correlator_map (aeval (X - C s)) a X 1 xs
    simp only [aeval_X, map_one] at hc
    rw [taylor_apply, map_neg, ← sub_eq_add_neg]
    exact congrArg (fun P : F[X] => P.coeff i) hc

abbrev JetRing (F : Type*) [Field F] (M : ℕ) := AdjoinRoot (X ^ M : F[X])
def jetVar (F : Type*) [Field F] (M : ℕ) : JetRing F M := AdjoinRoot.mk (X ^ M) X

theorem jetVar_pow (F : Type*) [Field F] (M : ℕ) : jetVar F M ^ M = 0 := by
  rw [jetVar, ← map_pow, AdjoinRoot.mk_eq_zero]

private theorem jetRing_coeff {M i : ℕ} (hi : i < M) (P Q : F[X])
    (h : AdjoinRoot.mkₐ (X ^ M) P = AdjoinRoot.mkₐ (X ^ M) Q) : P.coeff i = Q.coeff i := by
  have e := X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp h) i hi
  rwa [coeff_sub, sub_eq_zero] at e

variable {B T : Type*} [Fintype T]

theorem jets_of_fusion (a : A → Fin 2 → F) (xs : B → List (A × Mode r))
    (d : Option F) (hd : d ∈ directions a) (H N M : ℕ)
    (hw : ∀ b, weight (xs b) / 2 = H) (hN : ((directions a).card - 1) * H = N)
    (hM : 2 * N < M) (term : T → B → F) (cost : T → ℕ)
    (hf : ∀ b, wick (clusterKernel (jetVar F M) M
        (fun i => projection (a i) d) (fun i => collisionOffset (a i) d)) (xs b) =
      ∑ t, jetVar F M ^ cost t * algebraMap F (JetRing F M) (term t b))
    (i : ℕ) (hi : i ≤ N) :
    (fun b => jetAt N d i (correlatorPoly a (X : F[X]) 1 (xs b))) ∈
      Submodule.span F {v | ∃ t, cost t ≤ 2 * i ∧ term t = v} := by
  let f := AdjoinRoot.mkₐ (X ^ M : F[X])
  let u := jetVar F M
  let x := localX (X ^ 2 : F[X]) d
  let y := localY (X ^ 2 : F[X]) d
  let Q := denominator ((directions a).erase d) x y ^ H
  have hX : f X = u := rfl
  have hC (z : F) : f (C z) = AdjoinRoot.of (X ^ M) z := rfl
  have hx : f x = localX (u ^ 2) d := by cases d <;> simp [x, localX, hX, hC]
  have hy : f y = localY (u ^ 2) d := by cases d <;> simp [y, localY, hX]
  have hq : f Q = denominator ((directions a).erase d) (localX (u ^ 2) d) (localY (u ^ 2) d) ^ H := by
    have hl (k : Option F) : f (linearFactor x y k) = linearFactor (f x) (f y) k := by
      cases k <;> simp [linearFactor, hC]
    simp only [Q, denominator, map_pow, map_prod, hl, hx, hy]
  have he (b : B) : f (correlatorPoly a x y (xs b)) =
      f (∑ t, Q * X ^ (cost t) * C (term t b)) := by
    rw [correlator_map, hx, hy, local_correlator a d hd u M (jetVar_pow F M), hw, hf b,
      ← hq, mul_sum, map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul, map_mul, map_pow f X, hX, mul_assoc]
    rfl
  have eqn : (fun b => jetAt N d i (correlatorPoly a (X : F[X]) 1 (xs b))) =
      ∑ t, (Q * X ^ (cost t)).coeff (2 * i) • term t := by
    funext b
    rw [jet_local a d (xs b) hi (by rw [hw, hN]), jetRing_coeff (by omega : 2 * i < M) _ _ (he b)]
    simp only [finsetSum_coeff, coeff_mul_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eqn]
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases h : cost t ≤ 2 * i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, h, rfl⟩)
  · rw [coeff_mul_X_pow', ite_eq_right h, zero_smul]
    exact Submodule.zero_mem _

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

def CutBound {S : Type*} (d : S → S → ℝ) : Prop :=
  ∀ (x x' y y' z z' w w' : S) (t u α β : ℝ),
    0 < t → 0 < u → 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
    t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') ≤ α * d z z' ∨
    t * (d x x' - d x w - d x' w') + u * (d y y' - d y w' - d y' w) ≤ β * d w w'

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V)

private theorem scale {r : ℝ} (hr : 0 ≤ r) (x : V) : p (r • x) = r * p x := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem gain (z w : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : V, p (z + w) - ε ≤ 2 * p x - p (x - z) - p (x - w) := by
  let f (r : ℝ) := p (r • (z + w) + z) - r * p (z + w)
  let S := f '' Set.Ici 0
  have hne : S.Nonempty := ⟨_, 0, by simp, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨-p z, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h := map_add_le_add p (r • (z + w) + z) (-z)
    rw [add_neg_cancel_right, map_neg_eq_map, scale p hr] at h
    unfold f
    linarith
  obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < sInf S + ε / 2 by linarith)
  let s := 2 * r + 1
  have hs : 0 ≤ s := by change 0 ≤ r at hr; dsimp [s]; linarith
  have h := csInf_le hbd (show f s ∈ S from ⟨s, hs, rfl⟩)
  let x := s • (z + w) + z
  refine ⟨x, ?_⟩
  have eq : x - w = (2 : ℝ) • (r • (z + w) + z) := by unfold x s; module
  rw [eq, scale p (by norm_num), show x - z = s • (z + w) by unfold x; abel, scale p hs]
  unfold f at h he
  unfold x s at *
  linarith

private theorem tradeoff {t u X Y a b : ℝ}
    (ha : a ≤ (t + u) * X) (hb : b ≤ (t + u) * Y)
    (hc : ∀ α β : ℝ, 0 < α → 0 < β → 2 * (t ^ 2 + u ^ 2) < α ^ 2 + β ^ 2 →
      a ≤ α * X ∨ b ≤ β * Y) :
    a + b ≤ (t ^ 2 + u ^ 2) / 2 + X ^ 2 + Y ^ 2 := by
  let s := (t ^ 2 + u ^ 2) / 2
  have hA : a - X ^ 2 ≤ s := by
    unfold s
    linarith only [ha, sq_nonneg (t - X), sq_nonneg (u - X)]
  have hB : b - Y ^ 2 ≤ s := by
    unfold s
    linarith only [hb, sq_nonneg (t - Y), sq_nonneg (u - Y)]
  change a + b ≤ s + X ^ 2 + Y ^ 2
  by_contra! bad
  let δ := (a + b - s - X ^ 2 - Y ^ 2) / 3
  have hd : 0 < δ := by unfold δ; linarith
  let A := a - X ^ 2 - δ
  let B := b - Y ^ 2 - δ
  have h₁ : 0 < A := by unfold A δ; linarith
  have h₂ : 0 < B := by unfold B δ; linarith
  have h₃ : s < A + B := by unfold A B δ; linarith
  have h₄ := Real.sq_sqrt h₁.le
  have h₅ := Real.sq_sqrt h₂.le
  obtain h | h := hc (2 * Real.sqrt A) (2 * Real.sqrt B) (by positivity) (by positivity)
    (by unfold s at h₃; linarith only [h₃, h₄, h₅])
  · have he : A + X ^ 2 < a := by unfold A; linarith
    linarith only [h, he, h₄, sq_nonneg (Real.sqrt A - X)]
  · have he : B + Y ^ 2 < b := by unfold B; linarith
    linarith only [h, he, h₅, sq_nonneg (Real.sqrt B - Y)]

private theorem gain_bound (hc : CutBound (fun x y => p (x - y))) (x y z w : V)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    t * (2 * p x - p (x - z) - p (x - w)) + u * (2 * p y - p (y - z) - p (y + w)) ≤
      (t ^ 2 + u ^ 2) / 2 + p z ^ 2 + p w ^ 2 := by
  let f := fun a b : V => p a - p (a - b)
  have hf (a b : V) : f a b ≤ p b := by
    have h := map_add_le_add p (a - b) b
    rw [sub_add_cancel] at h
    unfold f
    linarith
  have hsum (z w : V) (hw : p w = p z) : t * f x z + u * f y w ≤ (t + u) * p z := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _ _) ht.le)
      (mul_le_mul_of_nonneg_left ((hf _ _).trans_eq hw) hu.le)
  have h := tradeoff (hsum z z rfl) (hsum w (-w) (map_neg_eq_map _ _)) (by
    intro α β hα hβ h
    have h' := hc x (-x) y (-y) z (-z) w (-w) t u α β ht hu hα hβ h
    have hd (a : V) : p (a - -a) = 2 * p a := by
      rw [sub_neg_eq_add, ← two_smul ℝ, scale p (by norm_num)]
    have hm (a b : V) : p (-a - -b) = p (a - b) := by
      rw [show -a - -b = -(a - b) by abel, map_neg_eq_map]
    have hm' : p (-y - w) = p (y - -w) := by simpa using hm y (-w)
    simp only [hd, hm, hm'] at h'
    rcases h' with h' | h'
    · left; unfold f; linarith only [h']
    · right; unfold f; linarith only [h'])
  simp only [f, sub_neg_eq_add] at h
  linarith only [h]

private theorem parallelogram_le (hc : CutBound (fun x y => p (x - y))) (z w : V) :
    p (z + w) ^ 2 + p (z - w) ^ 2 ≤ 2 * (p z ^ 2 + p w ^ 2) := by
  let t := p (z + w)
  let u := p (z - w)
  have h (x y : V) : p (x + y) ^ 2 ≤ 2 * (p x ^ 2 + p y ^ 2) := by
    have he := pow_le_pow_left₀ (apply_nonneg p _) (map_add_le_add p x y) 2
    linarith only [he, sq_nonneg (p x - p y)]
  rcases (apply_nonneg p (z + w)).eq_or_lt with ht | ht
  · simpa [← ht, sub_eq_add_neg] using h z (-w)
  rcases (apply_nonneg p (z - w)).eq_or_lt with hu | hu
  · simpa [← hu] using h z w
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < ε / (2 * (t + u)) := div_pos hε (by unfold t u; positivity)
  obtain ⟨x, hx⟩ := gain p z w hd
  obtain ⟨y, hy⟩ := gain p z (-w) hd
  rw [← sub_eq_add_neg, sub_neg_eq_add] at hy
  have he := div_mul_cancel₀ ε (show 2 * (t + u) ≠ 0 by unfold t u; positivity)
  dsimp only [t, u] at hx hy he
  linarith only [he, mul_le_mul_of_nonneg_left hx ht.le, mul_le_mul_of_nonneg_left hy hu.le,
    gain_bound p hc x y z w ht hu]

theorem parallelogram_of_cuts (hc : CutBound (fun x y => p (x - y))) (z w : V) :
    p (z + w) ^ 2 + p (z - w) ^ 2 = 2 * (p z ^ 2 + p w ^ 2) := by
  refine le_antisymm (parallelogram_le p hc z w) ?_
  have h := parallelogram_le p hc (z + w) (z - w)
  rw [show z + w + (z - w) = (2 : ℝ) • z by module, show z + w - (z - w) = (2 : ℝ) • w by module,
    scale p (by norm_num), scale p (by norm_num)] at h
  linarith

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {Y : Type*} [PseudoMetricSpace Y]

def Divides (t : Fraction) (x y z : Y) : Prop :=
  dist x z = t.val * dist x y ∧ dist z y = (1 - t.val) * dist x y

def Busemann (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (t : Fraction) (x y m a b n : Y), Divides t x y m → Divides t a b n →
    dist m n ≤ (1 - t.val) * dist x a + t.val * dist y b

def Segments (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (t : Fraction) (x y : Y), ∃ m, Divides t x y m

theorem Divides.of_le {t : Fraction} {x y z : Y} (hx : dist x z ≤ t.val * dist x y)
    (hy : dist z y ≤ (1 - t.val) * dist x y) : Divides t x y z := by
  have h := dist_triangle x z y
  constructor <;> linarith

theorem Divides.same (t : Fraction) (x : Y) : Divides t x x x := by simp [Divides]

theorem Busemann.unique (h : Busemann Y) {t : Fraction} {x y z w : Y}
    (hz : Divides t x y z) (hw : Divides t x y w) : dist z w = 0 := by
  refine le_antisymm ?_ dist_nonneg
  simpa using h t _ _ _ _ _ _ hz hw

theorem Divides.replace {t : Fraction} {x y z w : Y} (h : Divides t x y z)
    (he : dist z w = 0) : Divides t x y w := by
  apply Divides.of_le
  · linarith [h.1, dist_triangle x z w]
  · rw [dist_comm] at he
    linarith [h.2, dist_triangle w z y]

def mix {V : Type*} [AddCommGroup V] [Module ℝ V] (t : Fraction) (x y : V) : V :=
  (1 - t.val) • x + t.val • y

abbrev Coord := ℝ × ℝ

def AffineSector (F : Coord → Y) : Prop :=
  ∀ (t : Fraction) (x y : Coord), 0 ≤ x → 0 ≤ y → Divides t (F x) (F y) (F (mix t x y))

def Ray (f : ℝ → Y) (A : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (f s) (f t) = |s - t| * A

theorem Ray.divides {f : ℝ → Y} {A s t : ℝ} (hf : Ray f A)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (u : Fraction) : Divides u (f s) (f t) (f (mix u s t)) := by
  have hm : 0 ≤ mix u s t := add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) hs)
    (mul_nonneg u.2.1 ht)
  rw [Divides, hf _ _ hs hm, hf _ _ hm ht, hf _ _ hs ht]
  have eq : s - mix u s t = u.val * (s - t) := by unfold mix; simp only [smul_eq_mul]; ring
  have eq' : mix u s t - t = (1 - u.val) * (s - t) := by unfold mix; simp only [smul_eq_mul]; ring
  rw [eq, eq', abs_mul, abs_mul, abs_of_nonneg u.2.1, abs_of_nonneg (sub_nonneg.mpr u.2.2)]
  exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩

private def weight (v : Coord) : ℝ := v.1 + v.2

private theorem mix_pos (t : Fraction) {x y : Coord} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix t x y := add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) hx) (smul_nonneg t.2.1 hy)

theorem exists_sector (h : Busemann Y) (hs : Segments Y)
    {a b : ℝ → Y} {A B c : ℝ} (ha : Ray a A) (hb : Ray b B)
    (he : ∀ r, 0 ≤ r → dist (a r) (b r) = r * c) :
    ∃ F : Coord → Y, AffineSector F ∧
      ∀ r, 0 ≤ r → dist (F (r, 0)) (a r) = 0 ∧ dist (F (0, r)) (b r) = 0 := by
  have hw (v : Coord) (hv : 0 ≤ v) : 0 ≤ weight v := add_nonneg hv.1 hv.2
  have hn (v : Coord) (hv : 0 ≤ v) : ∃ t : Fraction, t.val * weight v = v.2 := by
    rcases (hw v hv).eq_or_lt with hz | hp
    · have hv₁ : 0 ≤ v.1 := hv.1
      have hv₂ : 0 ≤ v.2 := hv.2
      exact ⟨⟨0, by norm_num, by norm_num⟩, by unfold weight at hz; dsimp; linarith⟩
    refine ⟨⟨v.2 / weight v, div_nonneg hv.2 hp.le, (div_le_one hp).mpr ?_⟩,
      div_mul_cancel₀ _ hp.ne'⟩
    exact le_add_of_nonneg_left hv.1
  let s := fun v : Coord => if hv : 0 ≤ v then (hn v hv).choose else ⟨0, by norm_num, by norm_num⟩
  let F := fun v => (hs (s v) (a (weight v)) (b (weight v))).choose
  have hF (v : Coord) : Divides (s v) (a (weight v)) (b (weight v)) (F v) :=
    (hs _ _ _).choose_spec
  have he' (v : Coord) (hv : 0 ≤ v) :
      dist (a (weight v)) (F v) = v.2 * c ∧ dist (F v) (b (weight v)) = v.1 * c := by
    have heq : (s v).val * weight v = v.2 := by
      simp only [s, dite_eq_left hv]
      exact (hn v hv).choose_spec
    have hh := hF v
    unfold Divides at hh
    rw [he _ (hw _ hv)] at hh
    constructor
    · rw [hh.1, ← mul_assoc, heq]
    · rw [hh.2, ← mul_assoc, sub_mul, one_mul, heq, weight, add_sub_cancel_right]
  refine ⟨F, ?_, ?_⟩
  · intro t x y hx hy
    let v := mix t x y
    have hv := mix_pos t hx hy
    have eq : weight v = mix t (weight x) (weight y) := by
      change (1 - t.val) * x.1 + t.val * y.1 + ((1 - t.val) * x.2 + t.val * y.2) =
        (1 - t.val) * (x.1 + x.2) + t.val * (y.1 + y.2)
      ring
    obtain ⟨m, hm⟩ := hs t (F x) (F y)
    have h₁ := h t _ _ _ _ _ _ (ha.divides (hw _ hx) (hw _ hy) t) hm
    have h₂ := h t _ _ _ _ _ _ hm (hb.divides (hw _ hx) (hw _ hy) t)
    rw [← eq, (he' x hx).1, (he' y hy).1] at h₁
    rw [← eq, (he' x hx).2, (he' y hy).2] at h₂
    apply hm.replace
    apply h.unique _ (hF v)
    apply Divides.of_le
    · rw [← (hF v).1, (he' _ hv).1]
      change _ ≤ ((1 - t.val) * x.2 + t.val * y.2) * c
      linarith
    · rw [← (hF v).2, (he' _ hv).2]
      change _ ≤ ((1 - t.val) * x.1 + t.val * y.1) * c
      linarith
  · intro r hr
    constructor
    · simpa [weight, dist_comm] using (he' (r, 0) ⟨hr, le_rfl⟩).1
    · simpa [weight] using (he' (0, r) ⟨le_rfl, hr⟩).2

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral

private abbrev Role := Bool ⊕ Bool
private abbrev leg (a b : ℕ) : Role → Type := Sum.elim (fun _ => Fin a) (fun _ => Fin b)
private instance (a b : ℕ) : ∀ s, Fintype (leg a b s) :=
  Sum.rec (fun _ => inferInstanceAs (Fintype (Fin a))) (fun _ => inferInstanceAs (Fintype (Fin b)))

variable {K : Type} [Field K] {a b r : ℕ}

private abbrev Row (a b : ℕ) := ∀ s, leg a b s

private def ind (i i' : Fin a) (j j' : Fin b) : K :=
  if i = i' ∧ j = j' then 1 else 0

private def matchRow (a b : ℕ) (x : Row a b) : K :=
  ind (a := a) (b := b) (x (.inl true)) (x (.inl false)) (x (.inr true)) (x (.inr false))

private abbrev pairWire (K : Type) [Field K] (a b : ℕ) : Raw K Role where
  leg := leg a b
  term := Fin a × Fin b
  factor i s := match s with
    | .inl _ => fun (x : Fin a) => if x = i.1 then 1 else 0
    | .inr _ => fun (x : Fin b) => if x = i.2 then 1 else 0

private theorem pairWire_coeff (x : Row a b) : (pairWire K a b).coeff x = matchRow a b x := by
  unfold Raw.coeff
  erw [Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.prod_bool]
  have key (i i' : Fin a) (j j' : Fin b) :
      (∑ p : Fin a, ∑ q : Fin b,
        ((if i = p then (1 : K) else 0) * (if i' = p then 1 else 0)) *
          ((if j = q then 1 else 0) * (if j' = q then 1 else 0))) = ind i i' j j' := by
    rw [← Finset.sum_mul_sum]
    by_cases h : i = i' <;> simp [mul_ite, ind, h]
  exact key _ _ _ _

private theorem crossing_pair :
    Tensor.wire K (.inl true : Role) (.inl false) a *
      Tensor.wire K (.inr true) (.inr false) b ≤
        Tensor.ofRaw (Raw.ofTable (leg a b) (matchRow a b)) := by
  have e : pairWire K a b ≈ Raw.ofTable (leg a b) (matchRow a b) :=
    Raw.equiv_coeff (fun _ => Equiv.refl _) fun x =>
      (pairWire_coeff x).trans (Raw.coeff_ofTable _ _ x).symm
  rw [← Tensor.ofRaw_eq e]
  refine Raw.Restricts.rows (Equiv.refl _) ?_
  intro s x
  change Fin a × Fin b at x
  cases s with
  | inl s =>
    by_cases h : x.2.val = 0
    · refine .inl ⟨x.1, fun i => ?_⟩
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inl s : Role) i.1 then (1 : K) else 0) *
        (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inl s : Role) i.2 then 1 else 0) =
        if x.1 = i.1 then 1 else 0
      cases s <;> simp [Raw.port, Fin.ext_iff, h]
    · refine .inr (fun i => ?_)
      change Fin a × Fin b at i
      change _ * (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inl s : Role) i.2 then (1 : K) else 0) = 0
      simp [Raw.port, Fin.ext_iff, h]
  | inr s =>
    by_cases h : x.1.val = 0
    · refine .inl ⟨x.2, fun i => ?_⟩
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inr s : Role) i.1 then (1 : K) else 0) *
        (if x.2 = Raw.port {Sum.inr true, Sum.inr false} (.inr s : Role) i.2 then 1 else 0) =
        if x.2 = i.2 then 1 else 0
      cases s <;> simp [Raw.port, Fin.ext_iff, h]
    · refine .inr (fun i => ?_)
      change Fin a × Fin b at i
      change (if x.1 = Raw.port {Sum.inl true, Sum.inl false} (.inr s : Role) i.1 then (1 : K) else 0) * _ = 0
      simp [Raw.port, Fin.ext_iff, h]

private def cut (σ : Bool) (A B : Fin a → Fin b → Fin r → K) (x : Row a b) : K :=
  ∑ j, A (x (.inl true)) (x (.inr σ)) j * B (x (.inl false)) (x (.inr (!σ))) j

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

private theorem cut_price (f : Tensor K S →+* ℝ) (hf : Monotone f) (s : Role → S)
    (σ : Bool) (A B : Fin a → Fin b → Fin r → K) (z z' : S) :
    f (Tensor.place s (Tensor.ofRaw (Raw.ofTable (leg a b) (cut σ A B)))) ≤
      f (Tensor.wire K z z' r) *
        (f (Tensor.wire K (s (.inl true)) z a) * f (Tensor.wire K (s (.inl false)) z' a) *
          (f (Tensor.wire K (s (.inr σ)) z b) * f (Tensor.wire K (s (.inr (!σ))) z' b))) := by
  let X := Raw.ofTable (leg a b) (cut σ A B)
  let G (s : Role) := s = .inl true ∨ s = .inr σ
  let c (s : Role) := if G s then z else z'
  have h : Tensor.place c (Tensor.ofRaw X) ≤ Tensor.wire K z z' r := by
    let L j (x : Row a b) := A (x (.inl true)) (x (.inr σ)) j
    let R j (x : Row a b) := B (x (.inl false)) (x (.inr (!σ))) j
    have hL j x y (h : ∀ i, G i → x i = y i) : L j x = L j y := by
      unfold L
      rw [h _ (Or.inl rfl), h _ (Or.inr rfl)]
    have hR j x y (h : ∀ i, ¬ G i → x i = y i) : R j x = R j y := by
      unfold R
      rw [h (.inl false) (by simp [G]), h (.inr (!σ)) (by cases σ <;> simp [G])]
    simpa only [Fintype.card_fin] using
      Tensor.separated_le (leg a b) (cut σ A B) G L R (fun _ => rfl) hL hR z z'
  let W := ∏ i, Tensor.wire K (c i) (s i) (Fintype.card (X.leg i))
  have hm := hf (Tensor.transport X c s)
  change f (Tensor.place s (Tensor.ofRaw X)) ≤ f (Tensor.place c (Tensor.ofRaw X) * W) at hm
  rw [map_mul] at hm
  have hW : 0 ≤ f W := by simpa using hf (Tensor.zero_le W)
  refine (hm.trans (mul_le_mul_of_nonneg_right (hf h) hW)).trans_eq ?_
  congr 1
  unfold W
  rw [map_prod, Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_bool]
  have hl (i : Bool) : Fintype.card (X.leg (.inl i)) = a := Fintype.card_fin _
  have hr (i : Bool) : Fintype.card (X.leg (.inr i)) = b := Fintype.card_fin _
  simp only [hl, hr]
  cases σ <;> simp [c, G, Tensor.wire_comm, mul_comm]

private def pairValue (f : Tensor K S →+* ℝ) (x x' y y' z z' : S) (a b r : ℕ) :=
  f (Tensor.wire K z z' r) *
    (f (Tensor.wire K x z a) * f (Tensor.wire K x' z' a) *
      (f (Tensor.wire K y z b) * f (Tensor.wire K y' z' b)))

private theorem crossing_price (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (x x' y y' z z' w w' : S) {p q : ℕ} (h : Sphere.Crossing K a b p q) :
    f (Tensor.wire K x x' a) * f (Tensor.wire K y y' b) ≤
      pairValue f x x' y y' z z' a b p + pairValue f x x' y' y w w' a b q := by
  obtain ⟨A, B, C, D, hab⟩ := h
  let s : Role → S := Sum.elim (fun i => if i then x else x') (fun j => if j then y else y')
  let V := fun i : Bool => if i then cut true A B else cut false C D
  have he (u : Row a b) : matchRow a b u = ∑ i : Bool, (1 : K) * V i u := by
    rw [Fintype.sum_bool, one_mul, one_mul]
    exact hab _ _ _ _
  have hv := Tensor.span_le (leg a b) (matchRow a b) V (fun _ => 1) he
  rw [Fintype.sum_bool] at hv
  have H := hf ((Tensor.place_mono s (crossing_pair.trans hv)).trans (Tensor.place_add_le s _ _))
  rw [Tensor.place_mul, Tensor.place_wire, Tensor.place_wire, f.map_mul, f.map_add] at H
  exact H.trans (add_le_add (cut_price f hf s true A B z z') (cut_price f hf s false C D w w'))

private theorem crossing_trim {p q a' b' : ℕ} (h : Sphere.Crossing K a b p q)
    (ha : a' ≤ a) (hb : b' ≤ b) : Sphere.Crossing K a' b' p q := by
  obtain ⟨A, B, C, D, H⟩ := h
  let L {r : ℕ} (M : Fin a → Fin b → Fin r → K) (i : Fin a') (j : Fin b') :=
    M (Fin.castLE ha i) (Fin.castLE hb j)
  refine ⟨L A, L B, L C, L D, fun i i' j j' => ?_⟩
  simpa [L] using H (Fin.castLE ha i) (Fin.castLE ha i') (Fin.castLE hb j) (Fin.castLE hb j')

private theorem log_bound {v : ℝ} (hv : 0 ≤ v) :
    let a := ⌈Real.exp v⌉₊
    v ≤ Real.log (a : ℝ) ∧ Real.log (a : ℝ) ≤ v + 1 := by
  have hp := Real.exp_pos v
  have ha := Nat.le_ceil (Real.exp v)
  constructor
  · simpa using Real.log_le_log hp ha
  · apply (Real.log_le_iff_le_exp (hp.trans_le ha)).mpr
    rw [Real.exp_add]
    have h := Nat.ceil_lt_add_one hp.le
    have h₁ := Real.add_one_le_exp v
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) hp.le
    linarith

omit [Nonempty S] in
private theorem finite_cut (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (x x' y y' z z' : S) {t u α n : ℝ} (ht : 0 ≤ t * n) (hu : 0 ≤ u * n)
    (ha : a = ⌈Real.exp (t * n)⌉₊) (hb : b = ⌈Real.exp (u * n)⌉₊)
    (hr : 0 < r) (hr' : (r : ℝ) ≤ Real.exp (α * n))
    (h : f (Tensor.wire K x x' a) * f (Tensor.wire K y y' b) ≤
      2 * pairValue f x x' y y' z z' a b r) :
    let d := Tensor.dist f
    n * (t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') - α * d z z') ≤ 5 := by
  have ha' : 0 < a := by rw [ha]; positivity
  have hb' : 0 < b := by rw [hb]; positivity
  have pos (v w : S) (m : ℕ) (hm : 0 < m) : 0 < f (Tensor.wire K v w m) := by
    rw [Tensor.price_wire f hf v w hm]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  have H := Real.log_le_log (mul_pos (pos _ _ _ ha') (pos _ _ _ hb')) h
  unfold pairValue at H
  have h₀ := pos z z' _ hr
  have h₁ := pos x z _ ha'
  have h₂ := pos x' z' _ ha'
  have h₃ := pos y z _ hb'
  have h₄ := pos y' z' _ hb'
  have h₅ := pos x x' _ ha'
  have h₆ := pos y y' _ hb'
  simp (disch := positivity) only [Real.log_mul] at H
  have L (v w : S) (m : ℕ) (hm : 0 < m) :
      Real.log (f (Tensor.wire K v w m)) = Tensor.dist f v w * Real.log m := by
    rw [Tensor.price_wire f hf v w hm, Real.log_rpow (Nat.cast_pos.mpr hm)]
  have cost (v w : S) {m : ℕ} {l : ℝ} (hl : 0 ≤ l) (hm : m = ⌈Real.exp l⌉₊) :
      Tensor.dist f v w * l ≤ Real.log (f (Tensor.wire K v w m)) ∧
      Real.log (f (Tensor.wire K v w m)) ≤ Tensor.dist f v w * l + 1 := by
    rw [L _ _ _ (by rw [hm]; positivity), hm]
    obtain ⟨hl, hu⟩ := log_bound hl
    have hpos := Tensor.dist_nonneg f hf v w
    refine ⟨mul_le_mul_of_nonneg_left hl hpos, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu hpos, Tensor.dist_le_one f hf v w]
  have h₇ : Real.log (f (Tensor.wire K z z' r)) ≤ Tensor.dist f z z' * (α * n) := by
    rw [L _ _ _ hr]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hr)).mpr hr')
      (Tensor.dist_nonneg f hf _ _)
  dsimp only
  linarith only [H, h₇, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    (cost x x' ht ha).1, (cost y y' hu hb).1, (cost x z ht ha).2,
    (cost x' z' ht ha).2, (cost y z hu hb).2, (cost y' z' hu hb).2]

theorem shifted_metric (H : Sphere.ShiftedCrossing K) (f : Tensor K S →+* ℝ)
    (hf : Monotone f) : CutBound (Tensor.dist f) := by
  intro x x' y y' z z' w w' t u α β ht hu hα hβ hquad
  by_contra! h
  let d := Tensor.dist f
  let v := t * (d x x' - d x z - d x' z') + u * (d y y' - d y z - d y' z') - α * d z z'
  let v' := t * (d x x' - d x w - d x' w') + u * (d y y' - d y w' - d y' w) - β * d w w'
  have hv : 0 < v := sub_pos.mpr h.1
  have hv' : 0 < v' := sub_pos.mpr h.2
  obtain ⟨n, a, b, p, q, hn, hp, hq, ha, hb, hp', hq', hx⟩ :=
    H t u α β ht hu hα hβ hquad (max (6 / v) (6 / v'))
  have h₁ := (div_le_iff₀ hv).mp ((le_max_left _ _).trans hn)
  have h₂ := (div_le_iff₀ hv').mp ((le_max_right _ _).trans hn)
  have hn' : 0 ≤ n := (div_pos (by norm_num : (0 : ℝ) < 6) hv).le.trans ((le_max_left _ _).trans hn)
  have ht' := mul_nonneg ht.le hn'
  have hu' := mul_nonneg hu.le hn'
  have h₃ := crossing_price f hf x x' y y' z z' w w'
    (crossing_trim hx (Nat.ceil_le.mpr ha) (Nat.ceil_le.mpr hb))
  have split (a b c : ℝ) (h : a ≤ b + c) : a ≤ 2 * b ∨ a ≤ 2 * c := by
    by_contra! he
    linarith
  rcases split _ _ _ h₃ with hl | hr
  · have hu := finite_cut f hf x x' y y' z z' ht' hu' rfl rfl hp hp' hl
    change n * v ≤ 5 at hu
    linarith
  · rw [Tensor.wire_comm K y y'] at hr
    have hu := finite_cut f hf x x' y' y w w' ht' hu' rfl rfl hq hq' hr
    dsimp only at hu
    rw [Tensor.dist_comm f y' y] at hu
    unfold v' d at h₂
    linarith only [hu, h₂]

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Integral
open Finset Polynomial

abbrev O := ↥(integralClosure ℤ (AlgebraicClosure ℚ))

private theorem root (p : Polynomial ℤ) (hp : p.Monic) (hd : 0 < p.degree) :
    ∃ x : O, aeval x p = 1 := by
  let K := AlgebraicClosure ℚ
  have hdeg : (1 : Polynomial ℤ).degree < p.degree := by simpa using hd
  have hmon := hp.sub_of_left hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero K (p - 1)
    (by rw [degree_sub_eq_left_of_degree_lt hdeg]; exact hd.ne')
  let x : O := ⟨z, p - 1, hmon, hz⟩
  refine ⟨x, ?_⟩
  apply (FaithfulSMul.algebraMap_injective O K)
  rw [← aeval_algebraMap_apply, map_one]
  change aeval z p = 1
  simpa only [map_sub, map_one, sub_eq_zero] using hz

private theorem exceptional (n : ℕ) :
    ∃ x : O, IsUnit x ∧ ∀ j : ℕ, 0 < j → j ≤ n → IsUnit (x ^ j - 1) := by
  let P : Polynomial ℤ := X * ∏ j ∈ Icc 1 n, (X ^ j - 1)
  have hP : P.Monic := monic_X.mul (monic_prod_of_monic _ _ (by
    intro j hj
    exact (monic_X.pow j).sub_of_left (by
      rw [degree_one, degree_X_pow]
      exact_mod_cast (mem_Icc.mp hj).1)))
  have hdeg : 0 < P.degree := degree_pos_of_root hP.ne_zero (show P.IsRoot 0 by simp [P, IsRoot])
  obtain ⟨a, ha⟩ := root P hP hdeg
  simp only [P, map_mul, map_prod, map_sub, map_one, map_pow, aeval_X] at ha
  refine ⟨a, isUnit_of_dvd_one ⟨_, ha.symm⟩, fun j hj hj' => ?_⟩
  apply isUnit_of_dvd_one
  apply dvd_trans (dvd_prod_of_mem (fun i => a ^ i - 1) (mem_Icc.mpr ⟨hj, hj'⟩))
  exact ⟨a, by rw [mul_comm]; exact ha.symm⟩

theorem nodes (n : ℕ) : ∃ x : O, IsUnit x ∧
    IsUnit (Matrix.vandermonde (fun i : Fin n => x ^ i.val)).det := by
  obtain ⟨x, hx, he⟩ := exceptional n
  refine ⟨x, hx, ?_⟩
  rw [Matrix.det_vandermonde]
  apply IsUnit.prod_iff.mpr
  intro i _
  apply IsUnit.prod_iff.mpr
  intro j hj
  have hij : i < j := mem_Ioi.mp hj
  rw [show x ^ j.val - x ^ i.val = x ^ i.val * (x ^ (j.val - i.val) - 1) by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hij.le]]
  exact (hx.pow _).mul (he _ (by omega) (by omega))

end OAI.LinearAlgebra.MatrixExponent.Integral
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Integral

variable {A F : Type*} [CommRing A] [Field F] {i j k m : ℕ} {a b c s : ℝ}

theorem Build.map {R : Type*} [CommRing R] {S T : Set A} {U : Set R} (h : Build S m T) (f : A →+* R)
    (hu : ∀ x ∈ S, f x ∈ U) : ∃ V, Build U m V ∧ ∀ x ∈ T, f x ∈ V := by
  induction h with
  | nil => exact ⟨U, .nil, hu⟩
  | add _ hx hy ih =>
    obtain ⟨V, h, hV⟩ := ih
    exact ⟨_, h.add (hV _ hx) (hV _ hy), by simpa only [Set.forall_mem_insert, map_add] using
      ⟨Set.mem_insert _ _, fun x hx => Set.mem_insert_of_mem _ (hV x hx)⟩⟩
  | sub _ hx hy ih =>
    obtain ⟨V, h, hV⟩ := ih
    exact ⟨_, h.sub (hV _ hx) (hV _ hy), by simpa only [Set.forall_mem_insert, map_sub] using
      ⟨Set.mem_insert _ _, fun x hx => Set.mem_insert_of_mem _ (hV x hx)⟩⟩
  | mul _ hx hy ih =>
    obtain ⟨V, h, hV⟩ := ih
    exact ⟨_, h.mul (hV _ hx) (hV _ hy), by simpa only [Set.forall_mem_insert, map_mul] using
      ⟨Set.mem_insert _ _, fun x hx => Set.mem_insert_of_mem _ (hV x hx)⟩⟩

theorem Build.embed {S T : Set F} (h : Build S m T) : MatrixExponent.Build S m T := by
  induction h with
  | nil => exact .nil
  | add _ hx hy ih => exact ih.add hx hy
  | sub _ hx hy ih => exact ih.sub hx hy
  | mul _ hx hy ih => exact ih.mul hx hy

theorem Computes.field (h : Computes A i j k m) (f : A →+* F) : Rectangle.Computes F i j k m := by
  let g := MvPolynomial.eval₂Hom ((algebraMap F (Rectangle.Rat F i j k)).comp f) (Rectangle.input F)
  have he (u : Var i j k) : g (input A u) = Rectangle.input F u := by simp [g, input]
  obtain ⟨T, hT, ho⟩ := h
  obtain ⟨V, hV, hf⟩ := hT.map (U := Rectangle.initial F i j k) g (by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · left
      exact ⟨f x, by simp [g]⟩
    · right
      exact ⟨x, (he _).symm⟩)
  refine ⟨V, hV.embed, fun p => ?_⟩
  simpa only [output, Rectangle.output, map_sum, map_mul, he] using hf _ (ho p)

theorem Admissible.field (h : Admissible A a b c s) (f : A →+* F) : Rectangle.Admissible F a b c s := by
  intro ε hε
  obtain ⟨C, hC, hf⟩ := h ε hε
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨m, hm, hcost⟩ := hf n hn
  exact ⟨m, hm.field f, hcost⟩

end OAI.LinearAlgebra.MatrixExponent.Integral
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] {i j k r d e f : ℕ}

def joinPos (z : Pos i j) (p : Pos d e) : Pos (i * d) (j * e) :=
  (finProdFinEquiv (z.1, p.1), finProdFinEquiv (z.2, p.2))

def mm (X : Pos i k → K) (Y : Pos k j → K) (p : Pos i j) : K :=
  ∑ l, X (p.1, l) * Y (l, p.2)

def linBlock (a : Pos i j → F) (X : Pos (i * d) (j * e) → K) (p : Pos d e) : K :=
  ∑ z, algebraMap F K (a z) * X (joinPos z p)

private theorem eval_formula (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F)
    (c : Fin r → Pos i j → F) (h : ∀ x y z, ∑ l, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0)
    (v : Pos i k → K) (w : Pos k j → K) (z : Pos i j) :
    ∑ l, algebraMap F K (c l z) *
      ((∑ x, algebraMap F K (a l x) * v x) * (∑ y, algebraMap F K (b l y) * w y)) =
      mm v w z := by
  classical
  calc
    _ = ∑ l, ∑ x, ∑ y, algebraMap F K (a l x * b l y * c l z) * v x * w y := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum, map_mul, mul_comm, mul_left_comm]
    _ = ∑ x, ∑ y, algebraMap F K (∑ l, a l x * b l y * c l z) * v x * w y := by
      simp only [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = mm v w z := by
      simp [h, apply_ite, ite_mul, ite_and, Fintype.sum_prod_type, Finset.sum_ite_irrel, mm]

theorem block_formula (h : Integral.Rank F i j k r) :
    ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
      ∀ (X : Pos (i * d) (k * f) → K) (Y : Pos (k * f) (j * e) → K)
        (z : Pos i j) (p : Pos d e),
      mm X Y (joinPos z p) =
        ∑ l, algebraMap F K (c l z) * mm (linBlock (a l) X) (linBlock (b l) Y) p := by
  obtain ⟨a, b, c, habc⟩ := h
  refine ⟨a, b, c, ?_⟩
  intro X Y z p
  simp only [mm, Finset.mul_sum]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact (eval_formula a b c habc (fun x => X (joinPos x (p.1, l)))
    (fun y => Y (joinPos y (l, p.2))) z).symm

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n r d : ℕ}

abbrev joinPos (z : Pos n) (p : Pos d) : Pos (n * d) := Rectangle.joinPos z p

abbrev mm (X Y : Pos n → K) (p : Pos n) : K := Rectangle.mm X Y p

abbrev linBlock (a : Pos n → F) (X : Pos (n * d) → K) (p : Pos d) : K :=
  Rectangle.linBlock a X p

theorem block_formula (h : RankLE F n r) :
    ∃ a b c : Fin r → Pos n → F, ∀ (X Y : Pos (n * d) → K) (z : Pos n) (p : Pos d),
      mm X Y (joinPos z p) =
        ∑ i, algebraMap F K (c i z) * mm (linBlock (a i) X) (linBlock (b i) Y) p :=
  Rectangle.block_formula h

end OAI.LinearAlgebra.MatrixExponent
end
end
