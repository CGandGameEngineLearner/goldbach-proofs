import Conjectures.CenterManuscripts.GoelMatrixDecision.K02Complex

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Size Recurrence
open scoped Classical

theorem torsion_rev {x y : ℂ} (h : IsOfFinOrder (x / y)) : IsOfFinOrder (y / x) := by
  obtain ⟨n, hn, z⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← inv_div, inv_pow, z, inv_one]⟩

theorem torsion_trans {x y z : ℂ} (hy : y ≠ 0)
    (h : IsOfFinOrder (x / y)) (e : IsOfFinOrder (y / z)) : IsOfFinOrder (x / z) := by
  simpa only [div_mul_div_cancel₀ hy] using h.mul e

theorem torsion_one {x : ℂ} (hx : x ≠ 0) : IsOfFinOrder (x / x) := by simp [hx]

variable {s t k n m p q M N : ℕ} {r l : ℤ}
  {τ : GrowthScale} {α : ℂ} {β a : Fin s → ℂ}

theorem single_term (card : s + 1 ≤ τ.dim t)
    (ha : ∀ i, a i ∈ smallPolyRoots (τ t) (integersUpTo M))
    (hβ : ∀ i, β i ∈ smallPolyRoots (τ t) ∅) (hb : ∀ i, β i ≠ 0)
    (nd : IsNondegenerate β)
    (hα : α ∈ smallPolyRoots (τ t) ∅) (ne : α ≠ 0) (inf : ¬IsOfFinOrder α)
    (hp : p ≠ 0) (hn : (n : ℤ) = (k : ℤ) * p + r)
    (hm : (m : ℤ) = (k : ℤ) * q + l)
    (hr : r.natAbs ≤ N) (hl : l.natAbs ≤ N) (hM : Nat.log 2 M ≤ N)
    (large : slopeCost τ t * (N + 1) ≤ k)
    (eq : α ^ n = ∑ i, a i * β i ^ m) :
    q ≠ 0 ∧ ∃ j, IsOfFinOrder (β j ^ q / α ^ p) ∧ α ^ n = a j * β j ^ m := by
  classical
  let c := Option.elim' (-1) a
  let b := Option.elim' α β
  let e := Option.elim' n (fun _ : Fin s ↦ m)
  let f := Option.elim' p (fun _ : Fin s ↦ q)
  let d := Option.elim' r (fun _ : Fin s ↦ l)
  have hc (i) : c i ∈ smallPolyRoots (τ t) (integersUpTo M) := by
    cases i with
    | none => exact neg_mem_smallPolyRoots one_mem_smallPolyRoots
    | some j => exact ha j
  have vanish : ∑ i, c i * b i ^ e i = 0 := by
    simp [Fintype.sum_option, c, b, e, Option.elim', ← eq]
  have sum := complex_grouped (u := e) (p := f) (r := d) (b := b) (by simpa using card)
    hc (by rintro (_|j); exact hα; exact hβ j) (by rintro (_|j); exact ne; exact hb j)
    (by rintro (_|j); exact hn; exact hm) (by rintro (_|j); exact hr; exact hl)
    hM large vanish none
  have onlyMatch :
      α ^ n = ∑ j with IsOfFinOrder (β j ^ q / α ^ p), a j * β j ^ m := by
    rw [Finset.sum_filter, Fintype.sum_option] at sum
    change (if IsOfFinOrder (α ^ p / α ^ p) then (-1 : ℂ) * α ^ n else 0) +
      (∑ j, if IsOfFinOrder (β j ^ q / α ^ p) then a j * β j ^ m else 0) = 0 at sum
    rw [ite_eq_left (torsion_one (pow_ne_zero _ ne)), neg_one_mul, neg_add_eq_zero,
        ← Finset.sum_filter] at sum
    exact sum
  obtain ⟨j, hj, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (onlyMatch.symm.trans_ne (pow_ne_zero _ ne))
  have rel := (mem_filter.1 hj).2
  have nz : q ≠ 0 := by
    rintro rfl
    apply inf
    have h := torsion_rev rel
    rw [pow_zero, div_one] at h
    exact h.of_pow hp
  refine ⟨nz, j, rel, onlyMatch.trans (sum_eq_single_of_mem j hj fun i hi h ↦ ?_)⟩
  have hh := torsion_trans (pow_ne_zero _ ne) (mem_filter.1 hi).2 (torsion_rev rel)
  rw [← div_pow] at hh
  exact False.elim (h (nd i j (hh.of_pow nz)))
end OrbitMeet
