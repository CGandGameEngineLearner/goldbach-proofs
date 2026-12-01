import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# The minus kernel of a permutation module for an involution with a fixed point

Let `c` be an involution of a type `Ω` and `A` an additive commutative group without `2`-torsion.
On the finitely supported functions `Ω →₀ A` (the permutation module of `Ω` with coefficients in
`A`) the involution acts by `(c • x) ω = x (c ω)`.

* `New.OddPart.exists_sub_conj_eq_of_add_conj_eq_zero`: if `c` has a fixed point, every `x` with
  `x + c • x = 0` is `y - c • y` for some `y` of total sum `0`.
* `New.OddPart.add_conj_eq_zero_iff_exists_sub_conj`: the corresponding equivalence.

In the notation of Dasgupta–Kakde–Silliman–Wang, *The Brumer–Stark conjecture over `ℤ`*
(arXiv:2310.16399v1), §4: for a CM extension `H / F` with complex conjugation `c`, and a finite set
`Σ` of places of `F` containing a real place, let `Y` be the free module on the places of `H` above
`Σ` and `X = ker (Y → ℤ)` the divisors of degree `0`. The first theorem says that
`Ĥ⁻¹(⟨c⟩, X) = Tor₁^{ℤ[G]}(X, ℤ[G]/(1 + c)) = 0` (their Lemma 4.8 identifies the two groups): a place
above a real place is fixed by `c`. Under their condition (A) (every finite place ramified in `H`
lies in `Σ ∪ Σ'`) the module `X` is exactly this one (their Lemma 4.5), so the sequence
`0 → Cl_Σ^{Σ'}(H) → ∇_Σ^{Σ'}(H) → X → 0` stays left exact after passing to the quotients by `1 + c`.
This is the step cited in the statement of `New.OddPart.LocalizedAnnihilationStatement`
(`New/Congruences/FirstOrder/OddClasses.lean`). The statement needs no number theory and is proved
here for any involution; coefficients `ℤ` and `ℤ_[2]` are the cases used.
-/

namespace New.OddPart

open Finsupp

variable {Ω A : Type*} [AddCommGroup A]

/-- Let `c` be an involution of `Ω` with a fixed point `ω₀`, and let `A` have no `2`-torsion. If
`x : Ω →₀ A` satisfies `x ω + x (c ω) = 0` for all `ω`, then there is `y : Ω →₀ A` of total sum `0`
with `x ω = y ω - y (c ω)` for all `ω`. -/
theorem exists_sub_conj_eq_of_add_conj_eq_zero (h2 : ∀ a : A, a + a = 0 → a = 0)
    {c : Ω → Ω} (hc : Function.Involutive c) {ω₀ : Ω} (hω₀ : c ω₀ = ω₀)
    (x : Ω →₀ A) (hx : ∀ ω, x ω + x (c ω) = 0) :
    ∃ y : Ω →₀ A, (y.sum fun _ a ↦ a) = 0 ∧ ∀ ω, x ω = y ω - y (c ω) := by
  classical
  -- Choose one point in each orbit of length two: the smaller one for some linear order.
  let : LinearOrder Ω := linearOrderOfSTO WellOrderingRel
  set y' : Ω →₀ A := x.filter fun ω ↦ ω < c ω with hy'
  set t : A := y'.sum fun _ a ↦ a with ht
  have h_key (ω : Ω) : y' ω - y' (c ω) = x ω := by
    rw [hy', filter_apply, filter_apply, hc ω]
    rcases lt_trichotomy ω (c ω) with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.asymm, sub_zero]
    · have hω : x ω = 0 := h2 _ (by simpa [← h] using hx ω)
      rw [ite_eq_right (by rw [← h]; exact lt_irrefl ω), ite_eq_right (by rw [← h]; exact lt_irrefl ω),
        sub_zero, hω]
    · rw [ite_eq_right h.asymm, ite_eq_left h, zero_sub]
      exact (eq_neg_of_add_eq_zero_left (hx ω)).symm
  have h_single (ω : Ω) : single ω₀ t ω = single ω₀ t (c ω) := by
    by_cases h : ω₀ = ω
    · have h' : ω₀ = c ω := by rw [← h, hω₀]
      rw [single_apply, single_apply, ite_eq_left h, ite_eq_left h']
    · have h' : ω₀ ≠ c ω := fun h' ↦ h (by rw [← hc ω, ← h', hω₀])
      rw [single_apply, single_apply, ite_eq_right h, ite_eq_right h']
  refine ⟨y' - single ω₀ t, ?_, fun ω ↦ ?_⟩
  · rw [sum_sub_index fun _ _ _ ↦ rfl, sum_single_index rfl]
    exact sub_self t
  · rw [Finsupp.sub_apply, Finsupp.sub_apply, h_single ω, sub_sub_sub_cancel_right, h_key ω]

/-- For an involution `c` of `Ω` with a fixed point and coefficients without `2`-torsion:
`x + c • x = 0` holds if and only if `x = y - c • y` for some `y` of total sum `0`. -/
theorem add_conj_eq_zero_iff_exists_sub_conj (h2 : ∀ a : A, a + a = 0 → a = 0)
    {c : Ω → Ω} (hc : Function.Involutive c) {ω₀ : Ω} (hω₀ : c ω₀ = ω₀) (x : Ω →₀ A) :
    (∀ ω, x ω + x (c ω) = 0) ↔
      ∃ y : Ω →₀ A, (y.sum fun _ a ↦ a) = 0 ∧ ∀ ω, x ω = y ω - y (c ω) := by
  refine ⟨exists_sub_conj_eq_of_add_conj_eq_zero h2 hc hω₀ x, ?_⟩
  rintro ⟨y, -, hy⟩ ω
  rw [hy ω, hy (c ω), hc ω, sub_add_sub_cancel, sub_self]

/-- The case of integer coefficients: for an involution `c` of `Ω` with a fixed point, every
`x : Ω →₀ ℤ` with `x ω + x (c ω) = 0` for all `ω` is `ω ↦ y ω - y (c ω)` for some `y : Ω →₀ ℤ` of
total sum `0`. -/
theorem exists_sub_conj_eq_of_add_conj_eq_zero_int
    {c : Ω → Ω} (hc : Function.Involutive c) {ω₀ : Ω} (hω₀ : c ω₀ = ω₀)
    (x : Ω →₀ ℤ) (hx : ∀ ω, x ω + x (c ω) = 0) :
    ∃ y : Ω →₀ ℤ, (y.sum fun _ a ↦ a) = 0 ∧ ∀ ω, x ω = y ω - y (c ω) :=
  exists_sub_conj_eq_of_add_conj_eq_zero (fun a ha ↦ by omega) hc hω₀ x hx

end New.OddPart
