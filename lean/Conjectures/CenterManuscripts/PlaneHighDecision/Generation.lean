import Conjectures.CenterManuscripts.PlaneHighDecision.Smooth
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def dimensionOne (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ x : F, Transcendental K x → ∀ z : F, IsAlgebraic K⟮x⟯ z

theorem regular_adjoin (K : Type*) [Field K] [Algebra K F] (t z : F) :
    regular K t z ↔ IsIntegral (Algebra.adjoin K ({t} : Set F)) z := by
  have he : chart K t = (Algebra.adjoin K ({t} : Set F)).toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, Set.union_comm, Set.singleton_union]
    rfl
  rw [regular_iff, he]
  rfl

theorem clear_over (h : dimensionOne K F) {x : F} (hx : Transcendental K x) (z : F) :
    ∃ p : K[X], aeval x p ≠ 0 ∧ regular K x (aeval x p * z) := by
  obtain ⟨q, hq, he⟩ := IntermediateField.isAlgebraic_adjoin_iff.mp (h x hx z)
  have hi := isIntegral_leadingCoeff_smul q z he
  obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval K x q.leadingCoeff
  refine ⟨p, ?_, ?_⟩
  · rw [hp]
    exact fun hz => leadingCoeff_ne_zero.mpr hq (Subtype.ext hz)
  · rw [hp, regular_adjoin]
    exact hi

namespace SimplePole

variable (P : SimplePole K F)

theorem covers_of_leading [IsAlgClosed K] (L : IntermediateField K F)
    (hzero : ∀ z ∈ P.S, P.limit 1 z → z ∈ L)
    (hgen : ∀ n : ℕ, 0 < n → ∃ x ∈ L, P.leading n x)
    (n : ℕ) {z : F} (hs : z ∈ P.S) (hz : P.limit n z) : z ∈ L := by
  induction n generalizing z with
  | zero =>
    obtain ⟨c, rfl⟩ := constant_of_regular (show regular K P.t z from hz) hs
    exact L.algebraMap_mem c
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact hzero _ hs hz
    obtain ⟨x, hx, hx'⟩ := hgen n (Nat.pos_of_ne_zero hn)
    obtain ⟨c, hc, hh⟩ := P.lower hx' hz hs
    simpa only [sub_add_cancel] using L.add_mem (ih hc hh) (L.mul_mem (L.algebraMap_mem c) hx)

theorem powers_mem {x : F} {n : ℕ} (hx : P.leading n x) (p : K[X]) :
    ∃ m : ℕ, P.limit m (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact ⟨0, P.R.algebraMap_mem c⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨k, hk⟩ := hq
    rw [map_add]
    refine ⟨m + k, P.plus (P.up hm k) ?_⟩
    rw [add_comm]
    exact P.up hk m
  | monomial n c ih =>
    obtain ⟨m, hm⟩ := ih
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ⟨_, P.times hm (P.bound_of_leading hx)⟩

theorem generates (h : dimensionOne K F) {x : F} {n : ℕ} (hx : P.leading n x)
    (L : IntermediateField K F) (hxL : x ∈ L)
    (hgen : ∀ m : ℕ, ∀ z ∈ P.S, P.limit m z → z ∈ L) :
    L = ⊤ := by
  have mem_eval (v : F) (hv : v ∈ L) (p : K[X]) : aeval v p ∈ L :=
    (show Algebra.adjoin K ({v} : Set F) ≤ L.toSubalgebra from
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hv)) (aeval_mem_adjoin_singleton K v)
  have ha (a : F) (hr : regular K P.t a) : a ∈ L := by
    obtain ⟨p, hp, he⟩ := clear_over h (P.leading_transcendental hx) a
    obtain ⟨m, hm⟩ := P.powers_mem hx p
    have hs : aeval x p * a ∈ P.S := by
      intro V hK ht
      exact he V hK ((show regular K P.t⁻¹ x from hx.1) V hK ht)
    have hh := hgen m _ hs (P.times_base hm hr)
    simpa only [mul_div_cancel_left₀ _ hp] using L.div_mem hh (mem_eval _ hxL p)
  apply top_unique
  intro a _
  obtain ⟨q, hq, he⟩ := clear_over h P.tr a
  have htL := ha P.t (fun _ _ ht => ht)
  simpa only [mul_div_cancel_left₀ _ hq] using L.div_mem (ha _ he) (mem_eval _ htL q)

theorem generates_one [IsAlgClosed K] (h : dimensionOne K F) {x : F} (hx : P.leading 0 x)
    (L : IntermediateField K F) (hl : x ∈ L) : L = ⊤ := by
  apply P.generates h hx L hl
  intro m z hs hz
  apply P.covers_of_leading L _ _ m hs hz
  · intro a ha hh
    obtain ⟨c, hc, he⟩ := P.lower hx hh ha
    obtain ⟨d, hd⟩ := constant_of_regular (show regular K P.t _ from he) hc
    rw [show a = algebraMap K F d + algebraMap K F c * x by rw [hd, sub_add_cancel]]
    exact L.add_mem (L.algebraMap_mem _) (L.mul_mem (L.algebraMap_mem _) hl)
  · intro n hn
    clear hn
    induction n with
    | zero => exact ⟨x, hl, hx⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      exact ⟨y * x, L.mul_mem hy hl, P.product hy' hx⟩

theorem generates_two [IsAlgClosed K] (h : dimensionOne K F) (hg : ¬∃ x, P.leading 0 x)
    {x y : F} (hx : P.leading 1 x) (hy : P.leading 2 y)
    (L : IntermediateField K F) (hl : x ∈ L) (hk : y ∈ L) : L = ⊤ := by
  apply P.generates h hx L hl
  intro m z hs hz
  apply P.covers_of_leading L _ _ m hs hz
  · intro a ha hh
    obtain ⟨c, rfl⟩ := P.first_gap hg ha hh
    exact L.algebraMap_mem c
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases h₁ : n = 1
      · subst n
        exact ⟨_, hl, hx⟩
      by_cases h₂ : n = 2
      · subst n
        exact ⟨_, hk, hy⟩
      obtain ⟨v, hv, hv'⟩ := ih (n - 2) (by omega) (by omega)
      refine ⟨v * x, L.mul_mem hv hl, ?_⟩
      convert P.product hv' hx using 1
      omega

end SimplePole
end Conjectures.CenterManuscripts.PlaneHighAux
