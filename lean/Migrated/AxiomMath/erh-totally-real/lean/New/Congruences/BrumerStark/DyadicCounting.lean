import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The two elementary counts at the prime `2` in "inclusion implies equality"

Team T1 (Brumer–Stark conclusions), dyadic statement.  Dasgupta–Kakde–Silliman–Wang
(arXiv 2310.16399), proof of Lemma 2.12 (the divisibility (36) is an equality): besides the
analytic class number formula for `H / H⁺` the proof uses two counts, which are where the
powers of `2` are matched.

* `card_ker_eq_card_quotient_range`: for an endomorphism `f` of a finite abelian group the kernel
  and the cokernel have the same number of elements.  With `f = 1 + c` on
  `Cl_{Σ_c}^{Σ'}(H)` this is `# Cl^- = # Cl_-` (the last display of the proof).
* `card_degreeZero_quotient_two`: for a finite nonempty set `Ω` the group `X` of functions
  `Ω → ℤ` of sum zero has `# (X / 2X) = 2 ^ (# Ω - 1)`.  For `Ω` the set of places of `H` above
  `Σ_c` (on which the complex conjugation acts trivially, so that `1 + c = 2` on `X`) this is
  display (40) of the source, `# (X_{Σ_c, H})_- = 2 ^ (#(Σ_c)_H - 1)`; the same power of `2` is
  the ratio of the regulators of `H` and `H⁺`.

Next consumer: the dyadic form of the class number identity (node H5 of the map), in the proof of
`Fitt (∇_-) = (Θ)` from the inclusion.
-/

namespace New.BrumerStark

/-- The kernel and the cokernel of an endomorphism of a finite abelian group have the same
number of elements. -/
theorem card_ker_eq_card_quotient_range {A : Type*} [AddCommGroup A] [Finite A] (f : A →+ A) :
    Nat.card f.ker = Nat.card (A ⧸ f.range) := by
  have h1 : Nat.card A = Nat.card (A ⧸ f.ker) * Nat.card f.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h2 : Nat.card A = Nat.card (A ⧸ f.range) * Nat.card f.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have h3 : Nat.card (A ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [h3] at h1
  have : Nat.card f.range * Nat.card f.ker = Nat.card f.range * Nat.card (A ⧸ f.range) := by
    rw [← h1, h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hpos this

variable (Ω : Type*) [Fintype Ω]

/-- The functions `Ω → ℤ` of sum zero. -/
def degreeZero : AddSubgroup (Ω → ℤ) where
  carrier := {x | ∑ ω, x ω = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib] at *
    rw [ha, neg_zero]

variable {Ω}

lemma mem_degreeZero {x : Ω → ℤ} : x ∈ degreeZero Ω ↔ ∑ ω, x ω = 0 := Iff.rfl

/-- Multiplication by `2` on the degree-zero functions. -/
def doubling (Ω : Type*) [Fintype Ω] : degreeZero Ω →+ degreeZero Ω where
  toFun x := x + x
  map_zero' := by simp
  map_add' x y := by abel

/-- `# (X / 2X) = 2 ^ (# Ω - 1)` for the degree-zero functions `X` on a nonempty finite set. -/
theorem card_degreeZero_quotient_two [Nonempty Ω] :
    Nat.card (degreeZero Ω ⧸ (doubling Ω).range) = 2 ^ (Fintype.card Ω - 1) := by
  classical
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  -- reduction modulo 2 of the values away from `ω₀`
  let g : degreeZero Ω →+ ({ω // ω ≠ ω₀} → ZMod 2) :=
    { toFun := fun x ω ↦ ((x.1 ω.1 : ℤ) : ZMod 2)
      map_zero' := by funext ω; simp
      map_add' := fun x y ↦ by funext ω; simp }
  have hsum : ∀ x : Ω → ℤ, ∑ ω, x ω = x ω₀ + ∑ ω : {ω // ω ≠ ω₀}, x ω.1 := by
    intro x
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ ω₀)]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.erase ω₀) (by simp) x]
  have hsurj : Function.Surjective g := by
    intro y
    let x : Ω → ℤ := fun ω ↦ if h : ω = ω₀ then -∑ ω' : {ω // ω ≠ ω₀}, (y ω').val
      else ((y ⟨ω, h⟩).val : ℤ)
    have hx : x ∈ degreeZero Ω := by
      rw [mem_degreeZero, hsum]
      have h1 : x ω₀ = -∑ ω' : {ω // ω ≠ ω₀}, ((y ω').val : ℤ) := by simp [x]
      have h2 : ∀ ω : {ω // ω ≠ ω₀}, x ω.1 = ((y ω).val : ℤ) := fun ω ↦ by simp [x, ω.2]
      rw [h1, Finset.sum_congr rfl fun ω _ ↦ h2 ω, neg_add_cancel]
    refine ⟨⟨x, hx⟩, ?_⟩
    funext ω
    show ((x ω.1 : ℤ) : ZMod 2) = y ω
    simp [x, ω.2]
  have hker : g.ker = (doubling Ω).range := by
    ext x
    constructor
    · intro hx
      have hev : ∀ ω : {ω // ω ≠ ω₀}, (2 : ℤ) ∣ x.1 ω.1 := fun ω ↦ by
        have := congrFun hx ω
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
      have h0 : (2 : ℤ) ∣ x.1 ω₀ := by
        have := mem_degreeZero.1 x.2
        rw [hsum] at this
        have h1 : x.1 ω₀ = -∑ ω : {ω // ω ≠ ω₀}, x.1 ω.1 := by linarith
        rw [h1]
        exact (Finset.dvd_sum fun ω _ ↦ hev ω).neg_right
      have hall : ∀ ω, (2 : ℤ) ∣ x.1 ω := fun ω ↦ by
        by_cases h : ω = ω₀
        · rw [h]; exact h0
        · exact hev ⟨ω, h⟩
      choose y hy using hall
      have hy0 : y ∈ degreeZero Ω := by
        have h1 := mem_degreeZero.1 x.2
        rw [Finset.sum_congr rfl fun ω _ ↦ hy ω, ← Finset.mul_sum] at h1
        rw [mem_degreeZero]
        omega
      refine ⟨⟨y, hy0⟩, Subtype.ext ?_⟩
      funext ω
      show y ω + y ω = x.1 ω
      rw [hy ω]
      ring
    · rintro ⟨y, rfl⟩
      funext ω
      show (((y.1 + y.1) ω.1 : ℤ) : ZMod 2) = 0
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2)]
      exact ⟨y.1 ω.1, by simp [two_mul]⟩
  rw [← hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hsurj).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

end New.BrumerStark
