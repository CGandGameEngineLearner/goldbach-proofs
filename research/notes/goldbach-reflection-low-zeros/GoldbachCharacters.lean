module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Character projection and the signed spatial weight

These are finite identities. No theorem about zeros of an L-function
or their off-diagonal correlations is included as a formal conclusion.
-/

@[expose] public section
namespace GoldbachCharacters
open Finset
section
variable (R : Type*) [CommRing R] [IsDomain R] {N : ℕ} [NeZero N]
  [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod N)ˣ)]

/-- A Dirichlet character at the inverse of a unit gives the dual factor. -/
theorem reflection_kernel {b : ZMod N} (hb : IsUnit b) (a : ZMod N) :
    (∑ χ : DirichletCharacter R N, χ (-1) * χ a * χ (b⁻¹)) =
      if b = -a then (N.totient : R) else 0 := by
  calc
    _ = ∑ χ : DirichletCharacter R N, χ (b⁻¹) * χ (-a) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [← map_mul, neg_one_mul, mul_comm]
    _ = _ := DirichletCharacter.sum_char_inv_mul_char_eq R hb (-a)

/-- A finite bilinear sum over the whole dual group, with arbitrary coefficients. -/
theorem reflection_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ZMod N) (b : κ → ZMod N) (A : ι → R) (B : κ → R)
    (hb : ∀ j ∈ t, IsUnit (b j)) :
    (∑ χ : DirichletCharacter R N, χ (-1) *
        (∑ i ∈ s, A i * χ (a i)) * (∑ j ∈ t, B j * χ ((b j)⁻¹))) =
      (N.totient : R) * ∑ i ∈ s, ∑ j ∈ t, if b j = -a i then A i * B j else 0 := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (∑ χ : DirichletCharacter R N, χ (-1) * χ (a i) * χ ((b j)⁻¹)) *
        (A i * B j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by
      rw [reflection_kernel R (hb j hj)]
      by_cases h : b j = -a i <;> simp [h]

end

/-- The indexing type can distinguish multiple copies at the same ordinate.
    Exactly one index is extracted for each row. -/
theorem one_match {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (partner : ι → ι) (x y a : ι → R) (scale : R)
    (hin : ∀ i ∈ s, partner i ∈ s)
    (hmatch : ∀ i ∈ s, x i * y (partner i) = scale * a i) :
    (∑ i ∈ s, x i) * (∑ j ∈ s, y j) =
      scale * (∑ i ∈ s, a i) +
      ∑ i ∈ s, ∑ j ∈ s.erase (partner i), x i * y j := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, ← hmatch i hi]
  exact (Finset.add_sum_erase _ _ (hin i hi)).symm

noncomputable section

def side (x : ℝ) : ℝ := 1-16*(x-1/2)^2

def factor (x y : ℝ) : ℝ := 1-4*(x+y-1)^2-4*(x-y)^2

theorem symmetrize (x y : ℝ) :
    (side x + side y)/2 = factor x y := by
  unfold side factor
  ring

theorem higher_multiples {x y : ℝ} (h : 2 ≤ x+y) :
    factor x y ≤ -3 := by
  unfold factor
  have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y by linarith)
  nlinarith [sq_nonneg (x-y)]

theorem detects_central {x y : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hs : x+y = k) (hp : 0 < factor x y) :
    k = 1 ∧ 1/4 < x ∧ x < 3/4 ∧ 1/4 < y ∧ y < 3/4 := by
  have hk' : k = 1 := by
    by_contra h
    have h2 : 2 ≤ k := by omega
    have hh : 2 ≤ x+y := by rw [hs]; exact_mod_cast h2
    linarith [higher_multiples hh]
  rw [hk', Nat.cast_one] at hs
  unfold factor at hp
  have h1 : x-y < 1/2 := by
    by_contra! h
    nlinarith [sq_nonneg (x-y-1/2),sq_nonneg (x+y-1)]
  have h2 : -(1/2) < x-y := by
    by_contra! h
    nlinarith [sq_nonneg (x-y+1/2),sq_nonneg (x+y-1)]
  exact ⟨hk',by linarith,by linarith,by linarith,by linarith⟩

theorem room {P diag off err mass : ℝ}
    (hp : 84/100 ≤ P) (hd : diag ≤ 271/1000) (ho : off ≤ 55/100)
    (he : err ≤ 1/2000) (hl : P - diag - off - err ≤ 3700 * mass) :
    1/200000 ≤ mass := by
  linarith

/-- Quantitative conclusion for the moving positive weight. -/
theorem low_room {ratio diag off err mass : ℝ}
    (hr : 0 ≤ ratio) (hhalf : ratio ≤ 1/2)
    (hd : diag ≤ 10465/10000) (ho : off ≤ 73/100)
    (he : err ≤ 3/10000)
    (hl : 1 - ratio/2*diag - off - err ≤ 4 * mass) :
    1/500 ≤ mass := by
  have h := mul_le_mul_of_nonneg_left hd hr
  linarith

end
end GoldbachCharacters

#print axioms GoldbachCharacters.reflection_kernel
#print axioms GoldbachCharacters.reflection_sum
#print axioms GoldbachCharacters.one_match
#print axioms GoldbachCharacters.symmetrize
#print axioms GoldbachCharacters.higher_multiples
#print axioms GoldbachCharacters.detects_central
#print axioms GoldbachCharacters.room
#print axioms GoldbachCharacters.low_room
