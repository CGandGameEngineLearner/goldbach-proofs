import Lib.Shimura.WeakNeron.TorsionDegree.RationalDegree

/-! # Function-field degree of a dominant rational self-map -/

noncomputable section

open MvPolynomial
open scoped nonZeroDivisors

namespace New.WeakNeron.TorsionDegree

/-- A rational self-map of an integral affine chart of dimension `g`, represented
by polynomials of degree at most `q` with a common denominator of the same degree,
has function-field degree at most `q^g`. Clearing a common denominator puts a basis
over the image of the map inside the coordinate algebra. -/
theorem functionField_degree_le {k L : Type} [Field k] [Field L] [Algebra k L]
    {m g q : ℕ} (r : Fin m → L) (e : L →ₐ[k] L) [FiniteDimensional e.fieldRange L]
    [IsFractionRing (aeval r : MvPolynomial (Fin m) k →ₐ[k] L).range L]
    (hg : Algebra.trdeg k (aeval r : MvPolynomial (Fin m) k →ₐ[k] L).range = g)
    (hq : 1 ≤ q) {H : L} (hH₀ : H ≠ 0) (hH : H ∈ coordinateSpace k r q)
    (hr : ∀ i, H * e (r i) ∈ coordinateSpace k r q) :
    Module.finrank e.fieldRange L ≤ q^g := by
  classical
  let A := (aeval r : MvPolynomial (Fin m) k →ₐ[k] L).range
  let v := Module.finBasis e.fieldRange L
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) v
  choose b hb using hs
  have hs0 : (s.1 : L) ≠ 0 := by
    change algebraMap A L s.1 ≠ 0
    exact map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective A L) s.2
  choose P hP using fun i ↦ (b i).2
  let a := ∑ i, (P i).totalDegree
  have hbdeg (i) : (b i : L) ∈ coordinateSpace k r a := by
    exact ⟨P i, (mem_restrictTotalDegree _ _ _).2 (Finset.single_le_sum (f := fun j ↦ (P j).totalDegree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)), hP i⟩
  apply card_independent_le_of_coordinate_degrees r hg hq e hH₀ hH hr (fun i ↦ (b i : L)) hbdeg
  intro c eqn i
  let w (j) : e.fieldRange := ⟨e (c j), ⟨c j,rfl⟩⟩
  have zero : ∑ j, w j • v j = 0 := by
    suffices h : (s.1 : L) * ∑ j, w j • v j = 0 from (mul_eq_zero.mp h).resolve_left hs0
    rw [Finset.mul_sum,← eqn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb' : (b j : L) = (s.1 : L) * v j := hb j
    change (s.1 : L) * (e (c j) * v j) = (b j : L) * e (c j)
    rw [hb']; ring
  have hw := Fintype.linearIndependent_iff.mp v.linearIndependent w zero i
  exact e.injective ((congrArg Subtype.val hw).trans (map_zero e).symm)

end New.WeakNeron.TorsionDegree
