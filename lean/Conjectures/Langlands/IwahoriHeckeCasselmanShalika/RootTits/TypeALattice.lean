
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.RootSystem.Hom


/-! # The coordinate lattices of type A

The rank parameter here is the matrix size. We work with actual integral
lattices, including the determinant direction. No division by the matrix
size is used in passing to the simply connected and adjoint data.
-/

noncomputable section

namespace LFInfra.RootTits.TypeA

/-- Ordered pairs of distinct coordinates, representing the roots of GLₙ. -/
abbrev Index (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

abbrev Ambient (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

/-- The coordinate vector eᵢ − eⱼ. -/
def diff (p : Index n) : Ambient n :=
  Pi.single p.val.1 1 - Pi.single p.val.2 1

theorem diff_pos (p : Index n) (i : Fin n) :
    diff p i = 1 ↔ i = p.val.1 := by
  by_cases hi : i = p.val.1
  · subst i
    simp [diff, p.property]
  · simp [diff, Pi.single_apply, hi]
    split <;> decide

theorem diff_neg (p : Index n) (i : Fin n) :
    diff p i = -1 ↔ i = p.val.2 := by
  by_cases hi : i = p.val.2
  · subst i
    simp [diff, Ne.symm p.property]
  · simp [diff, Pi.single_apply, hi]
    split <;> decide

theorem diff_injective : Function.Injective (diff (n := n)) := by
  intro p q h
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [← diff_pos q, ← h, diff_pos]
  · rw [← diff_neg q, ← h, diff_neg]

theorem dot_diff (x : Ambient n) (p : Index n) :
    x ⬝ᵥ diff p = x p.val.1 - x p.val.2 := by
  rw [diff, dotProduct_sub, dotProduct_single_one, dotProduct_single_one]

theorem dot_self (p : Index n) : diff p ⬝ᵥ diff p = 2 := by
  rw [dot_diff, (diff_pos p _).mpr rfl, (diff_neg p _).mpr rfl]
  decide

/-- The reflection for (i,j) swaps coordinates i and j. -/
def swap (p : Index n) : Equiv.Perm (Fin n) :=
  Equiv.swap p.val.1 p.val.2

/-- Simultaneous transposition of the two root indices. -/
def reflect (p : Index n) : Equiv.Perm (Index n) :=
  ((swap p).prodCongr (swap p)).subtypeEquiv fun _ ↦ (swap p).injective.ne_iff.symm

theorem reflection_eq_swap (p : Index n) (x : Ambient n) :
    x - (x ⬝ᵥ diff p) • diff p = x ∘ swap p := by
  rw [dot_diff]
  funext k
  by_cases hk : k = p.val.1
  · subst k
    simp [diff, swap, p.property]
  by_cases hk' : k = p.val.2
  · subst k
    simp [diff, swap, Ne.symm p.property]
  simp [diff, swap, hk, hk', Equiv.swap_apply_of_ne_of_ne]

theorem reflect_diff (p q : Index n) :
    diff q - (diff q ⬝ᵥ diff p) • diff p = diff (reflect p q) := by
  rw [reflection_eq_swap]
  funext k
  change diff q (swap p k) =
    (Pi.single (swap p q.val.1) 1 - Pi.single (swap p q.val.2) 1 : Ambient n) k
  simp only [diff, Pi.sub_apply, Pi.single_apply, swap, Equiv.swap_apply_eq_iff]

/-- The sum of coordinates on the diagonal torus. -/
def total (n : ℕ) : Ambient n →ₗ[ℤ] ℤ :=
  dotProductEquiv ℤ (Fin n) 1

theorem total_apply (x : Ambient n) : total n x = ∑ i, x i :=
  one_dotProduct x

/-- Integral vectors of coordinate sum zero. -/
abbrev ZeroSum (n : ℕ) := LinearMap.ker (total n)

theorem diff_mem (p : Index n) : diff p ∈ ZeroSum n := by
  change (1 : Ambient n) ⬝ᵥ diff p = 0
  rw [dot_diff]
  exact sub_self 1

/-- The actual integral coroot in the cocharacter lattice of SLₙ. -/
def zeroSumRoot (p : Index n) : ZeroSum n := ⟨diff p, diff_mem p⟩

/-- Restrict a torus character to the determinant-one torus. -/
def restrict (n : ℕ) : Ambient n →ₗ[ℤ] Module.Dual ℤ (ZeroSum n) :=
  (ZeroSum n).subtype.dualMap ∘ₗ (dotProductEquiv ℤ (Fin n)).toLinearMap

theorem restrict_apply (x : Ambient n) (y : ZeroSum n) :
    restrict n x y = x ⬝ᵥ y.val := rfl

theorem restrict_diff (x : Ambient n) (p : Index n) :
    restrict n x (zeroSumRoot p) = x p.val.1 - x p.val.2 :=
  dot_diff x p

/-- The root lattice is exactly the determinant-zero hyperplane over ℤ. -/
theorem span_diff (n : ℕ) :
    Submodule.span ℤ (Set.range (diff (n := n))) = ZeroSum n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨p, rfl⟩
    exact diff_mem p
  intro x hx
  rcases isEmpty_or_nonempty (Fin n) with h | hj
  · rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  obtain ⟨j⟩ := hj
  have hsum : ∑ i, x i = 0 := (total_apply x).symm.trans hx
  have hrepr : ∑ i, x i • (Pi.single i 1 - Pi.single j 1 : Ambient n) = x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  rw [← hrepr]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  by_cases hij : i = j
  · simp [hij]
  exact Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩

/-- The diagonal copy of ℤ. -/
abbrev Diagonal (n : ℕ) := Submodule.span ℤ {(1 : Ambient n)}

theorem mem_diagonal_iff (x : Ambient n) :
    x ∈ Diagonal n ↔ ∀ i j, x i = x j := by
  rw [Diagonal, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩ i j
    rfl
  intro h
  rcases isEmpty_or_nonempty (Fin n) with he | hj
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨j⟩ := hj
  exact ⟨x j, funext fun i ↦ by simp [h j i]⟩

theorem restrict_ker (n : ℕ) : LinearMap.ker (restrict n) = Diagonal n := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply (mem_diagonal_iff x).mpr
    intro i j
    by_cases hij : i = j
    · rw [hij]
    apply sub_eq_zero.mp
    rw [← restrict_diff x ⟨(i, j), hij⟩, h]
    rfl
  intro h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
  apply LinearMap.ext
  intro y
  change (a • (1 : Ambient n)) ⬝ᵥ y.val = 0
  rw [smul_dotProduct]
  change a • total n y.val = 0
  rw [show total n y.val = 0 from y.property, smul_zero]

theorem total_single (i : Fin n) : total n (Pi.single i 1) = 1 :=
  dotProduct_single_one 1 i

/-- A retraction of the inclusion, subtracting the total in the jth slot. -/
def project (j : Fin n) : Ambient n →ₗ[ℤ] ZeroSum n :=
  LinearMap.codRestrict (ZeroSum n)
    (LinearMap.id - (total n).smulRight (Pi.single j 1)) (by
      intro x
      change total n (x - total n x • Pi.single j 1) = 0
      rw [map_sub, map_smul, total_single, smul_eq_mul, mul_one, sub_self])

theorem project_val (j : Fin n) (y : ZeroSum n) : project j y.val = y := by
  apply Subtype.ext
  change y.val - total n y.val • Pi.single j 1 = y.val
  rw [show total n y.val = 0 from y.property, zero_smul, sub_zero]

theorem restrict_surjective (n : ℕ) : Function.Surjective (restrict n) := by
  intro f
  rcases isEmpty_or_nonempty (Fin n) with he | hj
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨j⟩ := hj
  obtain ⟨x, hx⟩ := (dotProductEquiv ℤ (Fin n)).surjective (f ∘ₗ project j)
  refine ⟨x, LinearMap.ext fun y ↦ ?_⟩
  change dotProductEquiv ℤ _ x y.val = f y
  rw [hx, LinearMap.comp_apply, project_val]

/-- Characters of SLₙ are ambient characters modulo the determinant. -/
def quotientEquiv (n : ℕ) :
    (Ambient n ⧸ Diagonal n) ≃ₗ[ℤ] Module.Dual ℤ (ZeroSum n) :=
  (Submodule.quotEquivOfEq _ _ (restrict_ker n).symm).trans
    ((restrict n).quotKerEquivOfSurjective (restrict_surjective n))

theorem quotientEquiv_mk (x : Ambient n) :
    quotientEquiv n (Submodule.Quotient.mk x) = restrict n x := by
  rw [quotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem restrict_injective_on_zeroSum :
    Set.InjOn (restrict n) (ZeroSum n) := by
  intro x hx y hy h
  have hz : total n (x - y) = 0 := (ZeroSum n).sub_mem hx hy
  have hd : x - y ∈ Diagonal n := by
    rw [← restrict_ker, LinearMap.mem_ker, map_sub, h, sub_self]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hd
  by_cases hn : n = 0
  · subst n
    exact Subsingleton.elim _ _
  have hone : total n 1 = n := by
    change (1 : Ambient n) ⬝ᵥ 1 = n
    rw [one_dotProduct_one, Fintype.card_fin]
  rw [← ha, map_smul, hone, smul_eq_mul] at hz
  have ha' := (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hn)
  apply sub_eq_zero.mp
  rw [← ha, ha', zero_smul]

theorem weightRoot_injective :
    Function.Injective (fun p : Index n ↦ restrict n (diff p)) := by
  intro p q h
  exact diff_injective (restrict_injective_on_zeroSum (diff_mem p) (diff_mem q) h)

end LFInfra.RootTits.TypeA
