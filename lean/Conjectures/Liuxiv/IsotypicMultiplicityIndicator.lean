import Mathlib

/-!
# An indicator for isotypic multiplicities

This is the finite-dimensional calculation for the isotypic decomposition
in §25 of liuxiv:2612.0205v2. For orthogonal idempotents summing to the
identity, the ranks of their images add to the dimension of the whole
space. If all prescribed multiplicities are attained or exceeded then,
since block dimensions are positive, the dimension budget forces equality
in every block.

We use integer falling factorials for the degree estimate and natural
binomial coefficients for the indicator. The argument works over any
field, including when a factorial vanishes in the coefficient field.
-/

namespace Liuxiv.IsotypicMultiplicityIndicator

universe u v w

open scoped BigOperators
open Module

/-! ### Falling factorials over the integers -/

noncomputable def fallingPoly (m : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (i : ℤ))

theorem fallingPoly_eval (m k : ℕ) :
    (fallingPoly m).eval (k : ℤ) = (k.descFactorial m : ℤ) := by
  induction m with
  | zero => simp [fallingPoly]
  | succ m ih =>
    have step : fallingPoly (m + 1) =
        fallingPoly m * (Polynomial.X - Polynomial.C (m : ℤ)) :=
      Finset.prod_range_succ _ m
    rw [step, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : m ≤ k
    · rw [Nat.cast_sub h, mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
      simp

theorem fallingPoly_natDegree_le (m : ℕ) : (fallingPoly m).natDegree ≤ m := by
  unfold fallingPoly
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simp only [Polynomial.natDegree_X_sub_C]
  simp

theorem fallingPoly_prod_natDegree_le {ι : Type w} (s : Finset ι) (m : ι → ℕ) :
    (∏ i ∈ s, fallingPoly (m i)).natDegree ≤ ∑ i ∈ s, m i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => fallingPoly_natDegree_le (m i)

theorem factorial_mul_choose_eq_fallingPoly_eval (m k : ℕ) :
    (m.factorial : ℤ) * (k.choose m : ℤ) = (fallingPoly m).eval (k : ℤ) := by
  rw [fallingPoly_eval, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

theorem choose_eq_one_iff (k m : ℕ) : k.choose m = 1 ↔ m = 0 ∨ k = m :=
  Nat.choose_eq_one_iff

/-! ### Orthogonal idempotents and the dimensions of their images -/

/-- The block dimensions divide the observed ranks. The prescribed
multiplicities account for the whole dimension, but their agreement with
the observed multiplicities will be tested by the indicator. -/
structure IsotypicData (k : Type u) (V : Type v) (ι : Type w) [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] [Fintype ι] where
  e : ι → Module.End k V
  idempotent : ∀ i, e i ∘ₗ e i = e i
  orthogonal : ∀ i j, i ≠ j → e i ∘ₗ e j = 0
  sum_eq_one : ∑ i, e i = 1
  dim : ι → ℕ
  dim_pos : ∀ i, 0 < dim i
  mult : ι → ℕ
  mult_pos : ∀ i, 0 < mult i
  dim_dvd : ∀ i, dim i ∣ Module.finrank k (LinearMap.range (e i))
  dim_eq : ∑ i, mult i * dim i = Module.finrank k V

namespace IsotypicData

variable {k : Type u} {V : Type v} {ι : Type w} [Field k] [AddCommGroup V]
  [Module k V] [Module.Finite k V] [Fintype ι] (D : IsotypicData k V ι)

noncomputable def multiplicity (i : ι) : ℕ :=
  Module.finrank k (LinearMap.range (D.e i)) / D.dim i

noncomputable def indicator : ℕ :=
  ∏ i, (D.multiplicity i).choose (D.mult i)

def decompLinearMap : V →ₗ[k] ∀ i, LinearMap.range (D.e i) :=
  LinearMap.pi fun i => (D.e i).rangeRestrict

theorem decompLinearMap_apply (x : V) (i : ι) :
    (D.decompLinearMap x i : V) = D.e i x := rfl

theorem decompLinearMap_injective : Function.Injective D.decompLinearMap := by
  have recover (x : V) : ∑ i, (D.decompLinearMap x i : V) = x := by
    simp only [decompLinearMap_apply, ← LinearMap.sum_apply, D.sum_eq_one]
    rfl
  intro x y h
  exact (recover x).symm.trans (by rw [h, recover])

theorem decompLinearMap_surjective : Function.Surjective D.decompLinearMap := by
  classical
  intro y
  refine ⟨∑ j, (y j : V), ?_⟩
  funext i
  apply Subtype.ext
  rw [decompLinearMap_apply, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · obtain ⟨x, hx⟩ := (y i).property
    rw [← hx]
    exact DFunLike.congr_fun (D.idempotent i) x
  · intro j _ hji
    obtain ⟨x, hx⟩ := (y j).property
    rw [← hx]
    exact DFunLike.congr_fun (D.orthogonal i j (Ne.symm hji)) x

noncomputable def decompEquiv : V ≃ₗ[k] ∀ i, LinearMap.range (D.e i) :=
  LinearEquiv.ofBijective D.decompLinearMap
    ⟨D.decompLinearMap_injective, D.decompLinearMap_surjective⟩

theorem finrank_eq_sum_ranges :
    Module.finrank k V = ∑ i, Module.finrank k (LinearMap.range (D.e i)) := by
  rw [D.decompEquiv.finrank_eq, Module.finrank_pi_fintype]

theorem multiplicity_mul_dim (i : ι) :
    D.multiplicity i * D.dim i = Module.finrank k (LinearMap.range (D.e i)) :=
  Nat.div_mul_cancel (D.dim_dvd i)

theorem sum_multiplicity_mul_dim : ∑ i, D.multiplicity i * D.dim i = Module.finrank k V := by
  simpa only [D.multiplicity_mul_dim] using D.finrank_eq_sum_ranges.symm

/-! ### A bounded-degree test for prescribed multiplicities -/

theorem indicator_eq_zero_of_lt {i : ι} (h : D.multiplicity i < D.mult i) :
    D.indicator = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt h)

theorem indicator_eq_one_of_forall_eq (h : ∀ i, D.multiplicity i = D.mult i) :
    D.indicator = 1 := by
  simp [indicator, h]

theorem indicator_ne_zero_of_le (h : ∀ i, D.mult i ≤ D.multiplicity i) :
    D.indicator ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (Nat.choose_pos (h i)).ne'

/-- A surplus in any block would make the sum of observed dimensions too large. -/
theorem multiplicity_eq_of_le (h : ∀ i, D.mult i ≤ D.multiplicity i) (i : ι) :
    D.multiplicity i = D.mult i := by
  have le : ∀ j ∈ Finset.univ, D.mult j * D.dim j ≤ D.multiplicity j * D.dim j :=
    fun j _ => Nat.mul_le_mul_right _ (h j)
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp
    (D.dim_eq.trans D.sum_multiplicity_mul_dim.symm) i (Finset.mem_univ _)
  exact Nat.eq_of_mul_eq_mul_right (D.dim_pos i) eq.symm

theorem indicator_eq_one_iff : D.indicator = 1 ↔ ∀ i, D.multiplicity i = D.mult i := by
  refine ⟨fun hi => D.multiplicity_eq_of_le fun i => ?_, D.indicator_eq_one_of_forall_eq⟩
  exact le_of_not_gt fun h => zero_ne_one ((D.indicator_eq_zero_of_lt h).symm.trans hi)

theorem sum_mult_le_finrank : ∑ i, D.mult i ≤ Module.finrank k V := by
  rw [← D.dim_eq]
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (D.dim_pos i)

theorem indicatorPoly_natDegree_le :
    (∏ i, fallingPoly (D.mult i)).natDegree ≤ Module.finrank k V :=
  (fallingPoly_prod_natDegree_le _ D.mult).trans D.sum_mult_le_finrank

end IsotypicData

/-! ### Coordinate and one-dimensional examples -/

def coordProj (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    (Fin n → k) →ₗ[k] (Fin n → k) :=
  (LinearMap.single (R := k) (φ := fun _ : Fin n => k) i).comp (LinearMap.proj i)

theorem coordProj_idempotent (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    coordProj k n i ∘ₗ coordProj k n i = coordProj k n i := by
  apply LinearMap.ext
  intro x
  change (Pi.single i ((Pi.single i (x i) : Fin n → k) i) : Fin n → k) = Pi.single i (x i)
  rw [Pi.single_eq_same]

theorem coordProj_orthogonal (k : Type u) [Field k] (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    coordProj k n i ∘ₗ coordProj k n j = 0 := by
  apply LinearMap.ext
  intro x
  change (Pi.single i ((Pi.single j (x j) : Fin n → k) i) : Fin n → k) = 0
  rw [Pi.single_eq_of_ne hij, Pi.single_zero]

theorem coordProj_sum (k : Type u) [Field k] (n : ℕ) :
    ∑ i : Fin n, coordProj k n i = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · change (Pi.single i (x i) : Fin n → k) i = x i
    rw [Pi.single_eq_same]
  · intro j _ hji
    change (Pi.single j (x j) : Fin n → k) i = 0
    rw [Pi.single_eq_of_ne (Ne.symm hji)]

def coordData (k : Type u) [Field k] (n : ℕ) : IsotypicData k (Fin n → k) (Fin n) where
  e := coordProj k n
  idempotent := coordProj_idempotent k n
  orthogonal := coordProj_orthogonal k n
  sum_eq_one := coordProj_sum k n
  dim := fun _ => 1
  dim_pos := fun _ => Nat.one_pos
  mult := fun _ => 1
  mult_pos := fun _ => Nat.one_pos
  dim_dvd := fun _ => one_dvd _
  dim_eq := by simp

theorem coordData_multiplicity (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    (coordData k n).multiplicity i = Module.finrank k (LinearMap.range (coordProj k n i)) :=
  Nat.div_one _

theorem coordData_indicator_eq_one_iff (k : Type u) [Field k] (n : ℕ) :
    (coordData k n).indicator = 1 ↔
      ∀ i : Fin n, Module.finrank k (LinearMap.range (coordProj k n i)) = 1 := by
  rw [IsotypicData.indicator_eq_one_iff]
  simp only [coordData_multiplicity]
  rfl

noncomputable def oneDimData (k : Type u) [Field k] : IsotypicData k k Unit where
  e := fun _ => 1
  idempotent := fun _ => rfl
  orthogonal := fun i j h => (h (Subsingleton.elim i j)).elim
  sum_eq_one := by simp
  dim := fun _ => 1
  dim_pos := fun _ => Nat.one_pos
  mult := fun _ => 1
  mult_pos := fun _ => Nat.one_pos
  dim_dvd := fun _ => one_dvd _
  dim_eq := by simp

theorem oneDimData_indicator (k : Type u) [Field k] : (oneDimData k).indicator = 1 := by
  apply IsotypicData.indicator_eq_one_of_forall_eq
  intro i
  change Module.finrank k (LinearMap.range (LinearMap.id : k →ₗ[k] k)) / 1 = 1
  rw [Nat.div_one, LinearMap.finrank_range_of_inj Function.injective_id]
  exact Module.finrank_self k

end Liuxiv.IsotypicMultiplicityIndicator
