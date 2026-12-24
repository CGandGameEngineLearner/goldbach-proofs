import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.SubspaceTheorem

/- SPDX-License-Identifier: Apache-2.0
   Apply the verified number-field Subspace Theorem to the pair (x,1-x).
   At each exceptional place take the smaller coordinate and the sum.
   The resulting product of normalized forms is the inverse cube of the height. -/

namespace UE
open Module
noncomputable section

variable {K : Type} [Field K]

def forms (a : Bool) : Fin 2 → Dual K (Fin 2 → K) :=
  let p : Fin 2 → Dual K (Fin 2 → K) := fun i => LinearMap.proj i
  ![p (if a then 0 else 1), p 0 + p 1]

theorem formsLI (a : Bool) : LinearIndependent K (forms (K := K) a) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  rw [Fin.sum_univ_two] at h
  have h₀ := DFunLike.congr_fun h ![1,0]
  have h₁ := DFunLike.congr_fun h ![0,1]
  cases a <;> simp [forms, Fin.forall_fin_two] at h₀ h₁ ⊢
  · simp_all
  · simp_all

theorem localEq (v : AbsoluteValue K ℝ) (x : K) (hx : x ≠ 0) (hy : 1-x ≠ 0)
    (a : Bool) (ha : a = true ↔ v x ≤ v (1-x)) :
    (∏ i, v (forms a i ![x,1-x]) / ⨆ j : Fin 2, v (![x,1-x] j)) =
    v x * v (1-x) / (⨆ j : Fin 2, v (![x,1-x] j)) ^ 3 := by
  have hs : (⨆ j : Fin 2, v (![x,1-x] j)) = max (v x) (v (1-x)) :=
    eq_of_forall_ge_iff <| by simp [ciSup_le_iff, Fin.forall_fin_two]
  have h₀ : v (forms a 0 ![x,1-x]) = min (v x) (v (1-x)) := by
    cases a
    · simp only [Bool.false_eq_true, false_iff, not_le] at ha
      exact (min_eq_right ha.le).symm
    · exact (min_eq_left (ha.mp rfl)).symm
  have h₁ : v (forms a 1 ![x,1-x]) = 1 := by
    change v (x + (1 - x)) = 1
    rw [add_sub_cancel, map_one]
  have hn : max (v x) (v (1-x)) ≠ 0 := by
    rcases le_total (v x) (v (1-x)) with h | h
    · rw [max_eq_right h]
      exact (v.pos hy).ne'
    · rw [max_eq_left h]
      exact (v.pos hx).ne'
  rw [Fin.prod_univ_two, h₀, h₁, hs, div_mul_div_comm, mul_one, ← sq,
    pow_succ _ 2, ← min_mul_max (v x) (v (1-x)), mul_div_mul_right _ _ hn]

end
end UE

namespace UE
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem places (b : K) (hb : b ≠ 0) :
    ∃ S : Finset (FinitePlace K), ∀ x : K,
      (x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ (b ^ n * x)) ∧
        ∃ n : ℕ, IsIntegral ℤ (b ^ n * x⁻¹)) →
      ∀ v : FinitePlace K, v ∉ S → v x = 1 := by
  classical
  have hs : {v : FinitePlace K | v b ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport hb
  refine ⟨hs.toFinset, ?_⟩
  rintro x ⟨hx, h₁, h₂⟩ v hv
  have hvb : v b = 1 := by
    by_contra h
    exact hv (hs.mem_toFinset.mpr h)
  have bound (y : K) (hy : ∃ n : ℕ, IsIntegral ℤ (b ^ n * y)) : v y ≤ 1 := by
    obtain ⟨n, hn⟩ := hy
    have h : v (b ^ n * y) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal (⟨b ^ n * y, hn⟩ : 𝓞 K)
    rwa [map_mul, map_pow, hvb, one_pow, one_mul] at h
  refine le_antisymm (bound x h₁) ?_
  calc
    1 = v x * v (x⁻¹) := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    _ ≤ v x := mul_le_of_le_one_right (apply_nonneg v x) (bound _ h₂)

end UE

namespace UE

variable {K : Type} [Field K]

theorem onLine (W : Submodule K (Fin 2 → K)) (h : W ≠ ⊤) :
    Set.Finite {x : K | ![x, 1-x] ∈ W} := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra hxy
  apply h
  apply top_unique
  intro v _
  apply (W.smul_mem_iff (sub_ne_zero.mpr hxy)).mp
  have he : (x-y) • v =
      ((1-y) * v 0 - y * v 1) • ![x, 1-x] +
      (x * v 1 - (1-x) * v 0) • ![y, 1-y] := by
    funext i
    fin_cases i <;> simp <;> ring
  rw [he]
  exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)

end UE

namespace UE
open NumberField Height Module
variable {K : Type} [Field K] [NumberField K]

noncomputable def gp (S : Finset (FinitePlace K)) (g : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (∏ v : InfinitePlace K, g v.1 ^ v.mult) * ∏ v ∈ S, g v.1

theorem gpDiv (S : Finset (FinitePlace K)) (g h r : AbsoluteValue K ℝ → ℝ) :
    gp S (fun v => g v * h v / r v ^ 3) = gp S g * gp S h / gp S r ^ 3 := by
  have eq (v : InfinitePlace K) :
      (g v.1 * h v.1 / r v.1 ^ 3) ^ v.mult =
        g v.1 ^ v.mult * h v.1 ^ v.mult / (r v.1 ^ v.mult) ^ 3 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 3]
  simp only [gp, eq, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem gpUnit (S : Finset (FinitePlace K)) (x : K) (hx : x ≠ 0)
    (ho : ∀ v : FinitePlace K, v ∉ S → v x = 1) :
    gp S (fun v => v x) = 1 := by
  have hs : Function.mulSupport (fun v : FinitePlace K => v x) ⊆ ↑S := by
    intro v hv
    by_contra h
    exact hv (ho v h)
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at h
  exact h

omit [NumberField K] in
theorem vecNZ (x : K) (hx : x ≠ 0) : (![x,1-x] : Fin 2 → K) ≠ 0 :=
  fun e => hx (congrFun e 0)

theorem gpHeight (S : Finset (FinitePlace K)) (x : K) (hx : x ≠ 0)
    (hx' : ∀ v : FinitePlace K, v ∉ S → v x = 1)
    (hy' : ∀ v : FinitePlace K, v ∉ S → v (1-x) = 1) :
    gp S (fun v => ⨆ j : Fin 2, v (![x,1-x] j)) = mulHeight ![x,1-x] := by
  have hs : Function.mulSupport (fun v : FinitePlace K => ⨆ j : Fin 2, v (![x,1-x] j)) ⊆ ↑S := by
    intro v hv
    by_contra h
    apply hv
    have e : (fun j : Fin 2 => v (![x,1-x] j)) = fun _ => (1:ℝ) := by
      funext j
      fin_cases j
      · exact hx' v h
      · exact hy' v h
    change (⨆ j : Fin 2, v (![x,1-x] j)) = 1
    rw [e, ciSup_const]
  rw [NumberField.mulHeight_eq (vecNZ x hx), finprod_eq_prod_of_mulSupport_subset _ hs]
  rfl

theorem gpEq (S : Finset (FinitePlace K)) (x : K) (hx : x ≠ 0) (hy : 1-x ≠ 0)
    (hx' : ∀ v : FinitePlace K, v ∉ S → v x = 1)
    (hy' : ∀ v : FinitePlace K, v ∉ S → v (1-x) = 1) :
    gp S (fun v => v x * v (1-x) / (⨆ j : Fin 2, v (![x,1-x] j)) ^ 3) =
      mulHeight ![x,1-x] ^ (-(Fintype.card (Fin 2) : ℝ) - (1:ℝ)) := by
  rw [gpDiv S (fun v => v x) (fun v => v (1-x)) (fun v => ⨆ j : Fin 2, v (![x,1-x] j)),
      gpUnit S x hx hx', gpUnit S (1-x) hy hy', gpHeight S x hx hx' hy', one_mul, one_div]
  rw [show -(Fintype.card (Fin 2) : ℝ) - (1:ℝ) = -((3:ℕ):ℝ) by norm_num,
      Real.rpow_neg (Height.mulHeight_pos _).le, Real.rpow_natCast]
end UE

open UE Module NumberField Height in
theorem Conjectures.CenterManuscripts.UnitEquationFinite : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (b : K), b ≠ 0 → IsIntegral ℤ b → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((b)^n*x⁻¹); {x : K | U x ∧ U (1-x)}.Finite) := by
  classical
  intro K _ _ b hb _ U
  obtain ⟨S,hS⟩ := places b hb
  let I : Finset (InfinitePlace K) := Finset.univ
  let R : Finset (AbsoluteValue K ℝ) :=
    (I.image fun v => v.1) ∪ (S.image fun v => v.1)
  let pick : Finset (AbsoluteValue K ℝ) → AbsoluteValue K ℝ → Bool :=
    fun A v => decide (v ∈ A)
  let L : Finset (AbsoluteValue K ℝ) → AbsoluteValue K ℝ → Fin 2 → Dual K (Fin 2 → K) :=
    fun A v => forms (pick A v)
  have step (A : Finset (AbsoluteValue K ℝ)) :
      ∃ T : Finset (Submodule K (Fin 2 → K)), (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ u : Fin 2 → K, u ≠ 0 →
          approxProd I S (fun v => v) (L A) u ≤
            mulHeight u ^ (-(Fintype.card (Fin 2) : ℝ) - (1:ℝ)) →
          ∃ W ∈ T, u ∈ W :=
    NumberField.exists_finset_submodule_of_approxProd_le I S (L A)
      (fun v _ => formsLI (pick A v.1)) (fun v _ => formsLI (pick A v.1)) zero_lt_one
  choose T ht hcover using step
  have finite : (⋃ A ∈ R.powerset, ⋃ W ∈ T A, {x : K | ![x, 1-x] ∈ W}).Finite := by
    apply R.powerset.finite_toSet.biUnion
    intro A _
    apply (T A).finite_toSet.biUnion
    intro W hw
    exact onLine W (ht A W hw)
  apply finite.subset
  rintro x ⟨hx,hy⟩
  let A := R.filter (fun v => v x ≤ v (1-x))
  have memA : A ∈ R.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have loc (v : AbsoluteValue K ℝ) (hv : v ∈ R) :
      (∏ i, v (L A v i ![x,1-x]) / ⨆ j : Fin 2, v (![x,1-x] j)) =
        v x * v (1-x) / (⨆ j : Fin 2, v (![x,1-x] j)) ^ 3 := by
    apply localEq v x hx.1 hy.1
    simp [pick, A, hv]
  have estimate : approxProd I S (fun v => v) (L A) ![x,1-x] ≤
      mulHeight ![x,1-x] ^ (-(Fintype.card (Fin 2) : ℝ) - (1:ℝ)) := by
    rw [← gpEq S x hx.1 hy.1 (hS x hx) (hS (1-x) hy)]
    apply le_of_eq
    simp only [approxProd, gp, Algebra.algebraMap_self_apply, InfinitePlace.coe_apply,
      FinitePlace.coe_apply]
    apply congrArg₂ (· * ·)
    · refine Finset.prod_congr rfl ?_
      intro v hv
      exact congrArg (fun r : ℝ => r ^ v.mult)
        (loc v.1 (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hv))))
    · refine Finset.prod_congr rfl ?_
      intro v hv
      exact loc v.1 (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hv)))
  obtain ⟨W, hw, hxw⟩ := hcover A _ (vecNZ x hx.1) estimate
  exact Set.mem_biUnion memA (Set.mem_biUnion hw hxw)
