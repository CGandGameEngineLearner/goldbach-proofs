import Mathlib

/-!
# Regular Summand Shift and Geometric Frobenius Cyclic Orbit

Formalization of `T000084` for Jihao Liu, *Global Langlands functoriality over function fields*
(`liuxiv:2612.0205v1`, §12 Theorem 12.9 proof, p. 416):

In the function algebra `Δ →₀ k` of a group `Δ` over a field `k`:
* The one-dimensional summands `summand k Δ g = span k {e k Δ g}` are independent
  (`summand_iSupIndep`) and span `Δ →₀ k` when `Δ` is finite (`summand_iSup`).
* Left regular translation `leftShiftHom : Δ →* Module.End k (Δ →₀ k)` maps `summand k Δ g`
  to `summand k Δ (b * g)`.
* The geometric Frobenius shift `frobShift k Δ b = leftShift k Δ b⁻¹` maps `summand k Δ (b ^ j)`
  to `summand k Δ (b ^ (j - 1))` for all `j : ℤ`, preserves `orbitModule k Δ b`, and induces
  `orbitFrobEnd k Δ b` of exact order `orderOf b`.
-/

namespace Liuxiv.RegularSummandShift

universe u v

section BasisSummands

/-- Basis indicator vector `δ_g` in the function algebra `Δ →₀ k`. -/
noncomputable def e (k : Type u) [Field k] (Δ : Type v) (g : Δ) : Δ →₀ k :=
  Finsupp.single g 1

/-- One-dimensional summand spanned by the basis vector `e k Δ g`. -/
noncomputable def summand (k : Type u) [Field k] (Δ : Type v) (g : Δ) :
    Submodule k (Δ →₀ k) :=
  Submodule.span k {e k Δ g}

theorem summand_iSupIndep (k : Type u) [Field k] (Δ : Type v) :
    iSupIndep (summand k Δ) := by
  classical
  rw [iSupIndep_def]
  intro g
  rw [Submodule.disjoint_def]
  intro x hx hx_sup
  have hle : (⨆ h, ⨆ (_ : h ≠ g), summand k Δ h) ≤ LinearMap.ker (Finsupp.lapply g) := by
    refine iSup_le fun h => iSup_le fun hne => Submodule.span_le.mpr ?_
    rintro _ rfl
    simp [e, hne]
  have hx_g : x g = 0 := hle hx_sup
  rw [summand, Submodule.mem_span_singleton] at hx
  rcases hx with ⟨c, rfl⟩
  have hc : c = 0 := by
    simpa [e] using hx_g
  simp [hc]

theorem summand_iSup (k : Type u) [Field k] (Δ : Type v) [Fintype Δ] :
    (⨆ g : Δ, summand k Δ g) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  have hdecomp : f = ∑ g : Δ, f g • e k Δ g := by
    calc
      f = f.sum Finsupp.single := (Finsupp.sum_single f).symm
      _ = ∑ g ∈ f.support, f g • e k Δ g := by
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp [e]
      _ = ∑ g : Δ, f g • e k Δ g := by
        refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
        rw [Finsupp.notMem_support_iff.mp hg, zero_smul]
  rw [hdecomp]
  refine Submodule.sum_mem _ fun g _ => ?_
  refine Submodule.mem_iSup_of_mem g ?_
  exact Submodule.smul_mem _ (f g) (Submodule.subset_span (Set.mem_singleton _))

theorem e_injective (k : Type u) [Field k] (Δ : Type v) :
    Function.Injective (e k Δ) := by
  classical
  intro g h hgh
  have hval := congrArg (fun f : Δ →₀ k => f g) hgh
  simp only [e, Finsupp.single_apply, ↓reduceIte] at hval
  by_contra hne
  have hne' : h ≠ g := fun h' => hne h'.symm
  simp [hne'] at hval

end BasisSummands

section LeftShiftAndFrobenius

/-- Left regular shift action `Δ →* Module.End k (Δ →₀ k)` induced by left multiplication. -/
noncomputable def leftShiftHom (k : Type u) [Field k] (Δ : Type v) [Group Δ] :
    Δ →* Module.End k (Δ →₀ k) where
  toFun b := Finsupp.lmapDomain k k (fun x : Δ => b * x)
  map_one' := by
    ext g h
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  map_mul' a b := by
    ext g h
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, mul_assoc]

/-- Left regular shift linear endomorphism associated to `b : Δ`. -/
noncomputable def leftShift (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) :
    (Δ →₀ k) →ₗ[k] (Δ →₀ k) :=
  leftShiftHom k Δ b

theorem leftShift_apply_single (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b g : Δ) :
    leftShift k Δ b (e k Δ g) = e k Δ (b * g) := by
  simp [leftShift, leftShiftHom, e, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem leftShift_mul (k : Type u) [Field k] (Δ : Type v) [Group Δ] (a b : Δ) :
    leftShift k Δ a * leftShift k Δ b = leftShift k Δ (a * b) :=
  (leftShiftHom k Δ).map_mul a b |>.symm

theorem leftShift_one (k : Type u) [Field k] (Δ : Type v) [Group Δ] :
    leftShift k Δ 1 = 1 :=
  (leftShiftHom k Δ).map_one

theorem leftShift_map_summand (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b g : Δ) :
    Submodule.map (leftShift k Δ b) (summand k Δ g) = summand k Δ (b * g) := by
  rw [summand, summand, Submodule.map_span, Set.image_singleton, leftShift_apply_single]

/-- Geometric Frobenius shift `leftShift k Δ b⁻¹`. -/
noncomputable def frobShift (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) :
    (Δ →₀ k) →ₗ[k] (Δ →₀ k) :=
  leftShift k Δ b⁻¹

theorem frobShift_single (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b g : Δ) :
    frobShift k Δ b (e k Δ g) = e k Δ (b⁻¹ * g) :=
  leftShift_apply_single k Δ b⁻¹ g

theorem frobShift_map_summand (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b g : Δ) :
    Submodule.map (frobShift k Δ b) (summand k Δ g) = summand k Δ (b⁻¹ * g) :=
  leftShift_map_summand k Δ b⁻¹ g

theorem frobShift_bPow_summand (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) (j : ℤ) :
    Submodule.map (frobShift k Δ b) (summand k Δ (b ^ j)) = summand k Δ (b ^ (j - 1)) := by
  rw [frobShift_map_summand]
  have hpow : b⁻¹ * b ^ j = b ^ (j - 1) := by
    rw [← zpow_neg_one b, ← zpow_add, add_comm, sub_eq_add_neg]
  rw [hpow]

theorem leftShift_bPow_summand (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) (j : ℤ) :
    Submodule.map (leftShift k Δ b) (summand k Δ (b ^ j)) = summand k Δ (b ^ (j + 1)) := by
  rw [leftShift_map_summand]
  have hpow : b * b ^ j = b ^ (j + 1) := by
    rw [add_comm j 1, zpow_one_add]
  rw [hpow]

/-- Cyclic orbit submodule generated by all integer powers of `b`. -/
noncomputable def orbitModule (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) :
    Submodule k (Δ →₀ k) :=
  ⨆ j : ℤ, summand k Δ (b ^ j)

theorem frobShift_orbitModule_le (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) :
    Submodule.map (frobShift k Δ b) (orbitModule k Δ b) ≤ orbitModule k Δ b := by
  rw [orbitModule, Submodule.map_iSup]
  refine iSup_le fun j => ?_
  rw [frobShift_bPow_summand]
  exact le_iSup (fun m : ℤ => summand k Δ (b ^ m)) (j - 1)

theorem e_one_mem_orbitModule (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) :
    e k Δ 1 ∈ orbitModule k Δ b := by
  refine Submodule.mem_iSup_of_mem (0 : ℤ) ?_
  rw [zpow_zero]
  exact Submodule.subset_span (Set.mem_singleton _)

/-- Restriction of `frobShift k Δ b` to the invariant submodule `orbitModule k Δ b`. -/
noncomputable def orbitFrobEnd (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) :
    Module.End k (orbitModule k Δ b) :=
  LinearMap.restrict (frobShift k Δ b) fun _ hx =>
    frobShift_orbitModule_le k Δ b (Submodule.mem_map_of_mem hx)

theorem orbitFrobEnd_val (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ)
    (x : orbitModule k Δ b) :
    ((orbitFrobEnd k Δ b) x : Δ →₀ k) = frobShift k Δ b (x : Δ →₀ k) :=
  rfl

private theorem frobShift_pow_eq (k : Type u) [Field k] (Δ : Type v) [Group Δ]
    (b : Δ) (n : ℕ) :
    (frobShift k Δ b) ^ n = leftShift k Δ ((b⁻¹) ^ n) := by
  change (leftShiftHom k Δ b⁻¹) ^ n = leftShiftHom k Δ ((b⁻¹) ^ n)
  exact ((leftShiftHom k Δ).map_pow b⁻¹ n).symm

theorem frobShift_pow_single (k : Type u) [Field k] (Δ : Type v) [Group Δ]
    (b : Δ) (n : ℕ) (g : Δ) :
    ((frobShift k Δ b) ^ n) (e k Δ g) = e k Δ ((b⁻¹) ^ n * g) := by
  rw [frobShift_pow_eq, leftShift_apply_single]

theorem orbitFrobEnd_pow_val (k : Type u) [Field k] (Δ : Type v) [Group Δ]
    (b : Δ) (n : ℕ) (x : orbitModule k Δ b) :
    (((orbitFrobEnd k Δ b) ^ n) x : Δ →₀ k) = ((frobShift k Δ b) ^ n) (x : Δ →₀ k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, orbitFrobEnd_val, ih]

private theorem orbitFrobEnd_pow_eq_one_iff (k : Type u) [Field k] (Δ : Type v) [Group Δ]
    (b : Δ) (n : ℕ) :
    (orbitFrobEnd k Δ b) ^ n = 1 ↔ b ^ n = 1 := by
  constructor
  · intro h
    let x0 : orbitModule k Δ b := ⟨e k Δ 1, e_one_mem_orbitModule k Δ b⟩
    have hx := congrArg (fun f : Module.End k (orbitModule k Δ b) => (f x0 : Δ →₀ k)) h
    rw [orbitFrobEnd_pow_val, frobShift_pow_single, mul_one] at hx
    have hinv : (b⁻¹) ^ n = 1 := e_injective k Δ hx
    rw [inv_pow, inv_eq_one] at hinv
    exact hinv
  · intro h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (((orbitFrobEnd k Δ b) ^ n) x : Δ →₀ k) = (x : Δ →₀ k)
    rw [orbitFrobEnd_pow_val, frobShift_pow_eq, inv_pow, h, inv_one, leftShift_one]
    rfl

theorem orbitFrobEnd_pow_orderOf (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) :
    (orbitFrobEnd k Δ b) ^ (orderOf b) = 1 :=
  (orbitFrobEnd_pow_eq_one_iff k Δ b (orderOf b)).mpr (pow_orderOf_eq_one b)

theorem orderOf_orbitFrobEnd (k : Type u) [Field k] (Δ : Type v) [Group Δ] (b : Δ) :
    orderOf (orbitFrobEnd k Δ b) = orderOf b :=
  orderOf_eq_orderOf_iff.mpr fun n => orbitFrobEnd_pow_eq_one_iff k Δ b n

end LeftShiftAndFrobenius

section Examples

theorem orderOf_orbitFrobEnd_zmod4_example (k : Type u) [Field k] :
    orderOf (orbitFrobEnd k (Multiplicative (ZMod 4)) (Multiplicative.ofAdd (1 : ZMod 4))) = 4 := by
  rw [orderOf_orbitFrobEnd, orderOf_ofAdd_eq_addOrderOf]
  exact ZMod.addOrderOf_one 4

theorem leftShift_perm_three_example (k : Type u) [Field k] (b g : Equiv.Perm (Fin 3)) :
    leftShift k (Equiv.Perm (Fin 3)) b (e k (Equiv.Perm (Fin 3)) g) =
      e k (Equiv.Perm (Fin 3)) (b * g) :=
  leftShift_apply_single k (Equiv.Perm (Fin 3)) b g

end Examples

end Liuxiv.RegularSummandShift
