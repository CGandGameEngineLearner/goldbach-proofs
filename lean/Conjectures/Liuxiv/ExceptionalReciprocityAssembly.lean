import Conjectures.Liuxiv.QuasiSplitReciprocityReduction
import Conjectures.Liuxiv.JointNilpotentKernel
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# The exceptional branch of reciprocity

Jihao Liu, liuxiv:2612.0205v2, pp. 387–391. We prove the valuation argument in
Theorem 25.5 and the linear algebra in Steps 6–7 of Proposition 25.2.
`Theorem255Data` records the geometric inputs and the remaining level-removal
implication. With these inputs the exceptional and triality cases supply the
Part 5 hypothesis of the reduction from Theorem 25.6 to Theorem 1.3.
-/

open Liuxiv.JointNilpotentKernel Liuxiv.QuasiSplitReciprocityReduction

namespace Liuxiv.ExceptionalReciprocityAssembly

/-! ## Principal units at depth two (Theorem 25.5, Step 3) -/

theorem val_eq_one_of_sub_one_lt_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {x : K}
    (hx : v (x - 1) < 1) : v x = 1 := by
  have h : v (x - 1) < v 1 := by rwa [map_one]
  exact (v.map_eq_of_sub_lt h).trans (map_one v)

/-- The subgroup cut out by the square of the multiplicative value of ℓ. -/
def principalUnitSubgroup {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (ℓ : ℕ) (hval_ell_lt : v (ℓ : K) < 1) : Subgroup Kˣ where
  carrier := {x | v ((x : K) - 1) ≤ v (ℓ : K) ^ 2}
  one_mem' := by
    change v ((1 : K) - 1) ≤ _
    rw [sub_self, map_zero]
    exact zero_le
  mul_mem' := by
    intro x y hx hy
    change v ((x : K) - 1) ≤ v (ℓ : K) ^ 2 at hx
    change v ((y : K) - 1) ≤ v (ℓ : K) ^ 2 at hy
    have hv := val_eq_one_of_sub_one_lt_one v
      (hx.trans_lt (pow_lt_one₀ zero_le hval_ell_lt (by decide)))
    change v ((x : K) * (y : K) - 1) ≤ v (ℓ : K) ^ 2
    rw [← sub_add_sub_cancel _ (x : K) 1]
    apply v.map_add_le _ hx
    rw [← mul_sub_one, map_mul, hv, one_mul]
    exact hy
  inv_mem' := by
    intro x hx
    change v ((x : K) - 1) ≤ v (ℓ : K) ^ 2 at hx
    have hv := val_eq_one_of_sub_one_lt_one v
      (hx.trans_lt (pow_lt_one₀ zero_le hval_ell_lt (by decide)))
    have he : (x : K)⁻¹ - 1 = (x : K)⁻¹ * (1 - (x : K)) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ x.ne_zero]
    change v (↑(x⁻¹) - (1 : K)) ≤ v (ℓ : K) ^ 2
    rw [Units.val_inv_eq_inv_val, he, map_mul, v.map_inv, hv, inv_one, one_mul, v.map_sub_swap]
    exact hx

theorem mem_principalUnitSubgroup_iff {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ℓ : ℕ)
    (hval_ell_lt : v (ℓ : K) < 1) (x : Kˣ) :
    x ∈ principalUnitSubgroup v ℓ hval_ell_lt ↔ v ((x : K) - 1) ≤ v (ℓ : K) ^ 2 :=
  Iff.rfl

theorem principalUnit_val_eq_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ℓ : ℕ)
    (hval_ell_lt : v (ℓ : K) < 1) {x : Kˣ}
    (hx : x ∈ principalUnitSubgroup v ℓ hval_ell_lt) : v (x : K) = 1 := by
  rw [mem_principalUnitSubgroup_iff] at hx
  exact val_eq_one_of_sub_one_lt_one v
    (hx.trans_lt (pow_lt_one₀ zero_le hval_ell_lt (by decide)))

/-- A nontrivial r-th root would force the value of r to be at most the
depth-two bound. For a prime r even the smaller value at r = ℓ is too large. -/
theorem principalUnit_no_prime_order {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ℓ : ℕ) (hℓ : Nat.Prime ℓ)
    (hval_nat : ∀ n : ℕ, v (n : K) ≤ 1) (hval_ell_lt : v (ℓ : K) < 1)
    (hval_ell_ne : v (ℓ : K) ≠ 0)
    (hval_coprime : ∀ r : ℕ, Nat.Prime r → r ≠ ℓ → v (r : K) = 1)
    {r : ℕ} (hr : Nat.Prime r) {ζ : K}
    (hζ_mem : v (ζ - 1) ≤ v (ℓ : K) ^ 2) (hζ_pow : ζ ^ r = 1) : ζ = 1 := by
  by_contra hne
  have hsmall : v (ℓ : K) ^ 2 < v (ℓ : K) := by
    rw [pow_two]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hval_ell_ne) hval_ell_lt
  have hv := val_eq_one_of_sub_one_lt_one v (hζ_mem.trans_lt (hsmall.trans hval_ell_lt))
  have hsum : ∑ i ∈ Finset.range r, ζ ^ i = 0 := by
    have h := geom_sum_mul ζ r
    rw [hζ_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  -- Each finite geometric sum has value at most one. Multiplying it by
  -- ζ - 1 shows that every power is still congruent to one at depth two.
  have hpow (i : ℕ) : v (1 - ζ ^ i) ≤ v (ℓ : K) ^ 2 := by
    have hbound : v (∑ j ∈ Finset.range i, ζ ^ j) ≤ 1 := by
      apply v.map_sum_le
      intro j _
      rw [map_pow, hv, one_pow]
    rw [v.map_sub_swap, ← geom_sum_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le hbound).trans hζ_mem
  have hr_le : v (r : K) ≤ v (ℓ : K) ^ 2 := by
    have h : v (∑ i ∈ Finset.range r, (1 - ζ ^ i)) ≤ v (ℓ : K) ^ 2 :=
      v.map_sum_le fun i _ => hpow i
    simpa [Finset.sum_sub_distrib, hsum] using h
  have hle : v (ℓ : K) ≤ v (r : K) := by
    by_cases hcop : Nat.Coprime r ℓ
    · rw [hval_coprime r hr ((Nat.coprime_primes hr hℓ).mp hcop)]
      exact hval_nat ℓ
    · have he : r = ℓ := by simpa [Nat.coprime_primes hr hℓ] using hcop
      rw [he]
  exact hsmall.not_ge (hle.trans hr_le)

/-- Peel off a prime divisor of the exponent and iterate inside the subgroup. -/
theorem principalUnit_eq_one_of_pow_eq_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ℓ : ℕ) (hℓ : Nat.Prime ℓ)
    (hval_nat : ∀ n : ℕ, v (n : K) ≤ 1) (hval_ell_lt : v (ℓ : K) < 1)
    (hval_ell_ne : v (ℓ : K) ≠ 0)
    (hval_coprime : ∀ r : ℕ, Nat.Prime r → r ≠ ℓ → v (r : K) = 1)
    {x : Kˣ} (hx : x ∈ principalUnitSubgroup v ℓ hval_ell_lt)
    {n : ℕ} (hn : 0 < n) (hpow : x ^ n = 1) : x = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · simpa [h1] using hpow
    obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd h1
    apply ih (n / r) (Nat.div_lt_self hn hr.one_lt) (Nat.div_pos (Nat.le_of_dvd hn hdvd) hr.pos)
    have hx' := (principalUnitSubgroup v ℓ hval_ell_lt).pow_mem hx (n / r)
    rw [mem_principalUnitSubgroup_iff] at hx'
    apply Units.ext
    apply principalUnit_no_prime_order v ℓ hℓ hval_nat hval_ell_lt hval_ell_ne hval_coprime hr hx'
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel hdvd, hpow, Units.val_one]

theorem principalUnitSubgroup_torsionFree {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ℓ : ℕ) (hℓ : Nat.Prime ℓ)
    (hval_nat : ∀ n : ℕ, v (n : K) ≤ 1) (hval_ell_lt : v (ℓ : K) < 1)
    (hval_ell_ne : v (ℓ : K) ≠ 0)
    (hval_coprime : ∀ r : ℕ, Nat.Prime r → r ≠ ℓ → v (r : K) = 1)
    {x : Kˣ} (hx : x ∈ principalUnitSubgroup v ℓ hval_ell_lt)
    {n : ℤ} (hn : n ≠ 0) (hpow : x ^ n = 1) : x = 1 :=
  principalUnit_eq_one_of_pow_eq_one v ℓ hℓ hval_nat hval_ell_lt hval_ell_ne hval_coprime
    hx (Int.natAbs_pos.mpr hn) (pow_natAbs_eq_one.mpr hpow)

/-- The condition on the group generated by the auxiliary eigenvalues in
Proposition 25.3(ii). No bound on the size of the generating set is needed. -/
theorem subgroup_closure_torsionFree_of_principalUnit {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (ℓ : ℕ) (hℓ : Nat.Prime ℓ)
    (hval_nat : ∀ n : ℕ, v (n : K) ≤ 1) (hval_ell_lt : v (ℓ : K) < 1)
    (hval_ell_ne : v (ℓ : K) ≠ 0)
    (hval_coprime : ∀ r : ℕ, Nat.Prime r → r ≠ ℓ → v (r : K) = 1)
    {E : Set Kˣ} (hE : ∀ t ∈ E, t ∈ principalUnitSubgroup v ℓ hval_ell_lt) :
    ∀ t ∈ Subgroup.closure E, ∀ n : ℕ, 0 < n → t ^ n = 1 → t = 1 := by
  have hle : Subgroup.closure E ≤ principalUnitSubgroup v ℓ hval_ell_lt :=
    (Subgroup.closure_le _).mpr fun t ht => hE t ht
  intro t ht n hn hpow
  exact principalUnit_eq_one_of_pow_eq_one v ℓ hℓ hval_nat hval_ell_lt hval_ell_ne
    hval_coprime (hle ht) hn hpow

/-! ## Excursion operators (Proposition 25.2, Steps 6–7) -/

/-- The simultaneous eigenspace for the entire family, allowing arbitrary index types. -/
def excursionEigenspace {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    (S : I → Module.End k V) (ν : I → k) : Submodule k V :=
  ⨅ i, (S i).eigenspace (ν i)

theorem mem_excursionEigenspace_iff {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    (S : I → Module.End k V) (ν : I → k) (y : V) :
    y ∈ excursionEigenspace S ν ↔ ∀ i, S i y = ν i • y := by
  simp only [excursionEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- The nilpotence exponent can depend on both the operator and the vector. -/
noncomputable def genEigenspace {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    (S : I → Module.End k V) (ν : I → k) : Submodule k V :=
  ⨅ i, (S i).maxGenEigenspace (ν i)

theorem excursionEigenspace_le_genEigenspace {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S : I → Module.End k V) (ν : I → k) :
    excursionEigenspace S ν ≤ genEigenspace S ν :=
  iInf_mono fun _ => Module.End.eigenspace_le_maxGenEigenspace

/-- Transfer (25.9) through the pairing using nondegeneracy in the second variable. -/
theorem hecke_eigen_of_selfAdjoint_pairing {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (B : V →ₗ[k] V →ₗ[k] k)
    (hnondeg : ∀ y : V, (∀ h : V, B h y = 0) → y = 0)
    (T : Module.End k V) (hsa : ∀ h y : V, B (T h) y = B h (T y))
    (c : k) (f : V) (hpair : ∀ h : V, B (T h) f = c * B h f) : T f = c • f := by
  apply sub_eq_zero.mp
  apply hnondeg
  intro h
  rw [map_sub, map_smul, smul_eq_mul, ← hsa, hpair, sub_self]

/-- One differing excursion eigenvalue suffices to annihilate a generalized space.
This argument requires neither a splitting field nor a simultaneous decomposition. -/
theorem functional_vanishes_on_ne_genEigenspace {k V I : Type*}
    [Field k] [AddCommGroup V] [Module k V]
    (S : I → Module.End k V) (νδ μ : I → k) (L : V →ₗ[k] k)
    (hL : ∀ i (h : V), L (S i h) = νδ i * L h) (hne : ∃ i, μ i ≠ νδ i) :
    ∀ h ∈ genEigenspace S μ, L h = 0 := by
  obtain ⟨i, hi⟩ := hne
  intro h hh
  obtain ⟨n, hn⟩ := ((S i).mem_maxGenEigenspace (μ i) h).mp
    ((Submodule.mem_iInf _).mp hh i)
  have hshift (m : ℕ) :
      L (((S i - μ i • 1) ^ m) h) = (νδ i - μ i) ^ m * L h := by
    induction m with
    | zero => rw [pow_zero, one_apply_eq_self, pow_zero, one_mul]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, map_sub, map_smul, smul_eq_mul, hL, ← sub_mul, ih,
        pow_succ', mul_assoc]
  have hz := hshift n
  rw [hn, map_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero n (sub_ne_zero.mpr hi.symm))

/-- The commuting shifts preserve the joint generalized space and act locally
nilpotently there, so the common kernel theorem applies to that space itself. -/
theorem prop25_2_step7_common_kernel_of_genEigenspace {k V I : Type*}
    [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S : I → Module.End k V) (hcomm : ∀ i j, Commute (S i) (S j))
    (νδ : I → k) (hgen : genEigenspace S νδ ≠ ⊥) : excursionEigenspace S νδ ≠ ⊥ := by
  let A := fun i => S i - νδ i • 1
  have hA (i j : I) : Commute (A i) (A j) :=
    ((hcomm i j).sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  have hnil (i : I) (x : V) (hx : x ∈ genEigenspace S νδ) : ∃ n : ℕ, (A i ^ n) x = 0 :=
    ((S i).mem_maxGenEigenspace (νδ i) x).mp ((Submodule.mem_iInf _).mp hx i)
  have hstable (j : I) (x : V) (hx : x ∈ genEigenspace S νδ) :
      A j x ∈ genEigenspace S νδ := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    obtain ⟨n, hn⟩ := hnil i x hx
    refine ((S i).mem_maxGenEigenspace (νδ i) _).mpr ⟨n, ?_⟩
    have he : (A i ^ n) (A j x) = A j ((A i ^ n) x) :=
      DFunLike.congr_fun ((hA i j).pow_left n).eq x
    exact he.trans (by rw [hn, map_zero])
  obtain ⟨y, _, hy, hker⟩ :=
    exists_common_kernel A hA (genEigenspace S νδ) hgen hstable hnil
  exact (Submodule.ne_bot_iff _).mpr
    ⟨y, (mem_excursionEigenspace_iff S νδ y).mpr (fun i => sub_eq_zero.mp (hker i)), hy⟩

/-- From (25.8) and a nonzero trace functional, obtain a strict eigenvector.
The vector witnessing nonvanishing of the functional need not be an eigenvector. -/
theorem prop25_2_step7_occurrence {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S : I → Module.End k V) (hcomm : ∀ i j, Commute (S i) (S j))
    (νδ : I → k) (L : V →ₗ[k] k) (hL_eig : ∀ i (h : V), L (S i h) = νδ i * L h)
    (hL_ne : ∃ h : V, L h ≠ 0) : excursionEigenspace S νδ ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hL_ne
  obtain ⟨y, hy, heig⟩ := exists_joint_of_pairing S hcomm νδ L hL_eig x hx
  exact (Submodule.ne_bot_iff _).mpr ⟨y, (mem_excursionEigenspace_iff S νδ y).mpr heig, hy⟩

/-! ## From the auxiliary level to the Part 5 branch of reciprocity -/

/-- Inputs for Theorem 25.5, indexed by a simple triple and a parameter.
The cusp space and the trace functional are at the auxiliary level. The data
include the consequences of Propositions 21.12, 24.4 and 24.6 needed here.
The last field takes the torsion-freeness in Proposition 25.3(ii) as an argument. -/
structure Theorem255Data {SimpleTriple Param K Γ₀ : Type*} (Level : Type*)
    [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (simpleType : SimpleTriple → SimpleQuasiSplitType)
    (v : Valuation K Γ₀) (ℓ : ℕ) (hval_ell_lt : v (ℓ : K) < 1)
    (CuspSpace : SimpleTriple → Param → Type*) (ExcursionIdx : SimpleTriple → Param → Type*)
    [∀ x δ, AddCommGroup (CuspSpace x δ)] [∀ x δ, Module K (CuspSpace x δ)]
    [∀ x δ, FiniteDimensional K (CuspSpace x δ)] where
  hasFinCent : SimpleTriple → Param → Prop
  isFullCurve : SimpleTriple → Prop
  levelU : SimpleTriple → Level
  levelAux : SimpleTriple → Param → Level
  hasNonzeroFixed : SimpleTriple → Param → Level → Prop
  excursionOp : ∀ x δ, ExcursionIdx x δ → Module.End K (CuspSpace x δ)
  excursionOp_comm : ∀ x δ, (simpleType x).branch = .thm25_5 → hasFinCent x δ →
    ∀ i j, Commute (excursionOp x δ i) (excursionOp x δ j)
  targetEigen : ∀ x δ, ExcursionIdx x δ → K
  traceFunctional : ∀ x δ, CuspSpace x δ →ₗ[K] K
  traceFunctional_eig : ∀ x δ, (simpleType x).branch = .thm25_5 → hasFinCent x δ →
    ∀ i (h : CuspSpace x δ),
      traceFunctional x δ (excursionOp x δ i h) = targetEigen x δ i * traceFunctional x δ h
  traceFunctional_ne_zero : ∀ x δ, (simpleType x).branch = .thm25_5 → hasFinCent x δ →
    ∃ h : CuspSpace x δ, traceFunctional x δ h ≠ 0
  excursion_to_fixed : ∀ x δ, (simpleType x).branch = .thm25_5 → hasFinCent x δ →
    excursionEigenspace (excursionOp x δ) (targetEigen x δ) ≠ ⊥ →
    hasNonzeroFixed x δ (levelAux x δ)
  step2_level_inclusion : ∀ x δ, (simpleType x).branch = .thm25_5 → hasFinCent x δ →
    ¬ isFullCurve x → hasNonzeroFixed x δ (levelAux x δ) → hasNonzeroFixed x δ (levelU x)
  auxEigenvalues : SimpleTriple → Param → Set Kˣ
  step3_eigenvalues_principalUnit : ∀ x δ, (simpleType x).branch = .thm25_5 → hasFinCent x δ →
    isFullCurve x → ∀ t ∈ auxEigenvalues x δ, t ∈ principalUnitSubgroup v ℓ hval_ell_lt
  prop25_3_remove_aux : ∀ x δ, (simpleType x).branch = .thm25_5 → hasFinCent x δ →
    isFullCurve x →
    (∀ t ∈ Subgroup.closure (auxEigenvalues x δ), ∀ n : ℕ, 0 < n → t ^ n = 1 → t = 1) →
    hasNonzeroFixed x δ (levelAux x δ) → hasNonzeroFixed x δ (levelU x)

/-- Step 1 uses only the trace identity and nonvanishing at the auxiliary level. -/
theorem theorem25_5_step1 {SimpleTriple Param Level K Γ₀ : Type*}
    [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    {simpleType : SimpleTriple → SimpleQuasiSplitType} {v : Valuation K Γ₀} {ℓ : ℕ}
    {hval_ell_lt : v (ℓ : K) < 1}
    {CuspSpace : SimpleTriple → Param → Type*} {ExcursionIdx : SimpleTriple → Param → Type*}
    [∀ x δ, AddCommGroup (CuspSpace x δ)] [∀ x δ, Module K (CuspSpace x δ)]
    [∀ x δ, FiniteDimensional K (CuspSpace x δ)]
    (ctx : Theorem255Data Level simpleType v ℓ hval_ell_lt CuspSpace ExcursionIdx)
    (x : SimpleTriple) (hx : (simpleType x).branch = .thm25_5)
    (δ : Param) (hδ : ctx.hasFinCent x δ) : ctx.hasNonzeroFixed x δ (ctx.levelAux x δ) := by
  apply ctx.excursion_to_fixed x δ hx hδ
  exact prop25_2_step7_occurrence (ctx.excursionOp x δ) (ctx.excursionOp_comm x δ hx hδ)
    (ctx.targetEigen x δ) (ctx.traceFunctional x δ) (ctx.traceFunctional_eig x δ hx hδ)
    (ctx.traceFunctional_ne_zero x δ hx hδ)

/-- Step 2 uses level inclusion on a proper open. Step 3 removes the auxiliary
point on the full curve after verifying Proposition 25.3(ii). -/
theorem theorem25_5_occurrence {SimpleTriple Param Level K Γ₀ : Type*}
    [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    {simpleType : SimpleTriple → SimpleQuasiSplitType} {v : Valuation K Γ₀} {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hval_nat : ∀ n : ℕ, v (n : K) ≤ 1)
    {hval_ell_lt : v (ℓ : K) < 1} (hval_ell_ne : v (ℓ : K) ≠ 0)
    (hval_coprime : ∀ r : ℕ, Nat.Prime r → r ≠ ℓ → v (r : K) = 1)
    {CuspSpace : SimpleTriple → Param → Type*} {ExcursionIdx : SimpleTriple → Param → Type*}
    [∀ x δ, AddCommGroup (CuspSpace x δ)] [∀ x δ, Module K (CuspSpace x δ)]
    [∀ x δ, FiniteDimensional K (CuspSpace x δ)]
    (ctx : Theorem255Data Level simpleType v ℓ hval_ell_lt CuspSpace ExcursionIdx)
    (x : SimpleTriple) (hx : (simpleType x).branch = .thm25_5)
    (δ : Param) (hδ : ctx.hasFinCent x δ) : ctx.hasNonzeroFixed x δ (ctx.levelU x) := by
  have haux := theorem25_5_step1 ctx x hx δ hδ
  by_cases hfull : ctx.isFullCurve x
  · have hE := ctx.step3_eigenvalues_principalUnit x δ hx hδ hfull
    have htf := subgroup_closure_torsionFree_of_principalUnit v ℓ hℓ hval_nat
      hval_ell_lt hval_ell_ne hval_coprime hE
    exact ctx.prop25_3_remove_aux x δ hx hδ hfull htf haux
  · exact ctx.step2_level_inclusion x δ hx hδ hfull haux

/-- Package exactly the triality and exceptional cases of Theorem 25.6. -/
theorem part5ExceptionalHypotheses_of_theorem25_5 {SimpleTriple Param Level K Γ₀ : Type*}
    [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    {simpleType : SimpleTriple → SimpleQuasiSplitType} {v : Valuation K Γ₀} {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hval_nat : ∀ n : ℕ, v (n : K) ≤ 1)
    {hval_ell_lt : v (ℓ : K) < 1} (hval_ell_ne : v (ℓ : K) ≠ 0)
    (hval_coprime : ∀ r : ℕ, Nat.Prime r → r ≠ ℓ → v (r : K) = 1)
    {CuspSpace : SimpleTriple → Param → Type*} {ExcursionIdx : SimpleTriple → Param → Type*}
    [∀ x δ, AddCommGroup (CuspSpace x δ)] [∀ x δ, Module K (CuspSpace x δ)]
    [∀ x δ, FiniteDimensional K (CuspSpace x δ)]
    (ctx : Theorem255Data Level simpleType v ℓ hval_ell_lt CuspSpace ExcursionIdx) :
    Part5ExceptionalHypotheses simpleType
      (fun x => ∀ δ, ctx.hasFinCent x δ → ctx.hasNonzeroFixed x δ (ctx.levelU x)) where
  hThm25_5 x hx δ hδ :=
    theorem25_5_occurrence hℓ hval_nat hval_ell_ne hval_coprime ctx x hx δ hδ

/-- Apply the reduction through Theorem 25.6 and Proposition 3.8. The same
representation works at every good place, with the conditional cuspidality
clause of Theorem 1.3. The classical branch remains an explicit input. -/
theorem theorem1_3_of_part2_and_theorem25_5
    {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*}
    {Param Level K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (red : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB
      SimpleTriple RepM RepH Satake)
    (v : Valuation K Γ₀) (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hval_nat : ∀ n : ℕ, v (n : K) ≤ 1)
    (hval_ell_lt : v (ℓ : K) < 1) (hval_ell_ne : v (ℓ : K) ≠ 0)
    (hval_coprime : ∀ r : ℕ, Nat.Prime r → r ≠ ℓ → v (r : K) = 1)
    {CuspSpace : SimpleTriple → Param → Type*} {ExcursionIdx : SimpleTriple → Param → Type*}
    [∀ x δ, AddCommGroup (CuspSpace x δ)] [∀ x δ, Module K (CuspSpace x δ)]
    [∀ x δ, FiniteDimensional K (CuspSpace x δ)]
    (ctx : Theorem255Data Level red.simpleType v ℓ hval_ell_lt CuspSpace ExcursionIdx)
    (hocc_iff : ∀ x, (∀ δ, ctx.hasFinCent x δ → ctx.hasNonzeroFixed x δ (ctx.levelU x)) →
      red.occurrence x)
    (hPart2 : Part2ClassicalHypotheses red.simpleType red.occurrence)
    (H : GroupH) (ρ : ParamH) :
    ∃ Pi : RepH, (red.centralizerFiniteModCenter H ρ → red.HCuspidal H Pi) ∧
      (∀ w ∈ red.goodPlaces H ρ, red.HSpherical H Pi w ∧
        red.satakeH H Pi w = red.paramClassH H ρ w) := by
  have hPart5 := part5ExceptionalHypotheses_of_theorem25_5 hℓ hval_nat hval_ell_ne
    hval_coprime ctx
  exact theorem1_3_of_branches red hPart2
    ⟨fun x hx => hocc_iff x (hPart5.hThm25_5 x hx)⟩ H ρ

/-! ## Rational ℓ-adic valuations and the depth-two boundary at 2 -/

/-- The ℓ-adic norm on ℚ as a multiplicative valuation with nonnegative rational values. -/
noncomputable def ratPadicValuation (ℓ : ℕ) [Fact (Nat.Prime ℓ)] : Valuation ℚ NNRat where
  toFun q := ⟨padicNorm ℓ q, padicNorm.nonneg q⟩
  map_zero' := NNRat.ext (padicNorm.zero (p := ℓ))
  map_one' := NNRat.ext (padicNorm.one (p := ℓ))
  map_mul' x y := NNRat.ext (padicNorm.mul (p := ℓ) x y)
  map_add_le_max' x y := by
    apply NNRat.coe_le_coe.mp
    erw [NNRat.coe_max]
    exact padicNorm.nonarchimedean (p := ℓ) (q := x) (r := y)

theorem ratPadicValuation_nat_le_one (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (n : ℕ) :
    ratPadicValuation ℓ (n : ℚ) ≤ 1 :=
  NNRat.coe_le_coe.mp (padicNorm.of_nat (p := ℓ) n)

theorem ratPadicValuation_prime_lt_one (ℓ : ℕ) [hp : Fact (Nat.Prime ℓ)] :
    ratPadicValuation ℓ (ℓ : ℚ) < 1 :=
  NNRat.coe_lt_coe.mp (padicNorm.padicNorm_p_lt_one_of_prime (p := ℓ))

theorem ratPadicValuation_prime_ne_zero (ℓ : ℕ) [hp : Fact (Nat.Prime ℓ)] :
    ratPadicValuation ℓ (ℓ : ℚ) ≠ 0 := by
  intro h
  exact padicNorm.ne_zero (p := ℓ) (q := (ℓ : ℚ)) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    (congrArg (fun x : NNRat => (x : ℚ)) h)

theorem ratPadicValuation_coprime_eq_one (ℓ : ℕ) [hp : Fact (Nat.Prime ℓ)]
    (r : ℕ) (hr : Nat.Prime r) (hne : r ≠ ℓ) : ratPadicValuation ℓ (r : ℚ) = 1 := by
  let : Fact (Nat.Prime r) := ⟨hr⟩
  exact NNRat.ext (padicNorm.padicNorm_of_prime_of_ne hne.symm)

theorem rat_principalUnit_torsionFree (ℓ : ℕ) [hp : Fact (Nat.Prime ℓ)] {x : ℚˣ}
    (hx : x ∈ principalUnitSubgroup (ratPadicValuation ℓ) ℓ (ratPadicValuation_prime_lt_one ℓ))
    {n : ℕ} (hn : 0 < n) (hpow : x ^ n = 1) : x = 1 :=
  principalUnit_eq_one_of_pow_eq_one (ratPadicValuation ℓ) ℓ hp.out
    (ratPadicValuation_nat_le_one ℓ) (ratPadicValuation_prime_lt_one ℓ)
    (ratPadicValuation_prime_ne_zero ℓ) (ratPadicValuation_coprime_eq_one ℓ) hx hn hpow

/-- At 2 the element 5 attains the bound, while the order-two unit -1 misses it. -/
theorem rat_two_five_mem_and_neg_one_not_mem :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩;
    (Units.mk0 (5 : ℚ) (by norm_num) ∈
      principalUnitSubgroup (ratPadicValuation 2) 2 (ratPadicValuation_prime_lt_one 2)) ∧
    ((-1 : ℚˣ) ∉ principalUnitSubgroup (ratPadicValuation 2) 2
      (ratPadicValuation_prime_lt_one 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rw [mem_principalUnitSubgroup_iff, Units.val_mk0,
      show (5 : ℚ) - 1 = ((2 : ℕ) : ℚ) ^ 2 by norm_num, map_pow]
  · intro h
    rw [mem_principalUnitSubgroup_iff, Units.val_neg, Units.val_one,
      show (-1 : ℚ) - 1 = -((2 : ℕ) : ℚ) by norm_num, Valuation.map_neg, pow_two] at h
    exact (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (ratPadicValuation_prime_ne_zero 2))
      (ratPadicValuation_prime_lt_one 2)).not_ge h

/-! ## A nonsplit extension of two eigenlines with the same eigenvalue -/

/-- The Jordan block sending (x, y) to (3x + y, 3y). -/
def sampleJordanOp : Module.End ℚ (ℚ × ℚ) :=
  ((3 : ℚ) • LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod
    ((3 : ℚ) • LinearMap.snd ℚ ℚ ℚ)

/-- Projection to the second coordinate vanishes on the eigenline spanned by (1, 0). -/
def sampleTraceFunctional : (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.snd ℚ ℚ ℚ

/-- The functional detects (0, 1), from which Step 7 extracts a genuine eigenvector. -/
theorem sample_jordan_excursion_occurrence :
    excursionEigenspace (fun (_ : Unit) => sampleJordanOp) (fun _ => (3 : ℚ)) ≠ ⊥ := by
  apply prop25_2_step7_occurrence _ (fun _ _ => Commute.refl _) _ sampleTraceFunctional
  · intro _ h
    rfl
  · exact ⟨(0, 1), one_ne_zero⟩

end Liuxiv.ExceptionalReciprocityAssembly
