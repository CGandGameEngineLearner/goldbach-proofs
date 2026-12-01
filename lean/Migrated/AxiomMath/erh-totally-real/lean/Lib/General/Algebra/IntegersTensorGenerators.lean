import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Generators of `𝓞 E₁ ⊗ R` over `𝓞 E₀ ⊗ R` modulo a maximal ideal

Let `E₁ / E₀` be an extension of number fields of degree `r` and `R` a commutative ring.

* `New.exists_integers_generators_mod_maximal`: for a maximal ideal `𝔭` of `𝓞 E₀` there are `r`
  elements of `𝓞 E₁` that generate `𝓞 E₁` over `𝓞 E₀` modulo `𝔭 𝓞 E₁`. (Lifts of a basis of
  `𝓞 E₁ ⧸ 𝔭 𝓞 E₁` over the residue field are linearly independent over `E₀`, so there are at
  most `r` of them.)

* `New.exists_tensor_generators_mod_maximal`: for a maximal ideal `𝔪` of `𝓞 E₀ ⊗[ℤ] R` whose
  contraction to `𝓞 E₀` is not zero, there are `r` elements of `𝓞 E₁ ⊗[ℤ] R` that generate it
  over `𝓞 E₀ ⊗[ℤ] R` modulo `𝔪 (𝓞 E₁ ⊗[ℤ] R)`.

This is the hypothesis on the algebra in `New.exists_generator_of_power_surjection`.
-/

open scoped TensorProduct NumberField

namespace New

variable (E₀ E₁ : Type*) [Field E₀] [NumberField E₀] [Field E₁] [NumberField E₁] [Algebra E₀ E₁]

/-- **Generators of `𝓞 E₁` over `𝓞 E₀` modulo a maximal ideal.** -/
theorem exists_integers_generators_mod_maximal (𝔭 : Ideal (𝓞 E₀)) [h𝔭 : 𝔭.IsMaximal] :
    ∃ b : Fin (Module.finrank E₀ E₁) → 𝓞 E₁, ∀ c : 𝓞 E₁,
      ∃ a : Fin (Module.finrank E₀ E₁) → 𝓞 E₀,
        c - ∑ j, a j • b j ∈ 𝔭.map (algebraMap (𝓞 E₀) (𝓞 E₁)) := by
  classical
  let 𝔓 : Ideal (𝓞 E₁) := 𝔭.map (algebraMap (𝓞 E₀) (𝓞 E₁))
  let κ := 𝓞 E₀ ⧸ 𝔭
  let _ : Field κ := Ideal.Quotient.field 𝔭
  let Q := 𝓞 E₁ ⧸ 𝔓
  have : Module.Finite κ Q := Module.Finite.of_restrictScalars_finite (𝓞 E₀) κ Q
  let d := Module.finrank κ Q
  let v : Module.Basis (Fin d) κ Q := Module.finBasis κ Q
  choose b' hb' using fun j ↦ Ideal.Quotient.mk_surjective (v j)
  -- the lifts are linearly independent over `E₀`
  have hli : LinearIndependent E₀ (fun j ↦ algebraMap (𝓞 E₁) E₁ (b' j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j₀
    by_contra hj₀
    obtain ⟨a, ha, i, -, hi⟩ := Ideal.exist_integer_multiples_notMem (K := E₀)
      (Ideal.IsPrime.ne_top h𝔭.isPrime) Finset.univ g (Finset.mem_univ j₀) hj₀
    choose n hn using fun j ↦ ha j (Finset.mem_univ j)
    have hsum : ∑ j, n j • b' j = 0 := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [map_zero]
      have h1 : algebraMap (𝓞 E₁) E₁ (∑ j, n j • b' j) =
          a • ∑ j, g j • algebraMap (𝓞 E₁) E₁ (b' j) := by
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
          IsScalarTower.algebraMap_apply (𝓞 E₀) E₀ E₁, hn j, smul_smul, Algebra.smul_def]
      rw [h1, hg, smul_zero]
    have hq : ∑ j, (Ideal.Quotient.mk 𝔭 (n j) : κ) • v j = 0 := by
      have h2 := congrArg (Ideal.Quotient.mk 𝔓) hsum
      rw [map_sum, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hb' j]
      rfl
    have h0 := Fintype.linearIndependent_iff.mp v.linearIndependent _ hq i
    apply hi
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨n i, Ideal.Quotient.eq_zero_iff_mem.mp h0, hn i⟩
  have hd : d ≤ Module.finrank E₀ E₁ := by
    simpa using hli.fintype_card_le_finrank
  -- pad with zeros
  let F (a' : Fin d → 𝓞 E₀) (k : ℕ) : 𝓞 E₁ := if h : k < d then a' ⟨k, h⟩ • b' ⟨k, h⟩ else 0
  have hF (a' : Fin d → 𝓞 E₀) :
      ∑ j : Fin (Module.finrank E₀ E₁), F a' j = ∑ i : Fin d, a' i • b' i := by
    rw [Fin.sum_univ_eq_sum_range (F a'), ← Finset.sum_subset (Finset.range_subset_range.mpr hd)
      (fun k _ hk ↦ by simp [F, Finset.mem_range.not.mp hk]),
      ← Fin.sum_univ_eq_sum_range (F a')]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [F]
  refine ⟨fun j ↦ if h : (j : ℕ) < d then b' ⟨j, h⟩ else 0, fun c ↦ ?_⟩
  choose a' ha' using fun i ↦ Ideal.Quotient.mk_surjective (v.repr (Ideal.Quotient.mk 𝔓 c) i)
  refine ⟨fun j ↦ if h : (j : ℕ) < d then a' ⟨j, h⟩ else 0, ?_⟩
  have h3 : ∑ j : Fin (Module.finrank E₀ E₁),
      (if h : (j : ℕ) < d then a' ⟨j, h⟩ else 0) • (if h : (j : ℕ) < d then b' ⟨j, h⟩ else 0) =
      ∑ j : Fin (Module.finrank E₀ E₁), F a' j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : (j : ℕ) < d <;> simp [F, h]
  rw [h3, hF a', ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum]
  conv_lhs => rw [← v.sum_repr (Ideal.Quotient.mk 𝔓 c)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ha' i, ← hb' i]
  rfl

variable (R : Type*) [CommRing R]

/-- The map `𝓞 E₀ ⊗ R → 𝓞 E₁ ⊗ R`. -/
def integersTensorMap : (𝓞 E₀ ⊗[ℤ] R) →+* (𝓞 E₁ ⊗[ℤ] R) :=
  (Algebra.TensorProduct.map (algebraMap (𝓞 E₀) (𝓞 E₁)).toIntAlgHom (AlgHom.id ℤ R)).toRingHom

omit [NumberField E₀] [NumberField E₁] in
@[simp] lemma integersTensorMap_tmul (a : 𝓞 E₀) (x : R) :
    integersTensorMap E₀ E₁ R (a ⊗ₜ x) = algebraMap (𝓞 E₀) (𝓞 E₁) a ⊗ₜ x := rfl

/-- **Generators of `𝓞 E₁ ⊗ R` over `𝓞 E₀ ⊗ R` modulo a maximal ideal.** -/
theorem exists_tensor_generators_mod_maximal (𝔪 : Ideal (𝓞 E₀ ⊗[ℤ] R)) [h𝔪 : 𝔪.IsMaximal]
    (hne : 𝔪.comap (Algebra.TensorProduct.includeLeftRingHom : 𝓞 E₀ →+* 𝓞 E₀ ⊗[ℤ] R) ≠ ⊥) :
    ∃ s : Fin (Module.finrank E₀ E₁) → 𝓞 E₁ ⊗[ℤ] R, ∀ b : 𝓞 E₁ ⊗[ℤ] R,
      ∃ c : Fin (Module.finrank E₀ E₁) → 𝓞 E₀ ⊗[ℤ] R,
        b - ∑ j, integersTensorMap E₀ E₁ R (c j) * s j ∈ 𝔪.map (integersTensorMap E₀ E₁ R) := by
  classical
  let incl : 𝓞 E₀ →+* 𝓞 E₀ ⊗[ℤ] R := Algebra.TensorProduct.includeLeftRingHom
  let 𝔭 : Ideal (𝓞 E₀) := 𝔪.comap incl
  have h𝔭 : 𝔭.IsPrime := Ideal.comap_isPrime incl 𝔪
  have : 𝔭.IsMaximal := h𝔭.isMaximal hne
  obtain ⟨b, hb⟩ := exists_integers_generators_mod_maximal E₀ E₁ 𝔭
  -- an element of `𝔭 𝓞 E₁`, tensored with anything, lies in `𝔪 (𝓞 E₁ ⊗ R)`
  have key (γ : 𝓞 E₁) (hγ : γ ∈ 𝔭.map (algebraMap (𝓞 E₀) (𝓞 E₁))) (x : R) :
      γ ⊗ₜ[ℤ] x ∈ 𝔪.map (integersTensorMap E₀ E₁ R) := by
    induction hγ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨π, hπ, rfl⟩ := hy
      have h1 : algebraMap (𝓞 E₀) (𝓞 E₁) π ⊗ₜ[ℤ] x =
          integersTensorMap E₀ E₁ R (incl π) * ((1 : 𝓞 E₁) ⊗ₜ[ℤ] x) := by
        change _ = (algebraMap (𝓞 E₀) (𝓞 E₁) π ⊗ₜ[ℤ] (1 : R)) * ((1 : 𝓞 E₁) ⊗ₜ[ℤ] x)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hπ)
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add y z _ _ hy hz => rw [TensorProduct.add_tmul]; exact add_mem hy hz
    | smul c y _ hy =>
      have h2 : (c • y) ⊗ₜ[ℤ] x = (c ⊗ₜ[ℤ] (1 : R)) * (y ⊗ₜ[ℤ] x) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul]
      rw [h2]
      exact Ideal.mul_mem_left _ _ hy
  refine ⟨fun j ↦ b j ⊗ₜ[ℤ] (1 : R), fun t ↦ ?_⟩
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨a, ha⟩ := hb c
    refine ⟨fun j ↦ a j ⊗ₜ[ℤ] x, ?_⟩
    have h3 : c ⊗ₜ[ℤ] x - ∑ j, integersTensorMap E₀ E₁ R (a j ⊗ₜ[ℤ] x) * (b j ⊗ₜ[ℤ] (1 : R)) =
        (c - ∑ j, a j • b j) ⊗ₜ[ℤ] x := by
      rw [TensorProduct.sub_tmul, TensorProduct.sum_tmul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integersTensorMap_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.smul_def]
    rw [h3]
    exact key _ ha x
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁
    obtain ⟨c₂, hc₂⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    have h4 : t₁ + t₂ - ∑ j, integersTensorMap E₀ E₁ R ((c₁ + c₂) j) * (b j ⊗ₜ[ℤ] (1 : R)) =
        (t₁ - ∑ j, integersTensorMap E₀ E₁ R (c₁ j) * (b j ⊗ₜ[ℤ] (1 : R))) +
          (t₂ - ∑ j, integersTensorMap E₀ E₁ R (c₂ j) * (b j ⊗ₜ[ℤ] (1 : R))) := by
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      abel
    rw [h4]
    exact add_mem hc₁ hc₂

end New
