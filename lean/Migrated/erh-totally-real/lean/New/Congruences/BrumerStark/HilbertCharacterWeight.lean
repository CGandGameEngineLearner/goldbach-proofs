import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! # The rank-one obstruction for cuspidal Hilbert Frobenius roots

The logarithms of real units force the infinity type of an algebraic Hecke
character of a totally real field to be parallel. Hence a single strict
cuspidal bound on the quotient of two Frobenius roots forces an algebraic
character realizing their quotient to have finite order.

The Dirichlet unit argument is the one used in the release proof
`HeckeCharParallelWeight`. The norm and finite-order conclusions here are for
the standalone idelic character used by the native Galois theory.
-/

noncomputable section

open NumberField New Finset
open scoped NumberField

namespace ERH.DKRibet

private theorem const_of_sum_mul_log_norm_unit_eq_zero {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (a : (F →+* ℂ) → ℤ)
    (ha : ∀ u : (NumberField.RingOfIntegers F)ˣ,
      ∑ φ : F →+* ℂ, (a φ : ℝ) * Real.log ‖φ ((u : NumberField.RingOfIntegers F) : F)‖ = 0) :
    ∀ φ φ' : F →+* ℂ, a φ = a φ' := by
  have inj : ∀ φ ψ : F →+* ℂ, NumberField.InfinitePlace.mk φ = NumberField.InfinitePlace.mk ψ →
      φ = ψ := by
    intro φ ψ h
    rcases NumberField.InfinitePlace.mk_eq_iff.mp h with h1 | h1
    · exact h1
    · rwa [NumberField.ComplexEmbedding.isReal_iff.mp
        (NumberField.IsTotallyReal.complexEmbedding_isReal φ)] at h1
  have hsum : ∀ u : (NumberField.RingOfIntegers F)ˣ,
      ∑ φ : F →+* ℂ, Real.log ‖φ ((u : NumberField.RingOfIntegers F) : F)‖ = 0 := by
    intro u
    rw [← NumberField.Units.sum_mult_mul_log u]
    refine Fintype.sum_bijective (fun φ => NumberField.InfinitePlace.mk φ)
      ⟨fun φ ψ h => inj φ ψ h, fun w => ⟨w.embedding, NumberField.InfinitePlace.mk_embedding w⟩⟩
      _ _ (fun φ => ?_)
    simp [NumberField.IsTotallyReal.mult_eq, NumberField.InfinitePlace.apply]
  have : Nonempty (F →+* ℂ) := ⟨(Classical.arbitrary (NumberField.InfinitePlace F)).embedding⟩
  obtain ⟨φ₀, hφ₀⟩ := Finite.exists_min a
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit F
    (NumberField.InfinitePlace.mk φ₀)
  have hneg : ∀ φ : F →+* ℂ, φ ≠ φ₀ →
      Real.log ‖φ ((u : NumberField.RingOfIntegers F) : F)‖ < 0 := by
    intro φ hφ
    have := hu (NumberField.InfinitePlace.mk φ) (fun h => hφ (inj _ _ h))
    simpa [NumberField.InfinitePlace.apply] using this
  have h0 : ∑ φ : F →+* ℂ, ((a φ : ℝ) - a φ₀) *
      Real.log ‖φ ((u : NumberField.RingOfIntegers F) : F)‖ = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ha u, hsum u, mul_zero, sub_zero]
  have hle : ∀ φ ∈ (Finset.univ : Finset (F →+* ℂ)), ((a φ : ℝ) - a φ₀) *
      Real.log ‖φ ((u : NumberField.RingOfIntegers F) : F)‖ ≤ 0 := by
    intro φ _
    by_cases hφ : φ = φ₀
    · subst hφ
      simp
    · have h1 : (0 : ℝ) ≤ (a φ : ℝ) - a φ₀ := by
        have := hφ₀ φ
        rw [sub_nonneg]; exact_mod_cast this
      exact mul_nonpos_of_nonneg_of_nonpos h1 (hneg φ hφ).le
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp h0
  have key : ∀ φ : F →+* ℂ, a φ = a φ₀ := by
    intro φ
    by_cases hφ : φ = φ₀
    · rw [hφ]
    · have := hz φ (Finset.mem_univ _)
      rcases mul_eq_zero.mp this with h | h
      · have : (a φ : ℝ) = a φ₀ := by linarith
        exact_mod_cast this
      · exact absurd h (hneg φ hφ).ne
  intro φ φ'
  rw [key φ, key φ']

/-- An algebraic character of a totally real field has one common exponent
at all real embeddings. -/
theorem hilbert_character_parallel {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : AlgHeckeChar F) : ∃ d : ℤ, ∀ σ, θ.infinityType σ = d := by
  classical
  obtain hconst := const_of_sum_mul_log_norm_unit_eq_zero θ.infinityType
  have logs (u : (𝓞 F)ˣ) : ∑ σ : F →+* ℂ, (θ.infinityType σ : ℝ) * Real.log ‖σ ((u : 𝓞 F) : F)‖ = 0 := by
    let x : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
    have hx : principalIdele x ∈ idelesUnitOff (∅ : Set (FinPlace F)) := by
      apply principalIdele_mem_idelesUnitOff.mpr
      intro v _
      exact (v.valuationOfNeZero_eq x).symm.trans (by simp [x])
    let H := θ.character.ker
    have ht : H.relIndex (idelesUnitOff ∅) ≠ 0 := isCompact_idelesUnitOff_empty.relIndex_ne_zero θ.property.1
    have hp := H.pow_relIndex_mem hx
    change θ.character ((principalIdele x) ^ _) = 1 at hp
    rw [map_pow] at hp
    have normOne : ‖(θ.character (principalIdele x) : ℂ)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (congrArg Units.val hp) ht
    have h := congrArg (fun z : ℂ ↦ Real.log ‖z‖) (θ.property.2 x)
    simp only [normOne, Real.log_one, norm_prod, norm_zpow] at h
    rw [Real.log_prod (fun σ _ ↦ zpow_ne_zero _ (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (Units.ne_zero x))))] at h
    simpa [Real.log_zpow, neg_mul, x] using h
  obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := ⟨(Classical.arbitrary (InfinitePlace F)).embedding⟩
  exact ⟨θ.infinityType σ₀, fun σ ↦ hconst logs σ σ₀⟩

/-- The complex absolute value on every finite idele is the norm character to
the parallel exponent. This formula holds after any conjugation of the values. -/
theorem hilbert_character_norm {F : Type} [Field F] [NumberField F] (θ : AlgHeckeChar F)
    {d : ℤ} (hd : ∀ σ, θ.infinityType σ = d) (y : (𝔸f F)ˣ) (τ : ℂ →+* ℂ) :
    ‖τ (θ.character y)‖ = finIdeleAbs y ^ d := by
  obtain ⟨N, hN, γ, hu, hγ⟩ := θ.exists_pow_eq_prod y
  have hprod := AlgHeckeChar.prod_norm_map_embeddings_eq_inv_finIdeleAbs_pow y hu τ
  apply (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg ideleAbs_pos.le _) hN.ne').1
  calc ‖τ (θ.character y)‖ ^ N = ∏ σ : F →+* ℂ, ‖τ (σ γ)‖ ^ (-θ.infinityType σ) := by
         simp [← norm_pow, ← map_pow, hγ, AlgHeckeChar.character, AlgHeckeChar.infinityType]
       _ = (finIdeleAbs y ^ d) ^ N := by
         simp only [hd, Finset.prod_zpow, hprod, inv_zpow', neg_neg, ← zpow_natCast, zpow_comm]

/-- A squared root ratio has even infinity type. A strict root bound at
one prime then forces its weight to vanish and its character to have finite order. -/
theorem finite_order_hilbert_character_of_root_ratio {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : AlgHeckeChar F) (y : (𝔸f F)ˣ) (τ : ℂ →+* ℂ) (hy : finIdeleAbs y < 1)
    (evenWeight : ∀ σ, Even (θ.infinityType σ))
    (lower : finIdeleAbs y ^ 2 < ‖τ (θ.character y)‖)
    (upper : ‖τ (θ.character y)‖ < ((finIdeleAbs y)⁻¹) ^ 2) :
    θ.infinityType = 0 ∧ IsOfFinOrder θ.character := by
  obtain ⟨d, hd⟩ := hilbert_character_parallel θ
  rw [hilbert_character_norm θ hd y τ] at lower upper
  have hpos : 0 < finIdeleAbs y := ideleAbs_pos
  have h₁ : d < 2 := (zpow_lt_zpow_iff_right_of_lt_one₀ hpos hy).mp
    (by simpa only [zpow_ofNat] using lower : finIdeleAbs y ^ (2 : ℤ) < finIdeleAbs y ^ d)
  have h₂ : -2 < d := (zpow_lt_zpow_iff_right_of_lt_one₀ hpos hy).mp
    (by simpa only [zpow_neg, zpow_ofNat, inv_pow] using upper : finIdeleAbs y ^ d < finIdeleAbs y ^ (-2 : ℤ))
  let σ : F →+* ℂ := (Classical.choice (inferInstance : Nonempty (F →+* ℂ)))
  obtain ⟨b, hb⟩ := evenWeight σ
  rw [hd σ] at hb
  obtain rfl : d = 0 := by omega
  refine ⟨funext hd, ?_⟩
  have hindex := finiteIndex_idele_subgroup_of_isOpen θ.character.ker θ.property.1 (by
    intro x _
    apply Units.ext
    exact (θ.property.2 x).trans (by simp [hd]))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hindex.index_ne_zero.pos, MonoidHom.ext fun x ↦ ?_⟩
  simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow] using MonoidHom.mem_ker.mp (θ.character.ker.pow_index_mem x)

end ERH.DKRibet
