import New.Derivatives.Vacuum.ThetaModelFrame
import New.Reduction.Data.Existence

/-!
# Large primes that split completely in the stage field

For a totally real field `k`, parameters `P` and a stage `s`, there are arbitrarily large primes
that split completely in `E = P.E s`. This is the last hypothesis `h_split` of
`ERH.ThetaModel.exists_of_torsion_readings` and of
`New.Parameters.isAlgebraic_coeff_finHeisenbergOp_of_upper` (`ThetaModelFrame.lean`), which prove
clause (iii) of the field `frame` of `ERH.ThetaModel` at such a prime.

## Main statement

* `New.Parameters.exists_gt_prime_splitsCompletely_E`: for every bound `B` there is a prime
  `p > B` that splits completely in `P.E s`. The prime is taken in a logarithmic window, congruent
  to `1` modulo `P.q₂ s ^ 2` and split in the Galois closure of `P.F`
  (`New.exists_split_prime_modEq_one_log_mem`, `New.Parameters.splitsCompletely_E_of_modEq_one`).
-/

open NumberField Filter

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- For every bound `B` there is a prime `p > B` that splits completely in the stage field
`P.E s`. -/
theorem exists_gt_prime_splitsCompletely_E (P : Parameters k) (s B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ SplitsCompletely (P.E s) p := by
  have hq_pos : 0 < P.q₂ s ^ 2 :=
    pow_pos (pow_pos (mul_pos (NeZero.pos P.q₀) P.d_prime.pos) _) _
  have : NeZero (P.q₂ s ^ 2) := ⟨hq_pos.ne'⟩
  obtain ⟨W, hW, hW_ge⟩ := ((exists_split_prime_modEq_one_log_mem (galoisClosureC P.F) 1).and
    (eventually_ge_atTop (max ((P.q₂ s ^ 2 : ℕ) : ℝ) (Real.log (B + 1))))).exists
  obtain ⟨p, hp, h_mod, h_gal, h_log⟩ := hW (P.q₂ s ^ 2)
    (by rw [pow_one]; exact (le_max_left _ _).trans hW_ge) W ⟨le_rfl, by rw [pow_one]⟩
  refine ⟨p, ?_, hp, P.splitsCompletely_E_of_modEq_one hp h_mod h_gal⟩
  have h1 : Real.log (B + 1) ≤ Real.log p := ((le_max_right _ _).trans hW_ge).trans h_log.1
  have h2 : (B : ℝ) + 1 ≤ p :=
    (Real.log_le_log_iff (by positivity) (by exact_mod_cast hp.pos)).1 h1
  have h3 : B + 1 ≤ p := by exact_mod_cast h2
  omega

/-- A split-unit scaling profile and all the conjugate cyclotomic weights
needed by the host model lie in one finite extension of the given field. -/
theorem exists_field_of_splitProfile (P : Parameters k) (s : ℕ) (t : P.Φ s → ℂ)
    (unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ∀ τ, ‖ιₚ (t τ)‖ = 1) (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ K ≤ F ∧ (∀ τ, t τ ≠ 0 ∧ t τ ∈ F) ∧
      ∀ (τ : P.Φ s) (j : ℕ), star (Φ τ (P.ζ s ^ j)) ∈ F := by
  classical
  obtain ⟨p, -, hp, split⟩ := P.exists_gt_prime_splitsCompletely_E s 0
  let : Fact p.Prime := ⟨hp⟩
  have alg (τ) : IsAlgebraic ℚ (t τ) :=
    New.isAlgebraic_of_norm_complexToCp_le (ℓ := p) (c := 1) fun ι ↦ by
      let : PadicPlace p := ⟨complexToCp ι⟩
      exact (unit p split τ).le
  have ne (τ) : t τ ≠ 0 := by
    let : PadicPlace p := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p)) (algebraMap ℚ ℂ).injective
      (algebraMap ℚ (PadicAlgCl p)).injective).choose⟩
    intro hz
    simpa [hz] using unit p split τ
  let z := fun τ : P.Φ s ↦ star (Φ τ (P.ζ s))
  have cycl (τ) : IsAlgebraic ℚ (z τ) := by
    let f := ((starRingEnd ℂ).comp (Φ τ)).toRatAlgHom
    exact ((isIntegral_algHom_iff f f.injective).2 (Algebra.IsIntegral.isIntegral (P.ζ s))).isAlgebraic
  let B : Finset ℂ := Finset.univ.image t ∪ Finset.univ.image z
  let F := K ⊔ IntermediateField.adjoin ℚ (B : Set ℂ)
  have mem {x : ℂ} (h : x ∈ B) : x ∈ F :=
    (le_sup_right : IntermediateField.adjoin ℚ (B : Set ℂ) ≤ F) (IntermediateField.subset_adjoin ℚ _ h)
  refine ⟨F, New.numberField_sup_adjoin_finset B ?_, le_sup_left, fun τ ↦
    ⟨ne τ, mem (Finset.mem_union_left _ (Finset.mem_image_of_mem t (Finset.mem_univ τ)))⟩, fun τ j ↦ ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp h
      exact alg τ
    · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp h
      exact cycl τ
  · simpa only [z, map_pow, star_pow, zpow_natCast] using F.pow_mem
      (mem (Finset.mem_union_right _ (Finset.mem_image_of_mem z (Finset.mem_univ τ)))) j

end New.Parameters
