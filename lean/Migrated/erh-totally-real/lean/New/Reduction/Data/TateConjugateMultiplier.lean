import New.Reduction.Data.TateReciprocityClass

/-! # The arithmetic multiplier on the two conjugate readings

The two automorphisms used in the symmetrized theta comparison have
multipliers represented by a single idele and its complex conjugate.
Their common cyclotomic and global polarization factors agree exactly. -/

noncomputable section

open NumberField Finset
open scoped Classical

namespace New.CMType

variable (E : Type) [Field E] [CMType E] [Algebra E Ω]

omit [Algebra E Ω] in
private theorem map_tateMarks_cmConj :
    (tateMarks E).map (tatePerm E cmConj).toEmbedding = (tateMarks E)ᶜ := by
  ext ρ
  rw [mem_map_equiv, mem_compl]
  have h : (tatePerm E cmConj).symm ρ = tateAction E cmConj ρ := by
    apply AlgHom.ext
    intro x
    exact cmConj.symm_apply_eq.mpr (cmConj_cmConj _).symm
  rw [h, mem_tateMarks_conjugate]

theorem tateHalfTransfer_conj (g : Gal(Ω/ℚ)) :
    tateHalfTransfer E (cmConj * g * cmConj) =
      tateConjClass E (tateHalfTransfer E g) := by
  let w := tateSystem E
  change w.product (tateMarks E) _ = tateConjClass E (w.product (tateMarks E) g)
  rw [w.product_mul, w.product_cmConj, mul_one, map_tateMarks_cmConj, w.product_mul,
    w.product_cmConj, one_mul, w.conjugate_product]

theorem tateRestrict_star_conj (σ : ℂ ≃+* ℂ) :
    tateRestrict (starRingAut * σ * starRingAut) = cmConj * tateRestrict σ * cmConj := by
  ext x
  apply isComplexConj_cmConj.choose.injective
  rw [tateRestrict_commutes]
  change star (σ (star (isComplexConj_cmConj.choose x))) =
    isComplexConj_cmConj.choose (cmConj (tateRestrict σ (cmConj x)))
  have h (y : Ω) : isComplexConj_cmConj.choose (cmConj y) = star (isComplexConj_cmConj.choose y) :=
    isComplexConj_cmConj.choose_spec y
  rw [h, tateRestrict_commutes, h]

/-- The two conjugate automorphisms of the physical comparison share one norm
equation. The Artin values are the actual half-transfers of the marked type. -/
theorem exists_conjugate_tate_pair (σ : ℂ ≃+* ℂ) :
    ∃ (f : (𝔸f E)ˣ) (u : Eˣ),
      artinMap Gal(Ω/E) f = tateHalfTransfer E (tateRestrict σ) ∧
      artinMap Gal(Ω/E) (star f) = tateHalfTransfer E (tateRestrict (starRingAut * σ * starRingAut)) ∧
      f * star f = tateCyclotomicIdele E σ * principalIdele u ∧
      star f * star (star f) = tateCyclotomicIdele E (starRingAut * σ * starRingAut) * principalIdele u := by
  obtain ⟨f, hf, ⟨u, hu⟩, _⟩ := exists_tateIdele E σ
  have hnorm := (div_eq_iff_eq_mul.mp hu.symm).trans (mul_comm _ _)
  refine ⟨f, u, hf, ?_, hnorm, ?_⟩
  · rw [tateRestrict_star_conj, tateHalfTransfer_conj, ← hf]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap Gal(Ω/E) f)
    rw [← hg]
    exact artinMap_star g hg.symm
  · rw [star_star, mul_comm (star f) f, tateCyclotomicIdele,
      ERH.IntrinsicWeil.cyclotomicUnit_star_conj]
    exact hnorm

end New.CMType
