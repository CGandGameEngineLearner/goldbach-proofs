import New.Derivatives.Vacuum.MarkedBottomTransport

/-! # Descent of the finite CM marking modulo principal ideles

A rational multiplier for each Galois conjugate of a finite frame suffices
to descend it to the bottom field. The cocycle law follows from the action
on the one frame. Hilbert 90 produces one correction at the stage and the
fixed finite idele descends, including its unit components.
-/

noncomputable section
open New NumberField
namespace ERH.CMReciprocity

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E]

omit [NumberField F] [IsGalois F E] in
private theorem map_principal (g : Gal(E/F)) (c : Eˣ) :
    (principalIdele c).map (adeleMap g.toRingHom).toMonoidHom = principalIdele (g • c) :=
  Units.ext (adeleMap_algebraMap g.toRingHom c.val)

private theorem exists_bottom_of_fixed (z : (𝔸f E)ˣ)
    (h : ∀ g : Gal(E/F), z.map (adeleMap g.toRingHom).toMonoidHom = z) :
    ∃ b : (𝔸f F)ˣ, b.map (finAdeleIncl F E).toMonoidHom = z := by
  obtain ⟨b,hb⟩ := mem_range_finAdeleIncl_iff.mpr (fun g ↦ congrArg Units.val (h g))
  have hi (g : Gal(E/F)) : z⁻¹.map (adeleMap g.toRingHom).toMonoidHom = z⁻¹ := by
    rw [map_inv, h g]
  obtain ⟨d,hd⟩ := mem_range_finAdeleIncl_iff.mpr (fun g ↦ congrArg Units.val (hi g))
  have hbd : b * d = 1 := adeleMap_injective (algebraMap F E)
    (by rw [map_mul, hb, hd, map_one]; exact z.mul_inv)
  exact ⟨Units.mkOfMulEqOne b d hbd,Units.ext hb⟩

/-- Invariance of the finite idele class under the stage group yields a single
global stage correction and a bottom finite idele. -/
theorem exists_bottom_of_principal_conjugates (f : (𝔸f E)ˣ)
    (h : ∀ g : Gal(E/F), ∃ c : Eˣ,
      f.map (adeleMap g.toRingHom).toMonoidHom = f * principalIdele c) :
    ∃ (q : Eˣ) (b : (𝔸f F)ˣ), f = principalIdele q * b.map (finAdeleIncl F E).toMonoidHom := by
  choose c hc using h
  let act (g : Gal(E/F)) := Units.map (adeleMap g.toRingHom).toMonoidHom
  have comp (g t : Gal(E/F)) : act (g*t) f = act g (act t f) :=
    Units.ext (adeleMap_adeleMap g.toRingHom t.toRingHom f.val).symm
  change ∀ g, act g f = f * principalIdele (c g) at hc
  have coc : groupCohomology.IsMulCocycle₁ c := by
    intro g t
    apply Units.ext
    apply (algebraMap E (𝔸f E)).injective
    suffices he : principalIdele (c (g*t)) = principalIdele (g • c t * c g) from congrArg Units.val he
    apply mul_left_cancel (a := f)
    rw [← hc, comp, hc t, map_mul, hc g, map_mul]
    rw [show act g (principalIdele (c t)) = _ from map_principal g (c t)]
    ac_rfl
  obtain ⟨q,hq⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units c coc
  obtain ⟨b,hb⟩ := exists_bottom_of_fixed (F := F) (f / principalIdele q) fun g ↦ by
    change act g (f / principalIdele q) = _
    rw [map_div, hc, show act g (principalIdele q) = _ from map_principal g q,
      ← hq g, map_div]
    simp [div_eq_mul_inv, mul_assoc]
  exact ⟨q,b, (div_eq_iff_eq_mul.mp hb.symm).trans (mul_comm ..)⟩

end ERH.CMReciprocity
