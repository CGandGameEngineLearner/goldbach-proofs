import Conjectures.LanglandsBridges.Assembly.Core.CentralScalar

namespace LiuSynthesis
variable {G A P : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup P] [Module ℂ P]
  {τ : Representation ℂ G A} {π : Representation ℂ G P}

theorem Occurs.centralCharacter (h : Occurs τ π) (hs : CyclicSimple π)
    {x : P} (hx : x ≠ 0) (M : Subgroup G) (ho : IsOpen (M : Set G))
    (hc : IsCompact (M : Set G)) :
    ∃ ξ : Subgroup.center G →* ℂˣ, IsLocallyConstant ξ ∧
      (∀ z y, π z.val y = (ξ z : ℂ) • y) ∧
      (∀ z, (∀ f, τ z.val f = f) → ξ z = 1) := by
  choose c e using h.centralScalar hs hx M ho hc
  have inj : Function.Injective (fun r : ℂ => r • x) := smul_left_injective ℂ hx
  let χ : Subgroup.center G →* ℂ :=
    { toFun := c
      map_one' := inj (by change c 1 • x = (1 : ℂ) • x; rw [← e]; simp)
      map_mul' := fun a b => inj (by
        change c (a*b) • x = (c a * c b) • x
        rw [← e,Subgroup.coe_mul,map_mul,mul_apply_eq_comp,e,e,mul_smul]) }
  refine ⟨χ.toHomUnits,?_,e,?_⟩
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    refine ⟨Subtype.val ⁻¹' {g | π g x = π z.val x},
      ((h.2.1 x).isOpen_fiber _).preimage continuous_subtype_val,rfl,?_⟩
    intro w hw
    apply Units.ext
    apply inj
    change c w • x = c z • x
    rw [← e,← e]
    exact hw
  intro z hz
  obtain ⟨B,_,q,sur,inter⟩ := h.1
  obtain ⟨b,hb⟩ := sur x
  have eq := inter z.val b b (hz b.val).symm
  rw [hb,e] at eq
  apply Units.ext
  apply inj
  change c z • x = (1 : ℂ) • x
  rw [one_smul,← eq]
end LiuSynthesis
#print axioms LiuSynthesis.Occurs.centralCharacter
