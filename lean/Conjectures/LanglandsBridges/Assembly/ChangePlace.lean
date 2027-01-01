import Conjectures.LanglandsBridges.Assembly.WeilConjugacy
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable {Γ Δ : Type} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
variable (v : Valuation (AlgebraicClosure F) Γ) (w : Valuation (AlgebraicClosure F) Δ)
variable {d : ℕ}
theorem transport_lift (z : ArithmeticLift k F v d) (a : W k F)
    (he : v.IsEquiv (w.comap (act k F a).toRingEquiv.toRingHom)) :
    ∃ y : ArithmeticLift k F w d, y.geometric = a*z.geometric*a⁻¹ := by
  let g := act k F a
  let t := g*z.σ*g⁻¹
  let q := Fintype.card k ^ d
  have h (x) (hx : w x ≤ 1) : w (t x - x^q) < 1 := by
    have hx' : v (g.symm x) ≤ 1 := by
      apply (Valuation.isEquiv_iff_val_le_one.mp he).mpr
      change w (g (g.symm x)) ≤ 1
      rwa [AlgEquiv.apply_symm_apply]
    have e := he.lt_one_iff_lt_one.mp (z.residue _ hx')
    change w (g (z.σ (g.symm x) - (g.symm x)^q)) < 1 at e
    rw [map_sub,map_pow,AlgEquiv.apply_symm_apply] at e
    exact e
  have hn : q ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  let y : ArithmeticLift k F w d := ⟨t,isometric F w q hn t h,h⟩
  refine ⟨y,forget_injective k F ?_⟩
  change (g*z.σ*g⁻¹)⁻¹ = g*z.σ⁻¹*g⁻¹
  group

variable {P : Type} {Λ : P → Type} [∀ i, LinearOrderedCommGroupWithZero (Λ i)]
theorem change_place (ν : ∀ i, Valuation (AlgebraicClosure F) (Λ i)) (i : P)
    (hd : 0 < d) (z : ArithmeticLift k F v d)
    (he : (v.comap (algebraMap F _)).IsEquiv ((ν i).comap (algebraMap F _))) :
    ∃ a : W k F, ∀ y : ArithmeticLift k F (ν i) d,
      (a*z.geometric*a⁻¹)*y.geometric⁻¹ ∈ inertia k F ν i := by
  obtain ⟨a,ha⟩ := weil_conjugate k F v (ν i) hd z he
  obtain ⟨b,hb⟩ := transport_lift k F v (ν i) z a ha
  refine ⟨a,fun y => ?_⟩
  rw [← hb]
  exact ArithmeticLift.difference ν i b y
#print axioms change_place
end DanusWeil.Places
