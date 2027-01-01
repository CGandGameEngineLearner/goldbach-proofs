import Conjectures.GeneralizedRamanujan.UniformCuspSupport
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel MeasureTheory
noncomputable section
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    {a : InnerCocycle G.group} (P : InnerPresentation a)
    (K : BundleLevel G.group.adelic)

def ContractedRadical (g : G.group.adelic) : Prop :=
  ∃ R : GroupModel F n, R.geom < P.model.geom ∧
    (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) ∧
    ∀ (U : GroupModel F n) (h : U.geom ≤ P.model.geom),
      IsUnipotentRadicalOf U.geom R.geom →
      ∀ u : U.adelic, ∃ x ∈ P.rational k, ∃ t ∈ K.group,
        P.transfer (adelicMap h u) = x * g * t * g⁻¹

theorem contracted_value {A : Type} [Group A] {Γ Z L : Subgroup A} {f : A → ℂ}
    (hf : PeriodicLevel Γ Z L f) {y g : A}
    (h : ∃ x ∈ Γ, ∃ t ∈ L, y = x * g * t * g⁻¹) : f (y * g) = f g := by
  obtain ⟨x,hx,t,ht,rfl⟩ := h
  rw [mul_assoc _ g⁻¹ g,inv_mul_cancel,mul_one]
  simpa only [mul_one] using hf.1 x hx 1 Z.one_mem g t ht

theorem constant_mean_zero {X : Type} [MeasurableSpace X] (μ : Measure X)
    (hp : IsProbabilityMeasure μ) (f : X → ℂ) (z : ℂ)
    (h : ∀ x, f x = z) (hi : (∫ x, f x ∂μ) = 0) : z = 0 := by
  have : f = fun _ => z := funext h
  rw [this] at hi
  simpa using hi

theorem vanish_of_contracted (Λ : CenterLattice G.group k) (f : G.group.adelic → ℂ)
    (hf : PeriodicLevel (P.rational k) Λ.subgroup K.group f)
    (hc : InnerCuspidal k P f) (g : G.group.adelic)
    (hg : ContractedRadical (G := G) k P K g) : f g = 0 := by
  obtain ⟨R,hr,hb,h⟩ := hg
  obtain ⟨U,j,hu,hh⟩ := hc R hr hb
  let _ : MeasurableSpace (U.cosets k) := borel _
  obtain ⟨μ,hm,hi⟩ := hh
  apply constant_mean_zero μ hm.1 _ _ _ (hi g).2
  intro q
  apply contracted_value hf
  rw [← map_inv,← map_inv]
  exact h U j hu _

#print axioms vanish_of_contracted
