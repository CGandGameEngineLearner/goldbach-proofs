import RankPairAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem shift_integral {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {H : Subgroup A} (μ : @Measure (A ⧸ H) (borel _))
    (hi : letI : MeasurableSpace (A ⧸ H) := borel _; SMulInvariantMeasure A (A ⧸ H) μ)
    (f g : A ⧸ H → ℂ) (u : A) (c : ℂ) (he : ∀ a : A, f ↑(u*a) = c * g ↑a) :
    letI : MeasurableSpace (A ⧸ H) := borel _
    (∫ q, f q ∂μ) = c * ∫ q, g q ∂μ := by
  let : MeasurableSpace (A ⧸ H) := borel _
  let : BorelSpace (A ⧸ H) := ⟨rfl⟩
  let : SMulInvariantMeasure A (A ⧸ H) μ := hi
  rw [← integral_smul_eq_self (g := u) f,← integral_const_mul]
  congr 1
  funext q
  obtain ⟨m,rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.Quotient.smul_mk,smul_eq_mul]
  exact he m
