import PeriodFunctional
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem nonzero_restriction {ι : Type} {A : ι → Type} [∀ i, Group (A i)]
    (K : ∀ i, Subgroup (A i)) [DecidableEq ι] (v : ι)
    {ρ : AdelicGroup K →* End ℂ V} {τ : A v →* End ℂ W}
    (hi : SmoothIrreducible ρ) (ho : OccursAt K v ρ τ) (L : V →ₗ[ℂ] ℂ) (hn : L ≠ 0) :
    ∃ T : W →ₗ[ℂ] V, L.comp T ≠ 0 ∧ ∀ g x, T (τ g x) = ρ (atPlace K v g) (T x) := by
  obtain ⟨T,hT,e⟩ := ho
  have hex : ∃ a x, L (ρ a (T x)) ≠ 0 := by
    by_contra! h0
    apply hn
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← translate_span K hi hT,Submodule.span_le]
    rintro _ ⟨a,x,rfl⟩
    exact h0 a x
  obtain ⟨a,x,hx⟩ := hex
  obtain ⟨b,hb,hc⟩ := splitAway K v a
  refine ⟨(ρ b).comp T,?_,?_⟩
  · intro h0
    have h := DFunLike.congr_fun h0 (τ (a v) x)
    change L (ρ b (T (τ (a v) x))) = 0 at h
    rw [e,← mul_apply_eq_comp,← map_mul,← hb] at h
    exact hx h
  · intro g y
    rw [LinearMap.comp_apply,e,← mul_apply_eq_comp,← map_mul,hc,map_mul,mul_apply_eq_comp]
    rfl
