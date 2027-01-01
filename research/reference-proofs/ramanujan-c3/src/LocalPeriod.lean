import CharacterComponent
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {v : Ramanujan.Place F} {τ : G.localPoints v →* End ℂ W}

def Functional (τ : G.localPoints v →* End ℂ W) (h : U.geom ≤ G.geom)
    (χ : U.localPoints v →* ℂˣ) : Prop :=
  ∃ l : W →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ u x, l (τ (localMap h v u) x) = (χ u : ℂ) * l x

theorem restrict_period {L : V → ℂ} (he : RationalEval k π e)
    (hp : HasPeriod k π e h ψ L) (hn : L ≠ 0)
    (hi : SmoothIrreducible π) (ho : OccursAt G.level v π τ) :
    Functional τ h (component v ψ) := by
  obtain ⟨l,hl⟩ := linear_period hp
  have ne : l ≠ 0 := by
    intro h0
    apply hn
    funext x
    rw [← hl,h0]
    rfl
  obtain ⟨T,hT,ht⟩ := nonzero_restriction G.level v hi ho l ne
  refine ⟨l.comp T,hT,?_⟩
  intro u x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ht,← single_inclusion,hl,hl]
  exact period_equivariant he hp _ _

variable {Q : QuasiSplitModel F n} {ρ : Q.group.adelic →* End ℂ V}

def LocalWitness (Q : QuasiSplitModel F n) (v : Ramanujan.Place F)
    (τ : Q.group.localPoints v →* End ℂ W) : Prop :=
  ∃ (U : GroupModel F n) (h : U.geom ≤ Q.group.geom) (χ : U.localPoints v →* ℂˣ),
    IsUnipotentRadicalOf U.geom Q.borel.geom ∧ CharacterTests v Q χ ∧ Functional τ h χ

theorem local_witness (hg : GenericUnitaryCusp Q k ρ)
    {σ : Q.group.localPoints v →* End ℂ W} (ho : LocalFactor Q ρ v σ) :
    LocalWitness Q v σ := by
  obtain ⟨hi,e,_,he,_,_,U,h,ψ,L,hu,hr,hp,hn⟩ := hg
  exact ⟨U,h,component v ψ,hu,component_tests v hr,restrict_period he hp hn hi.1 ho.2⟩
