import OrbitFibers
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {ρ : Q.group.adelic →* End ℂ V}

def FiberTests (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (ψ : U.adelic →* ℂˣ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc k) E] [FunctionField k E]
    (A : OrbitChart k Q U E) (below : Ramanujan.Place E → Ramanujan.Place F),
    RespectsPlaces A below → ∀ w, ∃ t,
      component (below w) ψ (A.lift (singleLocal w t) (below w)) ≠ 1

theorem fiber_tests (hr : RegularCharacter Q U ψ) (hd : (U.diagonal k).range ≤ ψ.ker) :
    FiberTests k Q ψ := by
  intro E _ _ _ A below hl w
  exact (test_all hr hd (below w) E A w _ (fiber_coordinate A hl w)).2

def Simultaneous (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (ρ : Q.group.adelic →* End ℂ V) : Prop :=
  ∃ (U : GroupModel F n) (j : U.geom ≤ Q.group.geom) (ψ : U.adelic →* ℂˣ)
    (l : V →ₗ[ℂ] ℂ), IsUnipotentRadicalOf U.geom Q.borel.geom ∧ RegularCharacter Q U ψ ∧
    (U.diagonal k).range ≤ ψ.ker ∧ l ≠ 0 ∧
    (∀ u x, l (ρ (adelicMap j u) x) = (ψ u : ℂ) * l x) ∧
    FiberTests k Q ψ ∧ ∀ v : Ramanujan.Place F, CharacterTests v Q (component v ψ) ∧
      TestsAllOrbits k Q v (component v ψ) ∧
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
        (τ : Q.group.localPoints v →* End ℂ X), LocalFactor Q ρ v τ →
        ∃ T : X →ₗ[ℂ] V, l.comp T ≠ 0 ∧
          (∀ g x, T (τ g x) = ρ (atPlace Q.group.level v g) (T x)) ∧
          ∀ u x, l (T (τ (localMap j v u) x)) = (component v ψ u : ℂ) * l (T x)

theorem simultaneous (h0 : GenericUnitaryCusp Q k ρ) : Simultaneous k Q ρ := by
  obtain ⟨hi,e,_,he,_,_,U,j,ψ,L,hu,hr,hp,hn⟩ := h0
  obtain ⟨l,hl⟩ := linear_period hp
  have ne : l ≠ 0 := by
    intro h
    apply hn
    funext x
    rw [← hl,h]
    rfl
  have eq (u : U.adelic) (x : V) : l (ρ (adelicMap j u) x) = (ψ u : ℂ) * l x := by
    rw [hl,hl,period_equivariant he hp]
  refine ⟨U,j,ψ,l,hu,hr,hp.1,ne,eq,fiber_tests hr hp.1,fun v =>
    ⟨component_tests v hr,test_all hr hp.1 v,?_⟩⟩
  intro X _ _ τ ht
  obtain ⟨T,hT,et⟩ := nonzero_restriction Q.group.level v hi.1 ht.2 l ne
  refine ⟨T,hT,et,?_⟩
  intro u x
  rw [et,← single_inclusion,eq]
  rfl
