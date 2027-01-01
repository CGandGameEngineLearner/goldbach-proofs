import PinnedAxes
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

def SimultaneousPinned (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (ρ : Q.group.adelic →* End ℂ V) : Prop :=
  ∃ (U : GroupModel F n) (j : U.geom ≤ Q.group.geom) (ψ : U.adelic →* ℂˣ)
    (l : V →ₗ[ℂ] ℂ), IsUnipotentRadicalOf U.geom Q.borel.geom ∧ RegularCharacter Q U ψ ∧
    (U.diagonal k).range ≤ ψ.ker ∧ l ≠ 0 ∧
    (∀ u x, l (ρ (adelicMap j u) x) = (ψ u : ℂ) * l x) ∧
    FiberTests k Q ψ ∧ AxisTests k Q U ψ ∧ TraceAxes k Q U ψ ∧ GeometricAxes k Q U ψ ∧
    (∀ {m r : ℕ} {B : MatrixFrame F m} {D : BasedDual Q B r} (P : PinnedAction D),
      OrbitField.PinnedAxes k P U ψ) ∧ ∀ v : Ramanujan.Place F, CharacterTests v Q (component v ψ) ∧
      TestsAllOrbits k Q v (component v ψ) ∧
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
        (τ : Q.group.localPoints v →* End ℂ X), LocalFactor Q ρ v τ →
        ∃ T : X →ₗ[ℂ] V, l.comp T ≠ 0 ∧
          (∀ g x, T (τ g x) = ρ (atPlace Q.group.level v g) (T x)) ∧
          ∀ u x, l (T (τ (localMap j v u) x)) = (component v ψ u : ℂ) * l (T x)



theorem simultaneous_pinned (h : SimultaneousGeometry k Q ρ) : SimultaneousPinned k Q ρ := by
  obtain ⟨U,j,ψ,l,hu,hr,hd,ne,eq,hf,ha,ht,hg,hs⟩ := h
  exact ⟨U,j,ψ,l,hu,hr,hd,ne,eq,hf,ha,ht,hg,fun P => OrbitField.pinned_axes P hg,hs⟩
