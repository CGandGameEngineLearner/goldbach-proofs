import AwayRestriction
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable (v : Ramanujan.Place F)

theorem single_inclusion (h : U.geom ≤ G.geom) (u : U.localPoints v) :
    adelicMap h (atPlace U.level v u) = atPlace G.level v (localMap h v u) := by
  apply RestrictedProduct.ext
  intro w
  change localMap h w (RestrictedProduct.mulSingle U.level v u w) =
    RestrictedProduct.mulSingle G.level v (localMap h v u) w
  by_cases hw : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,RestrictedProduct.mulSingle_eq_same]
  rw [RestrictedProduct.mulSingle_eq_of_ne U.level u hw,
    RestrictedProduct.mulSingle_eq_of_ne G.level _ hw,map_one]

def component (ψ : U.adelic →* ℂˣ) : U.localPoints v →* ℂˣ :=
  ψ.comp (atPlace U.level v)

theorem component_inclusion {D : GroupModel F n} (j : D.geom ≤ U.geom)
    (d : D.localPoints v) :
    component v ψ (localMap j v d) = ψ (adelicMap j (atPlace D.level v d)) := by
  rw [single_inclusion]
  rfl

def CharacterTests (Q : QuasiSplitModel F n) (χ : U.localPoints v →* ℂˣ) : Prop :=
  Continuous χ ∧ (∀ u, ‖(χ u : ℂ)‖ = 1) ∧
  (∃ (D : GroupModel F n) (hd : AlgebraicDerived D U), ∀ d, χ (localMap hd.1 v d) = 1) ∧
  ∀ P, IsProperParabolic Q P → Q.borel.geom ≤ P.geom →
    ∃ (R : GroupModel F n) (j : R.geom ≤ U.geom), IsUnipotentRadicalOf R.geom P.geom ∧
      ∃ r, χ (localMap j v r) ≠ 1

theorem component_tests {Q : QuasiSplitModel F n} (hp : RegularCharacter Q U ψ) :
    CharacterTests v Q (component v ψ) := by
  obtain ⟨hc,hu,⟨D,hd,ed⟩,hr⟩ := hp
  refine ⟨hc.comp (LocalExtraction.continuous_atPlace U.level v),fun u => hu _,⟨D,hd,?_⟩,?_⟩
  · intro d
    rw [component_inclusion,ed]
  intro P hP hb
  obtain ⟨R,j,hR,e⟩ := hr P hP hb
  obtain ⟨r,er⟩ := e v
  exact ⟨R,j,hR,r,by rwa [component_inclusion]⟩
