import WhittakerAgreement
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

theorem derived_inclusion (hD : AlgebraicDerived D U) (hR : AlgebraicDerived R U) :
    D.geom ≤ R.geom := by
  have hc : ZClosed R.geom := modelClosed R
  exact (hD.2 _ hc).mpr ((hR.2 _ hc).mp le_rfl)

theorem radical_inclusion (hD : IsUnipotentRadicalOf D.geom P.geom)
    (hR : IsUnipotentRadicalOf R.geom P.geom) : D.geom ≤ R.geom :=
  hR.2.2.2.2 D.geom hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1

theorem map_inclusion (hD : D.geom ≤ U.geom) (hR : R.geom ≤ U.geom)
    (j : D.geom ≤ R.geom) (x : D.adelic) :
    adelicMap hR (adelicMap j x) = adelicMap hD x := by
  apply RestrictedProduct.ext
  intro v
  exact Subtype.ext rfl

theorem trivial_derived (hr : RegularCharacter Q U ψ) (hD : AlgebraicDerived D U)
    (d : D.adelic) : ψ (adelicMap hD.1 d) = 1 := by
  obtain ⟨R,hR,he⟩ := hr.2.2.1
  rw [← map_inclusion hD.1 hR.1 (derived_inclusion hD hR),he]

theorem detects_radical (hr : RegularCharacter Q U ψ) (hp : IsProperParabolic Q P)
    (hb : Q.borel.geom ≤ P.geom) (j : R.geom ≤ U.geom)
    (hR : IsUnipotentRadicalOf R.geom P.geom) (v : Ramanujan.Place F) :
    ∃ x : R.localPoints v, component v ψ (localMap j v x) ≠ 1 := by
  obtain ⟨A,hA,hu,e⟩ := hr.2.2.2 P hp hb
  obtain ⟨r,er⟩ := e v
  refine ⟨localMap (radical_inclusion hu hR) v r,?_⟩
  rw [component_inclusion,← single_inclusion,map_inclusion hA j]
  exact er
def ModDerived (hD : AlgebraicDerived D U) (x y : U.adelic) : Prop :=
  ∃ d : D.adelic, x = y * adelicMap hD.1 d

theorem read_mod (hr : RegularCharacter Q U ψ) {hD : AlgebraicDerived D U}
    {x y : U.adelic} (he : ModDerived hD x y) : ψ x = ψ y := by
  obtain ⟨d,rfl⟩ := he
  rw [map_mul,trivial_derived hr hD,mul_one]
