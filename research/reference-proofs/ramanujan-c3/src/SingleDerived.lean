import RadicalDetection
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

def Supported (hD : AlgebraicDerived D U) (v : Ramanujan.Place F) (u : U.adelic) : Prop :=
  ∀ i, i ≠ v → ∃ d : D.localPoints i, localMap hD.1 i d = u i

theorem single_mod {hD : AlgebraicDerived D U} {v : Ramanujan.Place F}
    {u : U.adelic} (hs : Supported hD v u) :
    ModDerived hD u (atPlace U.level v (u v)) := by
  have ex (i : Ramanujan.Place F) : ∃ d : D.localPoints i,
      localMap hD.1 i d = ((atPlace U.level v (u v))⁻¹ * u) i := by
    change ∃ d, localMap hD.1 i d = (RestrictedProduct.mulSingle U.level v (u v) i)⁻¹ * u i
    by_cases h : i = v
    · subst i
      exact ⟨1,by rw [map_one,RestrictedProduct.mulSingle_eq_same,inv_mul_cancel]⟩
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,inv_one,one_mul]
    exact hs i h
  choose d hd using ex
  have hint : ∀ᶠ i in Filter.cofinite, d i ∈ D.level i := by
    filter_upwards [((atPlace U.level v (u v))⁻¹ * u).property] with i hi
    exact (show localMap hD.1 i (d i) ∈ U.level i from (hd i).symm ▸ (show ((atPlace U.level v (u v))⁻¹ * u) i ∈ U.level i from hi))
  let y : D.adelic := ⟨d,hint⟩
  have ey : adelicMap hD.1 y = (atPlace U.level v (u v))⁻¹ * u := by
    apply RestrictedProduct.ext
    exact hd
  exact ⟨y,by rw [ey,mul_inv_cancel_left]⟩

theorem supported_eval (hr : RegularCharacter Q U ψ) {hD : AlgebraicDerived D U}
    {v : Ramanujan.Place F} {u : U.adelic} (hs : Supported hD v u) :
    ψ u = component v ψ (u v) := read_mod hr (single_mod hs)
