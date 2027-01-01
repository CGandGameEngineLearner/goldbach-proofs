import LocalDirections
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

variable {E : Type} [Field E] [Algebra (RatFunc k) E] [FunctionField k E]

structure OrbitChart (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (U : GroupModel F n) (E : Type) [Field E]
    [Algebra (RatFunc k) E] [FunctionField k E] where
  parabolic : GroupModel F n
  proper : IsProperParabolic Q parabolic
  standard : Q.borel.geom ≤ parabolic.geom
  radical : GroupModel F n
  unipotent : IsUnipotentRadicalOf radical.geom parabolic.geom
  inside : radical.geom ≤ U.geom
  derived : GroupModel F n
  comm : AlgebraicDerived derived U
  lift : Adeles E → U.adelic
  continuous : Continuous lift
  add : ∀ x y, ModDerived comm (lift (x+y)) (lift x * lift y)
  rational : ∀ x, ∃ u : U.points F, ModDerived comm (lift (globalDiagonal k x)) (U.diagonal k u)
  cover : ∃ v : Ramanujan.Place F, ∀ r : radical.localPoints v,
    localMap inside v r ∈ closure (Subgroup.closure (directions comm v lift) : Set (U.localPoints v))

namespace OrbitChart
variable (A : OrbitChart k Q U E)

theorem nontrivial (hr : RegularCharacter Q U ψ) :
    ∃ x, ψ (A.lift x) ≠ 1 := by
  obtain ⟨v,hv⟩ := A.cover
  obtain ⟨r,e⟩ := detects_radical hr A.proper A.standard A.inside A.unipotent v
  by_contra! h0
  exact e (directions_trivial hr A.comm v A.lift h0 (hv r))

theorem every_place (hr : RegularCharacter Q U ψ)
    (hd : (U.diagonal k).range ≤ ψ.ker) (w : Ramanujan.Place E) :
    ∃ x, ψ (A.lift (singleLocal w x)) ≠ 1 := by
  refine globalCharacterEverywhere w k (fun x => ψ (A.lift x)) (hr.1.comp A.continuous)
    (fun x y => (read_mod hr (A.add x y)).trans (map_mul ψ _ _)) ?_ (A.nontrivial hr)
  intro x
  obtain ⟨u,hu⟩ := A.rational x
  exact (read_mod hr hu).trans (hd ⟨u,rfl⟩)
end OrbitChart
