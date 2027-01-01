import TorusOverlap134
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

theorem levi_generators_irreducible (D : BasedDual G B r)
    (S : StandardLevi (G.group.localPoints v) r) :
    ZIrreducible (Subgroup.closure (DualLeviGenerators S D)) := by
  let L := Subgroup.closure (DualLeviGenerators S D)
  apply generated_irreducible
  rintro g (⟨x,rfl⟩|⟨a,b,u,z,h₁,h₂,h₃,hu,rfl⟩)
  · have h : D.target.t.range ≤ L := fun _ h => Subgroup.subset_closure (Or.inl h)
    exact torus_shift D.target h x
  have h (t : ℂ) : u t ∈ L :=
    Subgroup.subset_closure (Or.inr ⟨a,b,u,t,h₁,h₂,h₃,hu,rfl⟩)
  rcases hu with ha|ha <;> exact root_openShift ha h z

theorem levi_irreducible :
    ZIrreducible (K.frame.J.comap (asGL m).toMonoidHom) := by
  have e : K.frame.J.comap (asGL m).toMonoidHom =
      Subgroup.closure (DualLeviGenerators S D) := by
    rw [K.generated]
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact (show y = x from (asGL m).injective he) ▸ hy
    exact fun hx => ⟨x,hx,rfl⟩
  rw [e]
  exact levi_generators_irreducible D S

#print axioms levi_irreducible
