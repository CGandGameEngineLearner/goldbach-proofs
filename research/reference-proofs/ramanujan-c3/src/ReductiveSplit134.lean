import LeviDomain134
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

theorem torus_single_trace (T : TorusChart r (neutral B)) (red : GeomReductive (neutral B)) : SingleTraceLaw B.G B.J := by
  intro U _ _ _ σ h
  obtain ⟨δ,hδ⟩ := single_derivative h
  by_cases e : (lieSpace (neutral B)).map δ = ⊥
  · exact Or.inl (hδ.trivial h red e)
  right
  refine ⟨_,e,hδ.image_stable,?_,?_⟩
  · rintro _ ⟨Z,hZ,rfl⟩ hz
    exact hδ.trace_faithful T h red ⟨hZ,fun Y hY => hz _ ⟨Y,hY,rfl⟩⟩
  · rintro _ ⟨Z,hZ,rfl⟩
    exact hδ.in_span hZ


def leviGroup (K : DualLeviAt C p S) :=
  K.frame.J.comap (asGL m).toMonoidHom

theorem levi_le : leviGroup K ≤ neutral B := by
  intro g hg
  exact K.inc.connected hg

def leviTorus : TorusChart r (leviGroup K) where
  t := D.target.t
  inside := by
    intro x hx
    change asGL m x ∈ K.frame.J
    rw [K.generated]
    exact ⟨x,Subgroup.subset_closure (Or.inl hx),rfl⟩
  injective := D.target.injective
  regular := D.target.regular
  inverse := D.target.inverse
  maximal := fun g hg => D.target.maximal g (levi_le K hg)

#print axioms torus_single_trace
#print axioms leviTorus
