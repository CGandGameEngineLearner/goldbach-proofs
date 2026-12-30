import CuspUnion131
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {X : Submodule ℂ (I.I → G.group.adelic → ℂ)}
  (j : ∀ K : BundleLevel G.group.adelic, CuspidalBundle k I J Λ K.group →ₗ[ℂ] X)
  (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J → End ℂ X)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
  (hu : Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker)
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B)

def CuspOccurs : Prop :=
  ∃ (K : BundleLevel G.group.adelic)
    (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
        End ℂ (CuspidalBundle k I J Λ K.group)),
    (∀ w y, A w (j K y) = j K (T w y)) ∧
    AppearsOnBundle k I J Λ K.group T s hr hc hu hz K.op

theorem cusp_occurs_iff (S : BundleOperators k I J Λ B)
    (ev : ∀ K x i, (j K x).val i = (x i).val)
    (res : ∀ w K y, A w (j K y) = j K (S K w y)) :
    CuspOccurs I J Λ j A hr hc hu hz s ↔ AppearsSomewhere k I J Λ hr hc hu hz S s := by
  constructor
  · rintro ⟨K,T,ht,h⟩
    have eq : T = S K := by
      funext w
      apply LinearMap.ext
      intro x
      have z := (ht w x).symm.trans (res w K x)
      funext i
      apply Subtype.ext
      exact (ev K _ i).symm.trans ((congrArg (fun u : X => u.val i) z).trans (ev K _ i))
    subst T
    exact ⟨K,h⟩
  rintro ⟨K,h⟩
  exact ⟨K,S K,fun w y => res w K y,h⟩

#print axioms cusp_occurs_iff
