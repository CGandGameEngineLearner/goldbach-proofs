import Quotient
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Module
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A]
    (D : LeviDecomposition A)



variable [IsTopologicalGroup A]
    {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : D.L →* End ℂ W}
    {χ : D.L →* ℂˣ} {δ : D.P →* ℂˣ}


def TransportGoal : Prop := (by
  classical
  exact ∀ (A H : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (π : A →* Module.End ℂ V) (σ : H →* Module.End ℂ W)
    (e : A ≃ₜ* H) (K : Subgroup A), IsCompact (K : Set A) → IsOpen (K : Set A) →
    ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π → ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary σ →
    ∀ T : V →ₗ[ℂ] W, T ≠ 0 → (∀ g x, T (π g x) = σ (e g) (T x)) →
      (ResearchSupport.Defs.Ramanujan.C3.TemperedUnitary π ↔ ResearchSupport.Defs.Ramanujan.C3.TemperedUnitary σ))


theorem whole_tempered (transfer : TransportGoal) (h : D.L = ⊤)
    (K : Subgroup A) (hk : IsCompact (K : Set A)) (ho : IsOpen (K : Set A))
    (hp : SmoothAdmissibleUnitary π) (hc : ∀ l, (χ l : ℂ) = 1)
    (hq : QuotientOfTwistedInduction D π σ χ) : TemperedUnitary π := by
  obtain ⟨T,hT,eq⟩ := whole_quotient D h hc hq
  let e := wholeGroup D h
  let U := K.comap e.toMonoidHom
  have hu : (U : Set D.L) = e.symm '' (K : Set A) := by
    ext g
    exact ⟨fun hg => ⟨e g,hg,e.symm_apply_apply g⟩,by
      rintro ⟨a,ha,rfl⟩
      change e (e.symm a) ∈ K
      rwa [e.apply_symm_apply]⟩
  have hcomp : IsCompact (U : Set D.L) := hu.symm ▸ hk.image e.symm.continuous
  have hop : IsOpen (U : Set D.L) := ho.preimage e.continuous
  have hs := hq.2.2.1
  exact (transfer _ _ _ _ σ π e U hcomp hop hs.1 hp T hT eq).mp hs
