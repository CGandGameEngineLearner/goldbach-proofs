import FullIff129
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {η : G.group.adelic →* ℂˣ}
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (S : BundleOperators k I J Λ B)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)

def BundleParameterConclusion (z : (End ℂ (Fin m → ℂ))ˣ)
    (p : ∀ w : Ramanujan.Place F, PlaceLift w)
    (Q : ∀ w, LocalWD (p w).frame (localDual B (p w))) : Prop :=
  let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J Λ hr hc hu hz S s}
  Z.Nonempty ∧
    (∀ w, Nonempty (TameSystem (p w) ℓ)) ∧
    ∀ s ∈ Z, ∀ w, ∀ t : TameSystem (p w) ℓ,
      TwistedMatch s (p w) t (z ^ (placeDegree k w : ℤ)) (fun a => ((Q w).r a).val) (Q w).N

def PaperConclusion (z : (End ℂ (Fin m → ℂ))ˣ)
    (p : ∀ w : Ramanujan.Place F, PlaceLift w)
    (Q : ∀ w, LocalWD (p w).frame (localDual B (p w))) : Prop :=
  (∀ w : Ramanujan.Place F, ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (τ : G.group.localPoints w →* End ℂ U), LocalFactor G π w τ → TemperedAt G w τ) ∧
    BundleParameterConclusion I J Λ hr hc hu hz S ι z p Q

#print axioms PaperConclusion
