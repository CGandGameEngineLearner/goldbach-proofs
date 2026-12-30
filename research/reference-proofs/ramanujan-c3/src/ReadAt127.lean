import WordAnchor127
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {A Γ U M : Type} [Ring A] [Algebra ℂ A] [Group Γ] {G J : Subgroup Aˣ}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
theorem scalar_at_occurrence
    {T : ExcursionWord Γ G J → End ℂ U} {j : M →ₗ[ℂ] U} {σ : Γ →* G}
    (ho : OccursOnFullSum T j σ) (comm : ∀ i b, Commute (T i) (T b))
    (i : ExcursionWord Γ G J) (c : ℂ)
    (hc : ∀ x, T i (j x) = c • j x) : jointValue σ i = c := by
  symm
  apply readAtOccurrence ho
  intro P hp x
  have e := transport_project (T i) (T := T) (S := T)
    (fun b y => LinearMap.congr_fun (comm i b).eq y) ho.1 hp hp (j x)
  rw [← e,hc,map_smul]

#print axioms scalar_at_occurrence
