import Conjectures.LanglandsBridges.Assembly.Core.SourceMatch
noncomputable section
namespace LiuSynthesis
variable {I X E : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} [DecidableEq I]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  {π : Representation ℂ (Adeles G K) X} {ρ : Representation ℂ (Adeles G K) E}

/-- The unresolved constant-term expansion on the ambient automorphic space.
Equivariance is only needed for a top coefficient and single translates. -/
structure SourceExpansion (ρ : Representation ℂ (Adeles G K) E) where
  n : ℕ
  J : Fin n → Type
  Y : ∀ p, J p → Type
  [ay : ∀ p i, AddCommGroup (Y p i)]
  [my : ∀ p i, Module ℂ (Y p i)]
  τ : ∀ p i, Representation ℂ (Adeles G K) (Y p i)
  ct : ∀ p i, ℕ → E →ₗ[ℂ] Y p i
  detect : ∀ f, (∀ p i d, ct p i d f = 0) → f = 0
  finite : ∀ p f, (∀ a, a < p → ∀ i d, ct a i d f = 0) →
    ∃ d : ℕ, ∃ S : Finset (J p), (∀ i r, d < r → ct p i r f = 0) ∧
      ∀ i r, i ∉ S → ct p i r f = 0
  equiv : ∀ p f d, (∀ a, a < p → ∀ i r, ct a i r f = 0) →
    (∀ i r, d < r → ct p i r f = 0) → ∀ g,
    (∀ a, a < p → ∀ i r, ct a i r (ρ g f) = 0) ∧
    (∀ i r, d < r → ct p i r (ρ g f) = 0) ∧
    ∀ i, ct p i d (ρ g f) = τ p i g (ct p i d f)
  smooth : ∀ p i y, IsLocallyConstant (fun g => τ p i g y)
  P : Fin n → Subgroup (Adeles G K)
  M : Fin n → Type
  [grp : ∀ p, Group (M p)]
  m : ∀ p, P p →* M p
  C : ∀ p, J p → Type
  [ac : ∀ p i, AddCommGroup (C p i)]
  [mc : ∀ p i, Module ℂ (C p i)]
  σ : ∀ p i, Representation ℂ (M p) (C p i)
  realization : ∀ p i, Inducing (τ p i) (P p) (m p) (σ p i)

attribute [instance] SourceExpansion.ay SourceExpansion.my SourceExpansion.grp
  SourceExpansion.ac SourceExpansion.mc

theorem SourceExpansion.oneSupport (F : SourceExpansion ρ)
    (h : Occurs ρ π) (simple : CyclicSimple π) {x₀ : X} (hne : x₀ ≠ 0)
    (hK : ∀ v, IsCompact (K v : Set (G v))) :
    ∃ (p : Fin F.n) (i : F.J p), Occurs (F.τ p i) π ∧
      ∀ U ⊆ sourcePlaces G K π, LocalPK G K (F.P p) U →
      ∃ (x : X) (u : F.C p i), x ≠ 0 ∧ u ≠ 0 ∧
        (∀ a ∈ level G K U, π a x = x) ∧
        (∀ r : F.P p, r.val ∈ level G K U → F.σ p i (F.m p r) u = u) ∧
        (F.realization p i).MatchesSource π U x := by
  obtain ⟨p,i,hpi⟩ := h.selectSupport simple hne F.ct F.τ F.detect F.finite F.equiv
  exact ⟨p,i,hpi,(F.realization p i).source hpi simple (F.smooth p i) hK hne⟩
end LiuSynthesis
#print axioms LiuSynthesis.SourceExpansion.oneSupport
