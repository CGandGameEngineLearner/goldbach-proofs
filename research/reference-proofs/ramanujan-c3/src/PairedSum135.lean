import WeightSum135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
  (hl : L ≤ neutral B) (hn : NormalIn U L)

include hs hl hn in
theorem paired_sum_zero (hu : RootMap D.target (neutral B) b u)
    (hp : ∀ (f : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) b f → ∀ z, f z ∈ L)
    (hm : ∀ (f : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) (-b) f → ∀ z, f z ∈ L) :
    rootDot D (∑ z ∈ s, z) b = 0 := by
  obtain ⟨v,φ,hv,h₁,h₂⟩ := reductive_pair D.red hu
  have hr := pair_range φ h₁ h₂ L (hp u hu) (hm v hv)
  obtain ⟨A,hi,ha,he⟩ := rank_one_action φ h₁ h₂ hu hv
  exact reflected_sum_zero hs hl hn ⟨u,hu⟩ (hr ⟨reflection,rfl⟩) A hi ha he

variable {v₀ : Ramanujan.Place F} {C : PinnedAction D} {p : PlaceLift v₀}
    {S : StandardLevi (G.group.localPoints v₀) r} (K : DualLeviAt C p S)

theorem levi_root_mem (a b : Weight r)
    (h₁ : SimpleWeight S.torus S.G.borel.geom a) (h₂ : Positive S.torus S.L.geom a)
    (h₃ : CorootOf S.torus a b) (f : ℂ → GLPoints m ℂ)
    (hf : RootMap D.target (neutral B) b f ∨ RootMap D.target (neutral B) (-b) f)
    (z : ℂ) : f z ∈ leviGroup K := by
  change asGL m (f z) ∈ K.frame.J
  rw [K.generated]
  exact ⟨_,Subgroup.subset_closure (Or.inr ⟨a,b,f,z,h₁,h₂,h₃,hf,rfl⟩),rfl⟩

#print axioms paired_sum_zero
#print axioms levi_root_mem
