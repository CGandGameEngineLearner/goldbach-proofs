import Orbit160
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

variable [Group W]
namespace WeylAction
variable (A : WeylAction r W)

def probes (r : ℕ) (W : Type) [Fintype W] := (detect r W).choose

def admitted (t : Finset J) (σ : J → SatTorus r → ℂ) (V : Set (SatTorus r)) : Set (J → ℂ) :=
  {w | ∀ x, A.Stable x → (∀ j ∈ t, w j = σ j x) → A.Good V x}

theorem recognize {s : SatTorus r} (hr : A.Regular s) (hu : dualStar s = s)
    {V : Set (SatTorus r)} (hv : V ∈ 𝓝 s)
    {t : Finset J} {σ : J → SatTorus r → ℂ} {d : J → ℂ}
    (hσ : ∀ j ∈ t, d j = σ j s)
    (ht : ∀ f ∈ probes r W, ∃ j ∈ t, σ j = A.test s f) :
    ∃ η : ℝ, 0 < η ∧ ∀ w, error t w d < η^2 → w ∈ A.admitted t σ V := by
  obtain ⟨ε,hp,h⟩ := A.radius hr hu hv
  refine ⟨ε ^ Fintype.card W,by positivity,?_⟩
  intro w hw x hx he
  have hk : ∀ f ∈ probes r W, ‖A.test s f x‖ < ε ^ Fintype.card W := by
    intro f hf
    obtain ⟨j,hj,e⟩ := ht f hf
    have hh := pointwise (pow_pos hp _) hw hj
    rw [he j hj,hσ j hj,e,A.test_zero,sub_zero] at hh
    exact hh
  obtain ⟨u,hu'⟩ := (detect r W).choose_spec
    (fun u => coords (A.act u x) - coords s) ε hp hk
  exact ⟨u,h _ hu' (A.stable_act hx u)⟩

#print axioms recognize
