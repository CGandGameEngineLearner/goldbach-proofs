import FullCircle138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def good (m : ℕ) (R : ℝ) : Set (Kind m) :=
  {k | ∀ s ∈ compactRank, ‖(GLop m (k.f s)).val‖ ≤ R}

theorem circle_bound (R : ℝ) (x : Kind m → (End ℂ (Fin m → ℂ))) (h : x ∈ circleSpan m) :
    ∃ C : ℝ, ∀ k ∈ good m R, ‖op m (x k)‖ ≤ C := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,hs,rfl⟩ := hf
    exact ⟨R,fun k hk => hk s hs⟩
  | zero => exact ⟨0,fun _ _ => by change ‖LinearMap.toContinuousLinearMap (0 : (End ℂ (Fin m → ℂ)))‖ ≤ _;simp⟩
  | add f g _ _ h g' =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g'
    refine ⟨a+b,fun k hk => ?_⟩
    change ‖op m (f k) + op m (g k)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (ha k hk) (hb k hk))
  | smul c f _ h =>
    obtain ⟨a,ha⟩ := h
    refine ⟨‖c‖ * a,fun k hk => ?_⟩
    change ‖c • op m (f k)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ha k hk) (norm_nonneg _)

theorem point_bound (m : ℕ) (R : ℝ) (s : SL) :
    ∃ C : ℝ, ∀ k ∈ good m R, k.f s ∈ ball m C := by
  obtain ⟨a,ha⟩ := circle_bound R _ (full_circle m s)
  obtain ⟨b,hb⟩ := circle_bound R _ (full_circle m s⁻¹)
  refine ⟨max a b, fun k hk => ⟨(ha k hk).trans (le_max_left _ _),?_⟩⟩
  change ‖((GLop m (k.f s))⁻¹).val‖ ≤ _
  rw [← map_inv,← map_inv]
  exact (hb k hk).trans (le_max_right _ _)

#print axioms point_bound
