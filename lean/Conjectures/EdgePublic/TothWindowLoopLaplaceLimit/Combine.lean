import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Uniform
import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Transpose

/- The root multiplicity is evaluated on the lattice before passing to
   the window. Both estimates use the same fixed comparison walk. -/

noncomputable section
namespace Loop8
open TothPTL MeasureTheory
open scoped Classical

variable {d : ℕ} {β : ℝ}

def exchange (I : InterchangeData d β) (S : Finset (Lat d))
    (D : Set (Y d)) (F : ℕ → Paths d → ℝ) : ℝ :=
  ∫ ω, Real.exp (-(∑ x ∈ S, ∑' n : ℕ, if hitI I ω {x} x x (n+1) then
    let p := fun q => HeatSpace.shrink β ((recXI I ω x (n+1)).2 q)
    score F (n+1) p / (LoopObs.visits D (n+1) p : ℝ) else 0)) ∂I.μ

def limiting (κ : Measure (W d)) (D : Set (Y d)) (F : ℕ → Paths d → ℝ) : ℝ :=
  Real.exp (-(∑' j : ℕ, LoopMix.window D (mark F) (j+1) κ (rescale (j+1))))

theorem exchange_eq (I : InterchangeData d β) (S : Finset (Lat d))
    {D : Set (Y d)} (hS : ∀ x, x ∈ S ↔ HeatSpace.shrink β x ∈ D)
    (F : ℕ → Paths d → ℝ) :
    exchange I S D F = PTLStep.lap I S (label F β) := by
  unfold exchange PTLStep.lap PTLStep.watch
  simp only [match_visits S hS]
  rfl

theorem estimate (hd : 3 ≤ d) {κ : Measure (W d)} [IsProbabilityMeasure κ]
    (hκ : IsBridge κ) {D : Set (Y d)} (hm : MeasurableSet D)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hfr : volume (frontier D) = 0)
    (F : ℕ → Paths d → ℝ) (hF : ∀ k, Measurable (F k))
    (hr : ∀ k p, F k p ∈ Set.Icc (0 : ℝ) 1)
    (hl : ∀ k (p q : Paths d) (u : ℝ), 0 ≤ u →
      (∀ t i, |p t i - q t i| ≤ u) → |F k p - F k q| ≤ u)
    (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
      ∀ (I : InterchangeData d β) (S : Finset (Lat d)),
        (∀ x, x ∈ S ↔ HeatSpace.shrink β x ∈ D) →
          |exchange I S D F - limiting κ D F| ≤ ε := by
  by_cases hR : Nonempty (RWData d)
  · obtain ⟨R⟩ := hR
    obtain ⟨C,hC,hcard⟩ := card_bound hD
    obtain ⟨b₁,h₁,hP⟩ := pois hd C hC (ε/2) (half_pos he)
    obtain ⟨b₂,h₂,hL⟩ := uniform hd hκ hm hD hfr (mark F) (mark_good F hF hr hl)
      R (ε/2) (half_pos he)
    refine ⟨max b₁ b₂,h₁.trans_le (le_max_left _ _),?_⟩
    intro β hb I S hS
    obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb
    have hp := h₂.le.trans hb₂
    have h : |PTLStep.lap I S (label F β) -
        Real.exp (-(PTLStep.walk R β S (fun a => PTLStep.loss (label F β a))))| ≤ ε/2 :=
      hP β hb₁ I R S (hcard β hp S hS) (label F β) (label_meas F hF β)
        (fun a => score_mem F _ (hr a.1) _) (label_shift F β)
    rw [transpose_walk hd F hF hr hp R S hS] at h
    rw [exchange_eq I S hS F]
    exact (abs_sub_le _ _ _).trans ((add_le_add h (hL β hb₂)).trans_eq (add_halves ε))
  refine ⟨2,by norm_num,?_⟩
  intro β hb I
  exact (hR (rw_exists hd (one_le_two.trans hb) I)).elim

end Loop8
end
