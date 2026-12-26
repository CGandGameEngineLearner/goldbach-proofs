import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelProxSoftthresholdApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a lam : ℝ}, lam ≤ a → max (a - lam) 0 = a - lam ∧ a - (a - lam) = lam) ∧ (∀ {a lam : ℝ}, |a| ≤ lam → max (|a| - lam) 0 = 0 ∧ min (max a (-lam)) lam = a) ∧ (∀ {x lam : ℝ}, 0 ≤ lam → (1 + lam) * (x / (1 + lam)) = x ∧ 0 ≤ 1 / (1 + lam) ∧ 1 / (1 + lam) ≤ 1) ∧ (∀ {a lam : ℝ}, 0 ≤ lam → a ≤ -lam → -(max (-a - lam) 0) + min (max a (-lam)) lam = a ∧ max (-a - lam) 0 = -a - lam))) := by
  intro R _ _ α β _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro a l h
    exact ⟨max_eq_left (by linarith),by ring⟩
  · intro a l h
    obtain ⟨b,c⟩ := abs_le.mp h
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_left b,min_eq_left c]
    exact ⟨rfl,rfl⟩
  · intro x l h
    refine ⟨by field_simp,by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  · intro a l h g
    rw [max_eq_right g,min_eq_left (by linarith),max_eq_left (by linarith : 0 ≤ -a-l)]
    exact ⟨by ring,rfl⟩
