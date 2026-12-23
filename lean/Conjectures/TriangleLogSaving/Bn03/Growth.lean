import Conjectures.TriangleLogSaving.Bn03.LocalDisc
import Conjectures.TriangleLogSaving.Bn03.LocalSeries

/-!
# The finite-strip bound

Choose the common anchor line and a polynomial bound using only the fixed
counting law.  After shrinking the allowed height by ten percent, disks of
fixed radius suffice for the logarithmic derivative estimate.  In particular,
neither the threshold nor the growth constant depends on the generating set.
-/

namespace WindowBN
open VariationBI

theorem uniformGrowth (θ C σ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1/4)
    (hC : 0 < C) (hσ : θ < σ) (hσ' : σ < 1/4) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (P : ℕ → Bool), N₀ ≤ N →
      (∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ) →
      (∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (remInt P s) (Set.Ici (1:ℝ)) ∧
        AnalyticAt ℂ (reg P) s ∧ AnalyticAt ℂ zreg s) →
      (∀ s : ℂ, θ < s.re → |s.im| ≤ (N:ℝ) →
        analyticOrderAt (reg P) s = analyticOrderAt zreg s) →
      ∃ D : ℂ → ℂ,
        (∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → |s.im| ≤ 9/10*(N:ℝ) →
          DifferentiableAt ℂ D s ∧ ‖D s‖ ≤ K * height |s.im|) ∧
        LSeriesSummable (fun m => (delta P m : ℂ)) 4 ∧
        (∀ s : ℂ, s.re = 4 → |s.im| ≤ 9/10*(N:ℝ) →
          D s = LSeries (fun m => (delta P m : ℂ)) s) := by
  have ht : θ < 1 := by linarith
  obtain ⟨r,hr,ha⟩ := anchor hθ ht hC
  obtain ⟨M,hM,hb⟩ := coarse hθ ht hC (by linarith : θ < θ+(σ-θ)/6)
  obtain ⟨K,hK,N₀,hpos,hd⟩ := diskBound hr hM hσ (by linarith)
  refine ⟨K,hK,N₀,?_⟩
  intro N P hN hA hF ho
  have hZ : AnalyticOnNhd ℂ zreg {s : ℂ | θ < s.re} := fun s hs => (hF s hs).2.2
  have hreg : AnalyticOnNhd ℂ (reg P) {s : ℂ | θ < s.re} := fun s hs => (hF s hs).2.1
  obtain ⟨H,hh⟩ := quotient ht (by simp [zreg]) hreg hZ ho
  have hder := hd N (reg P) zreg H hN hZ hh (ha P hA hZ) (hb P hA hZ)
  refine ⟨fun s => -(deriv H s / H s), ?_, seriesOnWindow P θ C hθ' hC N
    (hpos.trans_le hN) hA H hh⟩
  intro s hs hs' him
  have hi : |s.im| ≤ (N:ℝ) := him.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  obtain ⟨han,hn,_⟩ := hh s (hσ.trans_le hs) hi
  exact ⟨(han.deriv.differentiableAt.div han.differentiableAt hn).neg,
    by rw [norm_neg]; exact hder s hs hs' him⟩

end WindowBN
