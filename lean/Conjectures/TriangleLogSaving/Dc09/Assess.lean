import Conjectures.TriangleLogSaving.Dc09.BillMid
import Conjectures.TriangleLogSaving.Dc09.BillEnd
import Conjectures.TriangleLogSaving.Dc09.Coarea

noncomputable section
namespace Dike
open Finset Real Filter
open scoped Classical Topology
open Wdg Lanes

theorem assess {K M : ℕ} (hk : 1000000 ≤ K) {u : ℝ} (hu : 0 < u) (hs : u ≤ 1/100000)
    (hl : 1000*K ≤ u^2*M) (hm : (M:ℝ) ≤ u*(K:ℝ)^2)
    (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    (h0 : ∀ j, f 0 j = 1) (hn : ∀ j, f (2*K+1) j = 0) :
    target K M u ≤ ∑ i ∈ range (2*K+1), feesR K M i f := by
  have hb (g : ℕ → ℕ → ℝ) (hg : ∀ i j, g i j = 0 ∨ g i j = 1)
      (g0 : ∀ j, g 0 j = 1) (gn : ∀ j, g (2*K+1) j = 0) :
      target K M u ≤ ∑ i ∈ range (2*K+1), feesR K M i g := by
    rcases billEnd hk hu hs hl hm g hg g0 gn with ⟨ha, hc⟩ | ⟨i, hi, he⟩
    · refine (min_le_right _ _).trans (billMid hk u hu.le g ?_ ha hc)
      intro i j
      rcases hg i j with e | e <;> simp [e]
    · exact he.trans (single_le_sum (fun j hj =>
        feesR_nn K M j (by omega) (Nat.le_of_lt_succ (mem_range.mp hj)) g)
        (mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hc := coarea ((range (2*K+1)).sigma (nets K M)) (2*K+1) f
    (fun e => (e.1, e.2.1)) (fun e => (e.1+1, e.2.2))
    (fun e => rateR K e.1 e.2.1 e.2.2) (target K M u) hf h0 hn
    (fun g hg g0 gn => by rw [sum_sigma]; exact hb g hg g0 gn)
  rw [sum_sigma] at hc
  exact hc

end Dike
