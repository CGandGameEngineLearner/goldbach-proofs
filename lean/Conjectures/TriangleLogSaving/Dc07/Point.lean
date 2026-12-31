import Conjectures.TriangleLogSaving.Dc07.Budget
import Conjectures.TriangleLogSaving.Dc07.Sigma
import Conjectures.TriangleLogSaving.Dc07.Top
import Conjectures.TriangleLogSaving.Dc07.Build

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes

open scoped Topology

open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

noncomputable def maxHit (N K D : ℕ) := (range (N+1)).sup (fun t => if hit N K D t then t else 0)

private theorem atmost {t : ℕ} (h : hit N K D t) : t ≤ maxHit N K D := by
  have h' := h
  obtain ⟨S,T,hS,_,_,_,_,he,_⟩ := h'
  have hs : S ⊆ Icc 1 N := by
    intro x hx
    have h := hS hx
    simp only [fine, mem_filter] at h
    exact h.1.1.1
  have ht : t ≤ N := by
    rw [← he]
    exact (card_filter_le _ _).trans ((card_le_card hs).trans (by simp))
  have hp : t ∈ range (N+1) := mem_range.mpr (by omega)
  have hh := le_sup (f := fun t => if hit N K D t then t else 0) hp
  rw [ite_eq_left h] at hh
  exact hh

theorem point (g : Site K Z N D X V d δ) {L : ℝ} (hL : 0 < L) (hl : L ≤ log Z)
    (hl' : log Z ≤ 2*L)
    (hp : (N:ℝ) ≤ 10^9*(gold N).card*L^2)
    (he : ((endpoint N D V δ).card:ℝ)*log V*log d*log X-sg N*X*(δ+exp (-δ)-1) ≤ sg N*X*δ^2) :
    let M := sg N*X*min (δ^2) (1/(K:ℝ))/L^3
    1/10^14*M ≤ (maxHit N K D:ℝ) ∧ (maxHit N K D:ℝ) ≤ 10000*M := by
  intro M
  have hz : 0 < log Z := by linarith
  obtain ⟨k,hk,hg,hb,hc⟩ := budget g (sup_sg g) (hp.trans (by gcongr))
  have hh := construct g k hk hg hb
  have hk' := atmost hh
  have hm : hit N K D (maxHit N K D) := by
    obtain ⟨t,_,h⟩ := Finset.exists_mem_eq_sup (range (N+1)) (nonempty_range_iff.mpr (by omega))
      (fun t => if hit N K D t then t else 0)
    change maxHit N K D = _ at h
    split at h
    · rwa [h]
    · omega
  have hu := top g he hm
  dsimp only [M]
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left
      (show (log Z)^3 ≤ (2*L)^3 by gcongr) (show 0 ≤ (k:ℝ)*256*10^10 by positivity)
    have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk')
      (show 0 ≤ L^3 by positivity)
    linarith [show 0 ≤ (k:ℝ)*L^3 by positivity]
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by gcongr : L^3 ≤ (log Z)^3)
      (Nat.cast_nonneg _)).trans (by linarith)

end Lanes
