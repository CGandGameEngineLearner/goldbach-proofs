import Conjectures.TriangleLogSaving.Eg05.DetBox
import Conjectures.TriangleLogSaving.Eg05.Sample

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Site
open EG05.Fourier EG05.Uniform EG05.Local

variable {C B : ℕ} {c : ℝ} (s : Site C B) {u : Slot} {w : Walk}

def board (u : Slot) := panel (s.leftAt u) (s.baseAt u) (s.downAt u) (s.endAt u)

structure Selected (s : Site C B) (u : Slot) (w : Walk) : Prop where
  slot : u ∈ s.slots
  mod : w.1 ∈ s.mods
  loc : Located (s.leftAt u) (s.baseAt u) (s.downAt u) (s.endAt u) w.2
  color : Pattern w.2
  works : s.menu.works w

theorem panel_sample (tr : Transfers C) (ha : AmpBudget c) (hu : u ∈ s.slots) :
    ∃ R : Finset Walk, (∀ w ∈ R, s.Selected u w) ∧ tagsApart R ∧
      yieldAt B c * (s.T:ℝ)^32 ≤ EG05.height s.M^4*R.card := by
  have hz := s.scales hu
  obtain ⟨R,hR,ht,hc⟩ := s.sample tr ha hz.shape (s.slots_volume hu) hz.ready hz.fits
    (fun _ hx => (panel_located hx).immersed_at hz s.regime)
  refine ⟨R,?_,ht,hc⟩
  intro w hw
  obtain ⟨hk,hx,hm⟩ := hR w hw
  exact ⟨hu,hk,panel_located hx,(color_mem.mp hx).2,hm⟩

end EG05.Site
end
