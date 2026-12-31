import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Layers
import Conjectures.TriangleLogSaving.Gw05.Orient
import Conjectures.TriangleLogSaving.Gw05.Window

namespace GW5

open Finset

private theorem lockBounds : envelope ⊆ Icc 8000049 15999019 := by
  have hK : K ⊆ Icc 8000049 15999019 := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · have h := mem_Icc.mp (Xbounds hz)
      exact mem_Icc.mpr (by omega)
    · obtain ⟨x, hx, he⟩ := mem_image.mp hz
      have h := mem_Icc.mp (Xbounds hx)
      unfold c at he
      exact mem_Icc.mpr (by omega)
  intro z hz
  rcases mem_union.mp hz with hS | hT
  · rcases mem_union.mp hS with hz | hz
    · exact hK hz
    · obtain ⟨x, hx, he⟩ := mem_image.mp hz
      have h := mem_Icc.mp (Xbounds hx)
      unfold a at he
      exact mem_Icc.mpr (by omega)
  · rcases mem_union.mp hT with hz | hz
    · exact hK hz
    · obtain ⟨x, hx, he⟩ := mem_image.mp hz
      have h := mem_Icc.mp (Xbounds hx)
      unfold b at he
      exact mem_Icc.mpr (by omega)

private theorem lockGap {F Y : Finset ℕ} (he : ∀ d : ℕ, 0 < d → R F d = R Y d)
    (x d : ℕ) (hd : 0 < d) (hx : x ∈ F) (hx' : x+d ∈ F) :
    ∃ y ∈ Y, y+d ∈ Y := by
  have hp : 0 < R F d := by
    unfold R
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩
  rw [he d hd] at hp
  unfold R at hp
  obtain ⟨y, hy⟩ := card_pos.mp hp
  exact ⟨y, mem_filter.mp hy⟩

set_option maxRecDepth 4096 in
private theorem lockSeeds :
    8011671 ∈ X ∧ 10711017 ∈ X ∧ 10706613 ∈ X ∧ 10704639 ∈ X := by
  simp only [X, List.mem_toFinset]
  decide +kernel

private theorem lockHigh {x : ℕ} (h : x ∈ X) : x + c ∈ K :=
  mem_union.mpr (Or.inr (mem_image.mpr ⟨x, h, rfl⟩))

private theorem lockRight {F Y : Finset ℕ} (hk : K ⊆ F) (hf : F ⊆ envelope)
    (hb : Y ⊆ Icc 8000049 15999019) (he : ∀ d : ℕ, 0 < d → R F d = R Y d)
    (hl : 8000049 ∈ Y) (hr : 15999019 ∈ Y) (hz : 8011671 ∈ Y) :
    Y ⊆ envelope := by
  have hlow : 8000049 ∈ F := hk (mem_union.mpr (Or.inl Xlo))
  obtain ⟨_, hx₁, hx₂, hx₃⟩ := lockSeeds
  have force (d : ℕ) (hd : d = 7987168 ∨ d = 7982764 ∨ d = 7980790)
      (h : 8000049+d ∈ F) : 8000049+d ∈ Y := by
    obtain ⟨u, hu, hv⟩ := lockGap he 8000049 d (by omega) hlow h
    have eq := pin1 hf hb he hl hr hz hd hu hv
    rwa [eq] at hv
  exact pinAll hf hb he hl hr hz
    (force 7987168 (Or.inl rfl) (hk (lockHigh hx₁)))
    (force 7982764 (Or.inr (Or.inl rfl)) (hk (lockHigh hx₂)))
    (force 7980790 (Or.inr (Or.inr rfl)) (hk (lockHigh hx₃)))

theorem lock {F C : Finset ℕ} (hk : K ⊆ F) (hf : F ⊆ envelope) (hc : C.card = 645)
    (he : ∀ d : ℕ, 0 < d → R F d = R C d) :
    ∃ Y : Finset ℕ, Y.card = 645 ∧ cong Y C ∧ Y ⊆ envelope ∧
      (∀ d : ℕ, 0 < d → R F d = R Y d) := by
  have hlow : 8000049 ∈ F := hk (mem_union.mpr (Or.inl Xlo))
  have hhigh : 15999019 ∈ F := hk (lockHigh Xhi)
  have hseed : 8011671 ∈ F := hk (mem_union.mpr (Or.inl lockSeeds.1))
  obtain ⟨Y, hcard, hy, hl, hr, hb, heY⟩ :=
    orient hlow hhigh (fun _ hx => lockBounds (hf hx)) he
  obtain ⟨u, hu, hv⟩ := lockGap heY 8011671 7987348 (by decide) hseed hhigh
  rcases pin0 hf hb heY hl hr hu hv with h | h
  · rw [h] at hv
    obtain ⟨Z, hZ, hz, hl', hr', hb', heZ, hp⟩ :=
      orient_flip hy hl hr hb heY hv
    exact ⟨Z, hZ.trans (hcard.trans hc), hz, lockRight hk hf hb' heZ hl' hr' hp, heZ⟩
  · rw [h] at hu
    exact ⟨Y, hcard.trans hc, hy, lockRight hk hf hb heY hl hr hu, heY⟩

end GW5
