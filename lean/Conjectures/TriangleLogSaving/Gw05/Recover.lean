import Conjectures.TriangleLogSaving.Gw05.Anchors
import Conjectures.TriangleLogSaving.Gw05.Compare

namespace GW5
open Finset

private theorem reduce_table {P C : Finset ℕ} (hp : P ⊆ X) (hc : C.card = 645)
    (he : ∀ d : ℕ, 0 < d → R (layer P) d = R C d) :
    ∃ Q ⊆ X, cong (layer Q) C ∧ (∀ d : ℕ, 0 < d → R (layer P) d = R (layer Q) d) := by
  have hk : K ⊆ layer P := fun _ h => mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))
  obtain ⟨Y, hn, hy, hf, hd⟩ := lock hk (layer_sub hp) hc he
  obtain ⟨hc',hs⟩ := layer_R hp
  have h₁ := (hd c (by decide)).symm.trans hc'
  have h₂ := (hd 5242880 (by decide)).symm.trans hs
  obtain ⟨Q,hq,rfl⟩ := layer_rec hf hn h₁ h₂
  exact ⟨Q,hq,hy,hd⟩

theorem recover (C : Finset ℕ) (hc : C.card = S.card)
    (he : ∀ d : ℕ, 0 < d → R S d = R C d) : cong S C ∨ cong T C := by
  have h : ∀ d : ℕ, 0 < d → R (layer ∅) d = R C d := by rw [layer_empty]; exact he
  obtain ⟨Q,hq,hc',hd⟩ := reduce_table (empty_subset X) (hc.trans Scard) h
  rw [layer_empty] at hd
  rcases class_base hq hd with e | e
  · left; rwa [← e]
  · right; rwa [← e]

theorem recover_one (x : ℕ) (hx : x ∈ X) (C : Finset ℕ) (hc : C.card = (V x).card)
    (he : ∀ d : ℕ, 0 < d → R (V x) d = R C d) : cong (V x) C := by
  have h : ∀ d : ℕ, 0 < d → R (layer {x}) d = R C d := by rw [layer_single hx]; exact he
  obtain ⟨Q,hq,hc',hd⟩ :=
    reduce_table (singleton_subset_iff.mpr hx) (hc.trans (Vcard x hx)) h
  rw [layer_single hx] at hd
  rw [class_move hq hx hd] at hc'
  exact hc'

end GW5
