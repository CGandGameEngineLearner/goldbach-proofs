import Conjectures.TriangleLogSaving.Lc11.Codes
import Conjectures.TriangleLogSaving.Lc11.Pull
import Conjectures.TriangleLogSaving.Lc11.Product

open Finset
namespace LCbl

theorem upper {D h s l : ℕ} {B : Finset F} {P : F}
    (hl : h < 2^l) (hp : P.card ≤ h) (hh : ∀ T ∈ B, T ≠ ∅ → (T ∩ P).Nonempty)
    (hb : ∀ T ∈ B, T ⊆ base D ∧ T.card ≤ 2)
    (hf : Fits (h+1) (model h) s) : Fits D B ((1+s)^l-1) := by
  obtain ⟨φ, hφ, hit⟩ := codes D h l hl P hp
  obtain ⟨f,hg,hs,ht⟩ := hf
  let g := fun (i : Fin l) (T : F) => 1 - f (φ i T)
  have sp := product D l (1+s) g (fun i => pull (hφ i) hs)
  refine ⟨fun T => 1 - ∏ i, g i T, ⟨?_, ?_⟩, ?_, ?_⟩
  · have e : ∀ i, g i ∅ = 1 := fun i => by simp [g, (hφ i).1, hg.1]
    simp [e]
  · intro T hT
    by_cases ex : ∃ i, f (φ i T) = 1
    · obtain ⟨i, hi⟩ := ex
      have hz : ∏ j, g j T = 0 := prod_eq_zero (mem_univ i) (by simp [g, hi])
      exact Or.inr (by simp [hz])
    · have e : ∀ i, g i T = 1 := fun i => by
        simp [g, (hg.2 _ ((hφ i).2.1 _ hT)).resolve_right (fun a => ex ⟨i,a⟩)]
      exact Or.inl (by simp [e])
  · have e : 1 + ((1 + s)^l - 1) = (1+s)^l := by
      have : 0 < (1+s)^l := by positivity
      omega
    simp only [e, sub_sub_cancel]
    exact sp
  · intro T hT he
    obtain ⟨i, hi, hn⟩ := hit T (hb T hT).2 (hh T hT he)
    have hz : ∏ j, g j T = 0 := prod_eq_zero (mem_univ i) (by simp [g, ht _ hi hn])
    simp [hz]

end LCbl
