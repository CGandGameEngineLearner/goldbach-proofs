import Conjectures.TriangleLogSaving.Eg05.StockMass
import Conjectures.TriangleLogSaving.Eg05.SiteBuild

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Finish
open EG05.Fourier EG05.Uniform

variable {C B n : ℕ} {s : Site C B} {c : ℝ} {U : Finset Candidate}

lemma Stock.at_number (h : Stock s c U) (hn : Target s.T n)
    (hm : U.card ≤ s.T^16 * (layer s U n).card) :
    ∃ R : Finset Cycle, density B c*n/height n^2 ≤ (R.card:ℝ) ∧
      no_overlap R ∧ ∀ r ∈ R, good n r := by
  let V := layer s U n
  have he (p : Candidate) (hp : p ∈ V) (q : Candidate) (hq : q ∈ V)
      (i j : Fin 4) (he : draw s p i = draw s q j) : p = q :=
    h.distinct p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) i j he
  have hi : Set.InjOn (draw s) ↑V := fun p hp q hq e =>
    he p hp q hq 0 0 (congrFun e 0)
  refine ⟨V.image (draw s),?_,?_,?_⟩
  · rw [card_image_of_injOn hi]
    exact h.mass hn hm
  · intro r hr t ht hd i j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact hd (congrArg (draw s) (he p hp q hq i j hj))
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    have hx := h.valid p (mem_filter.mp hp).1
    rw [(mem_filter.mp hp).2] at hx
    exact hx

theorem conclusion :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max 4 N, Even n ∧ 4 ∣ n ∧
      ∃ R : Finset Cycle, δ*n/height n^2 ≤ (R.card:ℝ) ∧
        no_overlap R ∧ ∀ r ∈ R, good n r := by
  obtain ⟨C,hC,tr⟩ := transfers
  obtain ⟨c,_,ha⟩ := amp_budget
  let B := 100000000+1000*(C+1)^2
  refine ⟨density B c,density_pos _ _,?_⟩
  intro N
  obtain ⟨s,hs⟩ := site_exists hC (le_refl B) (max 4 N)
  obtain ⟨U,h⟩ := stock (c:=c) s tr ha
  obtain ⟨n,hn,hm⟩ := h.maximal
  exact ⟨n,hs.trans (s.yS.trans (hn.big s.regime)),hn.even,hn.mult,h.at_number hn hm⟩

end EG05.Finish
end
