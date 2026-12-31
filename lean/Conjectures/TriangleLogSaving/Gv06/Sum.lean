import Conjectures.TriangleLogSaving.Gv06.Alone

open Finset
open scoped Classical
noncomputable section
namespace PairG

def active (b m : ℕ) (E : Finset Row) (n : ℕ) := E.filter fun e => n-e.u ∈ fine b m E e

private lemma rowRange {N b m Q x : ℕ} {e : Row} (h : Frame N b m Q)
    (he : Legal N b m Q e) (hx : x ∈ starts b) :
    1199*b ≤ x+e.u ∧ x+e.u ≤ 1203*b ∧ Even (x+e.u) := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hx
  have := mem_Ico.mp hi
  have := h.bn
  obtain ⟨⟨hd,hd',-⟩,hu,hu',-,-,-,-,-,-,ho,-⟩ := he
  exact ⟨by omega,by omega,(hp.odd_of_ne_two (by omega)).add_odd ho⟩

private lemma restore {N b m Q n : ℕ} {E : Finset Row} {e : Row}
    (h : Frame N b m Q) (hx : n-e.u ∈ fine b m E e) : n-e.u+e.u = n := by
  have := h.bn
  have := mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1
  omega

theorem busy {N b m Q n : ℕ} {E : Finset Row} (h : Frame N b m Q) (hs : Supply N b m Q E)
    (hn : (active b m E n).Nonempty) :
    1199*b ≤ n ∧ n ≤ 1203*b ∧ Even n ∧ Batch N b m Q n (active b m E n) := by
  obtain ⟨e,he⟩ := hn
  obtain ⟨he,hx⟩ := mem_filter.mp he
  have hr := rowRange h (hs.1 e he) (mem_filter.mp hx).1
  rw [restore h hx] at hr
  have sub : active b m E n ⊆ E := filter_subset _ _
  have uniq (a c : Row) (ha : a ∈ active b m E n) (hc : c ∈ active b m E n)
      (hy : a.y = c.y ∨ a.y-a.d = c.y-c.d) : a = c := by
    by_contra ne
    have hf := (mem_filter.mp hc).2
    have hb := (mem_filter.mp hf).2.2 a (sub ha) ne hy
    rw [restore h hf] at hb
    exact hb (mem_filter.mp (mem_filter.mp ha).2).1
  refine ⟨hr.1,hr.2.1,hr.2.2,⟨fun a ha => hs.1 a (sub ha),
    hs.2.1.mono sub,hs.2.2.mono sub⟩,?_,?_,?_⟩
  · intro a ha
    have hf := (mem_filter.mp ha).2
    obtain ⟨hs',hc,-⟩ := mem_filter.mp hf
    rw [restore h hf] at hc
    exact ⟨hs',hc⟩
  · exact fun a ha c hc hy => uniq a c ha hc (Or.inl hy)
  · exact fun a ha c hc hy => uniq a c ha hc (Or.inr hy)

theorem sum_active {N b m Q : ℕ} {E : Finset Row} (h : Frame N b m Q) (hs : Supply N b m Q E) :
    ∑ n ∈ Icc 1 N, (active b m E n).card = ∑ e ∈ E, (fine b m E e).card := by
  simp only [active, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter]
  apply card_bij (fun n _ => n-e.u)
  · exact fun n hn => (mem_filter.mp hn).2
  · intro n hn k hk heq
    have ha := restore h (mem_filter.mp hn).2
    have hb := restore h (mem_filter.mp hk).2
    omega
  intro x hx
  have := h.bn
  have := h.lo
  have := rowRange h (hs.1 e he) (mem_filter.mp hx).1
  exact ⟨x+e.u,mem_filter.mpr ⟨mem_Icc.mpr (by omega),by simpa using hx⟩,by simp⟩

end PairG
