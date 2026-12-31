import Conjectures.TriangleLogSaving.Gv06.Alone
import Conjectures.TriangleLogSaving.Gv06.Setup

open Finset Filter Real
open scoped Classical
namespace PairG
open CellP

private theorem conflictCount {N b m Q : ℕ} {E : Finset Row}
    (h : Frame N b m Q) (hs : Supply N b m Q E) (e : Row) :
    ((E.filter fun a => a ≠ e ∧ (a.y = e.y ∨ a.y-a.d = e.y-e.d)).card:ℝ) ≤
      2*tau N := by
  obtain ⟨D, hD, _, hu⟩ := steps h
  let F := E.filter fun a => a.y = e.y
  let G := E.filter fun a => a.y-a.d = e.y-e.d
  have hm (a : Row) (ha : a ∈ E) : a.d ∈ D := (hD _).mpr (hs.1 a ha).1
  have hF : F.card ≤ D.card := by
    apply card_le_card_of_injOn Row.d
    · exact fun a ha => hm a (mem_filter.mp ha).1
    · intro a ha c hc hd
      obtain ⟨ha, hy⟩ := mem_filter.mp ha
      obtain ⟨hc, hz⟩ := mem_filter.mp hc
      exact hs.2.2 ha hc (Prod.ext hd (hy.trans hz.symm))
  have hb := h.bn
  have hG : G.card ≤ D.card := by
    apply card_le_card_of_injOn Row.d
    · exact fun a ha => hm a (mem_filter.mp ha).1
    · intro a ha c hc hd
      obtain ⟨ha, hy⟩ := mem_filter.mp ha
      obtain ⟨hc, hz⟩ := mem_filter.mp hc
      have had := (hs.1 a ha).1.2.1
      have hcd := (hs.1 c hc).1.2.1
      have hay := (hs.1 a ha).2.2.2.1
      have hcy := (hs.1 c hc).2.2.2.1
      exact hs.2.2 ha hc (Prod.ext hd (show a.y = c.y by omega))
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
  norm_cast
  apply le_trans _ ((card_union_le F G).trans (show F.card + G.card ≤ 2*D.card by omega))
  apply card_le_card
  intro a ha
  obtain ⟨ha, _, hy | hy⟩ := mem_filter.mp ha
  · exact mem_union_left _ (mem_filter.mpr ⟨ha, hy⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨ha, hy⟩)

theorem clash {N b m Q : ℕ} {δ : ℝ} {E : Finset Row}
    (h : Frame N b m Q) (hp : 0 < δ) (hf : Few N δ)
    (hs : Supply N b m Q E) (e : Row) (he : e ∈ E) :
    (((starts b).filter fun x => ¬Alone b E e x).card:ℝ) * tau N ^ 2 ≤ 2 * δ * N := by
  let C := E.filter fun a => a ≠ e ∧ (a.y = e.y ∨ a.y-a.d = e.y-e.d)
  let P := fun a : Row => pair N ((e.u:ℤ)-a.u)
  have hb := h.bn
  have hlo := h.lo
  have hu (a : Row) (ha : a ∈ E) : a.u ≤ N := by
    have hd := (hs.1 a ha).1.2.1
    have ha' := (hs.1 a ha).2.2.1
    omega
  have sub : (starts b).filter (fun x => ¬Alone b E e x) ⊆ C.biUnion P := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    unfold Alone at hn
    push Not at hn
    obtain ⟨a, ha, hne, hy, hz⟩ := hn
    refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, hne, hy⟩, ?_⟩
    obtain ⟨hx, hpx⟩ := mem_filter.mp hx
    obtain ⟨hz, hpz⟩ := mem_filter.mp hz
    rw [mem_Ico] at hx hz
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), hpx, x+e.u-a.u,
      mem_Icc.mpr (by omega), hpz, by omega⟩
  have hcard : (((starts b).filter fun x => ¬Alone b E e x).card:ℝ) ≤
      ∑ a ∈ C, ((P a).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le)
  have ht : 0 < tau N := by linarith [h.tl]
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc, ← pow_succ]
  calc
    _ ≤ (∑ a ∈ C, ((P a).card:ℝ)) * tau N ^ 3 :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ∑ _a ∈ C, δ * N := by
      rw [sum_mul]
      apply sum_le_sum
      intro a ha
      obtain ⟨ha, hne, _⟩ := mem_filter.mp ha
      have hdiff : a.u ≠ e.u := fun hh => hne (hs.2.1 ha he hh)
      have ha' := hu a ha
      have he' := hu e he
      exact hf _ (by omega) (by omega)
    _ = (C.card:ℝ) * (δ*N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2*tau N * (δ*N) := mul_le_mul_of_nonneg_right (conflictCount h hs e) (by positivity)
    _ = _ := by ring

end PairG
