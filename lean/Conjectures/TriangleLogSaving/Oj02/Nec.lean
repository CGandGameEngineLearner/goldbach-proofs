import Conjectures.TriangleLogSaving.Oj02.NecRules
import Conjectures.TriangleLogSaving.Oj02.NecDisj
namespace OJ
open Finset Nec
open scoped Classical

private theorem necBit (f : ℕ → Finset ℕ) (hv : valid f) (w : Rule)
    (hd : w.d ∈ G) (hdv : w.v ∈ f w.d) (i : ℕ) (hi : i ∈ N)
    (x : ℕ) (hx : coord w x) :
    bit w i (decide (i ∈ G ∧ 112 ∈ f i)) x ↔ x ∈ row f i := by
  rw [bit, Verify.M_spec i hi x hx.1, row, mem_union]
  refine or_congr Iff.rfl ?_
  rw [decide_eq_true_eq]
  by_cases h : x = w.v
  · rw [ite_eq_left h, h]
    constructor
    · rintro rfl
      rw [ite_eq_left hd]
      exact hdv
    · intro hxi
      split at hxi
      · exact vunique f hv hd hdv ‹i ∈ G› hxi
      · exact (notMem_empty _ hxi).elim
  · rw [ite_eq_right h]
    constructor
    · rintro ⟨rfl, hiG, hi112⟩
      rw [ite_eq_left hiG]
      exact hi112
    · intro hxi
      by_cases hiG : i ∈ G
      · rw [ite_eq_left hiG] at hxi
        have hm : x ∈ X := hv.1 ▸ mem_biUnion.mpr ⟨i,hiG,hxi⟩
        have he := (hx.2 hm).resolve_left h
        exact ⟨he, hiG, he ▸ hxi⟩
      · rw [ite_eq_right hiG] at hxi
        exact (notMem_empty _ hxi).elim

theorem nec (f : ℕ → Finset ℕ) (hv : valid f) (hp : passes N (row f)) :
    allowed f := by
  intro d hd v hdv hban
  have hX : v ∈ X := hv.1 ▸ mem_biUnion.mpr ⟨d, hd, hdv⟩
  obtain ⟨w, hw, rfl, rfl⟩ := coverage d hd v hX hban
  obtain ⟨hx, hy, hz, ht, hxy, hxt, hyt, hzt, hsmall⟩ := Nec.checked w hw
  have hbig : 2 ≤ (N.filter fun i => sep (row f i) w.x w.y ∧
      (if w.x = w.z then sep (row f i) w.x w.t else ¬sep (row f i) w.z w.t)).card := by
    by_cases e : w.x = w.z
    · simp only [ite_eq_left e]
      exact (hp w.x hx.1 w.y hy.1 w.t ht.1 hxy hxt hyt).1
    · simp only [ite_eq_right e]
      exact (hp w.x hx.1 w.y hy.1 w.z hz.1 hxy e (hzt e).1).2
        w.t ht.1 hxt.symm hyt.symm (hzt e).2
  apply Nat.not_le_of_gt hsmall (hbig.trans (card_le_card ?_))
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  have hs := necBit f hv w hd hdv i hi
  have hh : hit w i (decide (i ∈ G ∧ 112 ∈ f i)) := by
    simp only [hit, hs w.x hx, hs w.y hy, hs w.z hz, hs w.t ht]
    exact he
  by_cases h : i ∈ G ∧ 112 ∈ f i
  · rw [decide_eq_true h] at hh
    exact Or.inr ⟨h.1, hh⟩
  · rw [decide_eq_false h] at hh
    exact Or.inl hh

end OJ
