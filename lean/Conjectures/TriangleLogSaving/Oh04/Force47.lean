import Conjectures.TriangleLogSaving.Oh04.Wide
import Conjectures.TriangleLogSaving.Oh04.Force47Data

namespace OI
open Finset OE Search
open scoped Classical

namespace Pins

abbrev distinguishes (U : Finset ℕ) (t : Triple) := sep U t.1 t.2.1 ∧ sep U t.1 t.2.2

variable {U : Finset ℕ} {t : Triple} {i : ℕ}

lemma capable (hs : U ⊆ bits (B i)) (ha : distinguishes U t) : can i t := by
  by_cases hx : t.1 ∈ U
  · exact .inl (mem_bits.mp (hs hx))
  · exact .inr ⟨mem_bits.mp (hs (Classical.byContradiction fun h => hx (ha.1.mpr h))),
      mem_bits.mp (hs (Classical.byContradiction fun h => hx (ha.2.mpr h)))⟩

/- A row handling a root triple must contain its first point, and
is contained in one of that point's three parent rows. -/
lemma root_row (hp : U ∈ pool) (ht : t ∈ roots) (ha : distinguishes U t) :
    t.1 ∈ U ∧ ∃ i ∈ P, U ⊆ bits (B i) := by
  have hn : ¬U ∈ wide := by
    intro hw
    obtain ⟨u,hu,rfl⟩ := wide_bound hw
    exact wide_block u hu t ht (by simpa only [distinguishes,sep,mem_bits] using ha)
  have hr : ∃ i ∈ P, U ⊆ row i := by
    by_contra hn'
    exact hn (mem_filter.mpr ⟨hp,fun i hi hs => hn' ⟨i,hi,hs⟩⟩)
  obtain ⟨i,hi,hs⟩ := hr
  have hl : i < 26 := mem_range.mp hi
  rw [row_eq i (by omega)] at hs
  refine ⟨?_,i,hi,hs⟩
  by_contra hx
  apply apart i hi t ht
  exact ⟨mem_bits.mp (hs (Classical.byContradiction fun h => hx (ha.1.mpr h))),
    mem_bits.mp (hs (Classical.byContradiction fun h => hx (ha.2.mpr h)))⟩

lemma resolve47 (h0 : start.1 ∈ U) (h1 : ∃ i ∈ P, U ⊆ bits (B i))
    (hall : ∀ t ∈ pins, distinguishes U t) : U = row 47 := by
  obtain ⟨i,hi,hs⟩ := h1
  have ea := hall _ anchor_pin
  have ei := parent i hi (mem_bits.mp (hs h0)) (capable hs ea)
  subst i
  have h99 : 99 ∉ U := fun h => avoids (mem_bits.mp (hs h))
  have h164 : 164 ∈ U := ea.2.mpr h99
  rw [row_eq 47 (by decide)]
  apply Subset.antisymm
  · intro x hx
    have hb := hs hx
    by_contra hbad
    obtain ⟨t,ht,htx,hy⟩ := targets x (bits_inside _ hb)
      (mem_bits.mp hb) (fun h => hbad (mem_bits.mpr h))
    have hm : t.1 ∈ U := by rcases htx with e|e <;> rw [e]; exact h0; exact h164
    exact (hall t ht).1.mp hm (hy.symm ▸ hx)
  · intro x hx
    rcases desired x (bits_inside _ hx) (mem_bits.mp hx) with rfl|rfl
    · exact h0
    · exact h164

end Pins
open Pins

theorem force47 {S : Finset (Finset ℕ)} (hp : S ⊆ pool) (hc : S.card ≤ 6)
    (h : ∀ t ∈ queries, ∃ U ∈ S, sep U t.1 t.2.1 ∧ sep U t.1 t.2.2) :
    row 47 ∈ S := by
  choose! f hf hf' using h
  have hr : ∀ t ∈ roots, t.1 ∈ f t ∧ ∃ i ∈ P, f t ⊆ bits (B i) := by
    intro t ht
    have hm : t ∈ queries := mem_union_left _ ht
    exact root_row (hp (hf t hm)) ht (hf' t hm)
  have hin : Set.InjOn f ↑roots := by
    intro t ht s hs he
    obtain ⟨h0,i,hi,hts⟩ := hr t ht
    have h1 := (hr s hs).1
    rw [←he] at h1
    exact Pins.unique i hi t ht (mem_bits.mp (hts h0)) s hs (mem_bits.mp (hts h1))
  have heq : roots.image f = S := by
    apply eq_of_subset_of_card_le
    · intro U hU
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hU
      exact hf t (mem_union_left _ ht)
    · rw [card_image_of_injOn hin,six]
      exact hc
  have hall : ∀ t ∈ pins, distinguishes (f start) t := by
    intro t ht
    have hm : t ∈ queries := mem_union_right _ ht
    obtain ⟨r,hr',hft⟩ := mem_image.mp (heq.symm ▸ hf t hm : f t ∈ roots.image f)
    have ha : distinguishes (f r) t := hft.symm ▸ (hf' t hm : distinguishes (f t) t)
    obtain ⟨hx,i,hi,hs⟩ := hr r hr'
    have er := first i hi r hr' (mem_bits.mp (hs hx)) t ht (capable hs ha)
    exact er ▸ ha
  obtain ⟨h0,h1⟩ := hr start start_root
  rw [←resolve47 h0 h1 hall]
  exact hf start (mem_union_left _ start_root)

end OI

