import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Cast
import Conjectures.TriangleLogSaving.Ow05.LocalSet
import Conjectures.TriangleLogSaving.Ow05.Packet

/- WEncode -/

namespace F
open Finset
open scoped Classical

theorem axis_unique {C U : Finset ℕ} {i : ℕ} (hc : C ∈ E) (hu : U ∈ E)
    (ha : Axis C i) (hb : Axis U i) : C = U := by
  have hv' := (mem_filter.mp hc).2.1.2.2
  have hu' := (mem_filter.mp hu).2.1.2.2
  have hh := flip_card (V := paint (extra i)) (filter_subset _ _)
  rcases ha.2 with h1|h1 <;> rcases hb.2 with h2|h2
  · exact h1.trans h2.symm
  · rw [h1] at hv'
    rw [h2] at hu'
    omega
  · rw [h1] at hv'
    rw [h2] at hu'
    omega
  exact h1.trans h2.symm

theorem Cup.encode {H : Finset (Finset ℕ)} (h : admissible H) : ∃ a, Encodes H a := by
  have hs : H ⊆ E := by
    intro C hc
    obtain ⟨sm,ho⟩ := h.1 C hc
    refine mem_filter.mpr ⟨mem_powerset.mpr sm.1,sm,ho,?_⟩
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro S ht
    apply eq_empty_iff_forall_notMem.mp h.2.1 S
    obtain ⟨hS,w⟩ := mem_filter.mp ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (insert_subset (mem_union_right B hc) subset_union_left),sz⟩,w⟩
  choose! a ha using fun C (hc : C ∈ H) => listed C (hs hc)
  refine ⟨a,?_,ha⟩
  intro C hc U hu eq
  exact axis_unique (hs hc) (hs hu) (ha _ hc) (eq.symm ▸ ha _ hu)
end F

/- WReady -/

namespace F.Cup
open Finset
open scoped Classical

set_option maxRecDepth 8192 in
theorem boundedXi : ∀ t ∈ List.range 784, xi t < 784 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gap_hit {H : Finset (Finset ℕ)} (hs : sep (B ∪ H))
    {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ gaps) : ∃ C ∈ H, hit C q := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hq
  have hu : 2 ≤ count (B ∪ H) q := by
    by_cases e : q.1 = q.2.2.1
    · exact hs.1 q ht e
    exact hs.2 q ht e
  by_contra hn
  apply (not_le_of_gt hl)
  apply hu.trans
  apply card_le_card
  intro C hc
  obtain ⟨hC,hc⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨?_,hc⟩
  exact (mem_union.mp hC).resolve_right (fun h => hn ⟨C,h,hc⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem to_mt {t i : ℕ} {C : Finset ℕ} (ax : Axis C i)
    (ht : probe t ∈ tests) (h : hit C (probe t)) : mt t i = true := by
  unfold mt
  generalize probe t = q at ht h ⊢
  obtain ⟨x,y,z,w⟩ := q
  have hx := (mem_filter.mp ht).1
  simp only [mem_product] at hx
  obtain ⟨hx,hy,hz,hw⟩ := hx
  rcases ax.2 with rfl | rfl <;>
    by_cases e : x = z <;>
    simp [hit,paint,e,hx,hy,hz,hw] at h ⊢ <;>
    grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem prep {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ} (h : admissible H)
    (ha : Encodes H a) : ready (H.image a) := by
  refine ⟨fun i hi => (inside ha hi).1, ?_⟩
  intro t ht
  have hg : probe t ∈ gaps :=
    (Separation.Petal.listed (mem_range.mpr (boundedXi t (List.mem_range.mpr ht)))).1
  obtain ⟨C,hC,hc⟩ := gap_hit h.2.2.1 hg
  exact ⟨a C,mem_image_of_mem _ hC,to_mt (ha.2 _ hC) (mem_filter.mp hg).1 hc⟩

end F.Cup
