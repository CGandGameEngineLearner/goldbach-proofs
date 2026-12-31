import Conjectures.TriangleLogSaving.Gw05.Geometry

namespace GW5

open Finset

def envelope := S ∪ T

def layer (P : Finset ℕ) := (K ∪ shift (X \ P) a) ∪ shift P b

theorem layer_empty : layer ∅ = S := by
  simp [layer, S, shift]

theorem layer_full : layer X = T := by
  simp [layer, T, shift]

theorem layer_single {x : ℕ} (hx : x ∈ X) : layer {x} = V x := by
  have hn : x + a ∉ K := fun hk =>
    Finset.disjoint_left.mp KdisA hk (mem_image.mpr ⟨x, hx, rfl⟩)
  have hb : shift {x} b = {x + b} := by simp [shift]
  have ha : shift (X \ {x}) a = (shift X a).erase (x + a) := by
    ext z
    simp only [shift, mem_image, mem_sdiff, mem_singleton, mem_erase]
    constructor
    · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
      exact ⟨fun e => hne (Nat.add_right_cancel e), y, hy, rfl⟩
    · rintro ⟨hne, y, hy, rfl⟩
      exact ⟨y, ⟨hy, fun e => hne (congrArg (fun n => n + a) e)⟩, rfl⟩
  ext z
  rw [layer, ha, hb, V, S]
  simp only [mem_union, mem_erase, mem_singleton, mem_insert]
  by_cases he : z = x + a
  · subst z
    simp [hn]
  · simp [he, or_comm]

theorem layer_sub {P : Finset ℕ} (h : P ⊆ X) : layer P ⊆ envelope := by
  intro z hz
  rcases mem_union.mp hz with hl | hb
  · apply mem_union.mpr
    left
    rcases mem_union.mp hl with hk | ha
    · exact mem_union.mpr (Or.inl hk)
    · obtain ⟨x, hx, he⟩ := mem_image.mp ha
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨x, (mem_sdiff.mp hx).1, he⟩))
  · obtain ⟨x, hx, he⟩ := mem_image.mp hb
    exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_image.mpr ⟨x, h hx, he⟩))))

private theorem envelopeParts {z : ℕ} (hz : z ∈ envelope) :
    ∃ x ∈ X, z = x ∨ z = x + a ∨ z = x + b ∨ z = x + c := by
  have hk (h : z ∈ K) : ∃ x ∈ X, z = x ∨ z = x + a ∨ z = x + b ∨ z = x + c := by
    rcases mem_union.mp h with hx | hc
    · exact ⟨z, hx, Or.inl rfl⟩
    · obtain ⟨x, hx, he⟩ := mem_image.mp hc
      exact ⟨x, hx, Or.inr (Or.inr (Or.inr he.symm))⟩
  rcases mem_union.mp hz with hs | ht
  · rcases mem_union.mp hs with h | ha
    · exact hk h
    · obtain ⟨x, hx, he⟩ := mem_image.mp ha
      exact ⟨x, hx, Or.inr (Or.inl he.symm)⟩
  · rcases mem_union.mp ht with h | hb
    · exact hk h
    · obtain ⟨x, hx, he⟩ := mem_image.mp hb
      exact ⟨x, hx, Or.inr (Or.inr (Or.inl he.symm))⟩

set_option maxHeartbeats 1000000 in
private theorem envelopeC {z : ℕ} (hz : z ∈ envelope) (hw : z + c ∈ envelope) :
    z ∈ X := by
  obtain ⟨x, hx, he⟩ := envelopeParts hz
  obtain ⟨y, hy, hf⟩ := envelopeParts hw
  have h₁ := geoX hx
  have h₂ := geoX hy
  unfold a b c at he hf
  have e : z = x := by omega
  exact e.symm ▸ hx

set_option maxHeartbeats 1000000 in
private theorem envelopeGap {z : ℕ} (hz : z ∈ envelope) (hw : z + 5242880 ∈ envelope) :
    ∃ x ∈ X, z = x + b := by
  obtain ⟨x, hx, he⟩ := envelopeParts hz
  obtain ⟨y, hy, hf⟩ := envelopeParts hw
  have h₁ := geoX hx
  have h₂ := geoX hy
  refine ⟨x, hx, ?_⟩
  unfold a b c at he hf
  unfold b
  omega

private theorem gapEq (x : ℕ) : x + b + 5242880 = x + a := by
  unfold a b
  omega

private theorem layerCardLe {P : Finset ℕ} (hp : P ⊆ X) : (layer P).card ≤ 645 := by
  have h₀ : K.card ≤ X.card + (shift X c).card := card_union_le _ _
  have h₁ : (shift X c).card ≤ X.card := card_image_le
  have h₂ : (shift (X \ P) a).card ≤ (X \ P).card := card_image_le
  have h₃ : (shift P b).card ≤ P.card := card_image_le
  have h₄ := card_union_le K (shift (X \ P) a)
  have h₅ : (layer P).card ≤ (K ∪ shift (X \ P) a).card + (shift P b).card :=
    card_union_le _ _
  have h₆ := card_sdiff_of_subset hp
  have h₇ := card_le_card hp
  have h₈ := Xcard
  omega

theorem layer_rec {Y : Finset ℕ} (hy : Y ⊆ envelope) (hn : Y.card = 645)
    (hc : R Y c = 215) (hs : R Y 5242880 = 0) : ∃ P ⊆ X, Y = layer P := by
  have hf : (Y.filter fun z => z + c ∈ Y) = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨hz, hw⟩ := mem_filter.mp hz
      exact envelopeC (hy hz) (hy hw)
    · change X.card ≤ R Y c
      rw [Xcard, hc]
  have hg : (Y.filter fun z => z + 5242880 ∈ Y) = ∅ := card_eq_zero.mp hs
  let P := (Y.filter fun z => z + c ∈ Y).filter fun x => x + b ∈ Y
  have hp : P ⊆ X := by
    unfold P
    rw [hf]
    exact filter_subset _ _
  refine ⟨P, hp, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    obtain ⟨x, hx, he⟩ := envelopeParts (hy hz)
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hx)))))
    · have hnp : x ∉ P := by
        intro hxp
        have hxb := (mem_filter.mp hxp).2
        have hw : x + b ∈ Y.filter (fun t => t + 5242880 ∈ Y) :=
          mem_filter.mpr ⟨hxb, by rw [gapEq]; exact hz⟩
        rw [hg] at hw
        exact notMem_empty _ hw
      exact mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, hnp⟩, rfl⟩))))
    · have hxp : x ∈ P := by
        unfold P
        rw [hf]
        exact mem_filter.mpr ⟨hx, hz⟩
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨x, hxp, rfl⟩))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inr (mem_image.mpr ⟨x, hx, rfl⟩))))))
  · rw [hn]
    exact layerCardLe hp

theorem layer_R {P : Finset ℕ} (hp : P ⊆ X) :
    R (layer P) c = 215 ∧ R (layer P) 5242880 = 0 := by
  have hk : K ⊆ layer P := fun _ h => mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))
  have hy := layer_sub hp
  constructor
  · have he : ((layer P).filter fun z => z + c ∈ layer P) = X := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz, hw⟩ := mem_filter.mp hz
        exact envelopeC (hy hz) (hy hw)
      · intro hz
        exact mem_filter.mpr ⟨hk (mem_union.mpr (Or.inl hz)),
          hk (mem_union.mpr (Or.inr (mem_image.mpr ⟨z, hz, rfl⟩)))⟩
    rw [R, he, Xcard]
  · unfold R
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz, hw⟩ := mem_filter.mp hz
    obtain ⟨x, hx, rfl⟩ := envelopeGap (hy hz) (hy hw)
    rw [gapEq] at hw
    have ha : x + a ∈ shift X a := mem_image.mpr ⟨x, hx, rfl⟩
    have hb : x + b ∈ shift X b := mem_image.mpr ⟨x, hx, rfl⟩
    have hxp : x ∈ P := by
      rcases mem_union.mp hz with hl | hr
      · rcases mem_union.mp hl with hk' | ha'
        · exact (Finset.disjoint_left.mp KdisB hk' hb).elim
        · obtain ⟨y, hy, he⟩ := mem_image.mp ha'
          exact (Finset.disjoint_left.mp AdisB
            (mem_image.mpr ⟨y, (mem_sdiff.mp hy).1, he⟩) hb).elim
      · obtain ⟨y, hy, he⟩ := mem_image.mp hr
        exact (Nat.add_right_cancel he) ▸ hy
    rcases mem_union.mp hw with hl | hr
    · rcases mem_union.mp hl with hk' | ha'
      · exact Finset.disjoint_left.mp KdisA hk' ha
      · obtain ⟨y, hy, he⟩ := mem_image.mp ha'
        exact (mem_sdiff.mp hy).2 ((Nat.add_right_cancel he).symm ▸ hxp)
    · obtain ⟨y, hy, he⟩ := mem_image.mp hr
      exact Finset.disjoint_left.mp AdisB ha (mem_image.mpr ⟨y, hp hy, he⟩)

end GW5
