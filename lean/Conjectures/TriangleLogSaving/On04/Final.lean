import Conjectures.TriangleLogSaving.On04.Classify

namespace ON04
open OO02 OF04 OF05 Finset
open scoped Classical
noncomputable section

-- Each computed value determines the set of all active cuts with that value.
private def decodeClass (t : Bool) (k x : ℕ) : Family :=
  (((items t).filter fun e => decide (x = key t k e.2)).map
    fun e => pairSet e.1).toFinset

private lemma in_decode {t : Bool} {k x : ℕ} {e : Item} (he : e ∈ items t) :
    pairSet e.1 ∈ decodeClass t k x ↔ x = key t k e.2 := by
  simp only [decodeClass,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨f,⟨hf,hx⟩,heq⟩
    have h := OO02.inject hf he heq
    rw [← h]
    exact hx
  · exact fun hx => ⟨e,⟨he,hx⟩,rfl⟩

private lemma decode_eq {t : Bool} {k : ℕ} (hk : 1 ≤ k) {e : Item}
    (he : e ∈ items t) :
    cls t k (pairSet e.1) = decodeClass t k (key t k e.2) := by
  ext C
  rw [cls,mem_filter]
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨f,hf,rfl⟩ := included hc
    exact (in_decode hf).mpr ((equiv_key hk he hf).mp h)
  · intro h
    have hc : C ∈ V t := by
      simp only [decodeClass,List.mem_toFinset,List.mem_map,List.mem_filter] at h
      obtain ⟨f,⟨hf,_⟩,rfl⟩ := h
      exact item_mem hf
    obtain ⟨f,hf,rfl⟩ := included hc
    exact ⟨hc,(equiv_key hk he hf).mpr ((in_decode hf).mp h)⟩

theorem result (t : Bool) (k : ℕ) (hk : 1 ≤ k) :
    ((V t).image (cls t k)).card =
      (if t then (if k = 1 then 195 else if k = 2 then 202 else 203)
       else (if k = 1 then 198 else if k = 2 then 205 else 206)) := by
  let S := ((labels t).map (key t k)).toFinset
  have value (x : ℕ) : x ∈ S ↔ ∃ e ∈ items t, key t k e.2 = x := by
    simp only [S,labels,List.map_map,List.mem_toFinset,List.mem_map,Function.comp_apply]
  have hset : (V t).image (cls t k) = S.image (decodeClass t k) := by
    ext H
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨C,hc,rfl⟩
      obtain ⟨e,he,rfl⟩ := included hc
      exact ⟨key t k e.2,(value _).mpr ⟨e,he,rfl⟩,(decode_eq hk he).symm⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨e,he,rfl⟩ := (value x).mp hx
      exact ⟨_,item_mem he,decode_eq hk he⟩
  have hinj : Set.InjOn (decodeClass t k) S := by
    intro x hx y _ h
    obtain ⟨e,he,rfl⟩ := (value x).mp hx
    have hc : pairSet e.1 ∈ decodeClass t k y := by
      rw [← h]
      exact (in_decode he).mpr rfl
    exact ((in_decode he).mp hc).symm
  rw [hset,card_image_iff.mpr hinj]
  exact num_keys t k hk

end
end ON04
