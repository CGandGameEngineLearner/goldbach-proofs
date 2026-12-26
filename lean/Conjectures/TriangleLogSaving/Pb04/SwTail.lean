import Conjectures.TriangleLogSaving.Pb04.SwBase

namespace F.Switch
open Finset Cup Cup.PB06

def common : Finset ℕ := {43,441,443}
def retained (a : ℕ) := tag a ≠ 0 ∧ tag a ∉ common
instance (a : ℕ) : Decidable (retained a) := by unfold retained; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem avoid : ∀ a ∈ List.range 4777, (tr 0 a = false ∨ tr 3 a = false) ∧
    (tr 4 a = false ∨ tr 5 a = false) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem master_idle : ∀ i ∈ masterIx,
    (∀ k ∈ range 16, tr k i = false) ∧
    (tag i = 1 → i ∈ tailIds) ∧ (tag i ≠ 0 → tag i ≠ 1 → tag i ∈ common) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem thin {U : Finset ℕ} {i a : ℕ} (hj : i ∈ tailIds)
    (hsub : U ⊆ nz (pick (i,a))) (ho : one U) (hf : few U)
    (hn : ¬retained a) : U.card ≤ 5 := by
  have hA : (U.filter fun u => tag u = 1) ⊆ tailIds.erase i := by
    intro j h
    obtain ⟨hj',ht⟩ := mem_filter.mp h
    obtain ⟨hm,_⟩ := mem_filter.mp (hsub hj')
    rcases mem_insert.mp hm with he|he
    · change j = a at he
      subst j
      exact (hn ⟨by omega,by rw [ht]; decide⟩).elim
    obtain ⟨hd,he⟩ := mem_erase.mp he
    exact mem_erase.mpr ⟨hd,(master_idle _ he).2.1 ht⟩
  have h1 := card_le_card hA
  rw [card_erase_of_mem hj, show tailIds.card = 4 by decide] at h1
  let Y := U.filter fun u => ¬tag u = 1
  have hB : Y.image tag ⊆ common := by
    intro b hb
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hb
    obtain ⟨hs,ht⟩ := mem_filter.mp hj'
    obtain ⟨hm,hz⟩ := mem_filter.mp (hsub hs)
    rcases mem_insert.mp hm with he|he
    · change j = a at he
      subst j
      by_contra hh
      exact hn ⟨hz,hh⟩
    exact (master_idle j (mem_erase.mp he).2).2.2 hz ht
  have hi : Set.InjOn tag (↑Y : Set ℕ) := by
    intro j h k hk e
    exact ho _ (mem_filter.mp h).1 _ (mem_filter.mp hk).1 e (mem_filter.mp h).2
  have le : Y.card < 3 := by
    by_contra! h
    have eq := eq_of_subset_of_card_le hB (by rw [card_image_of_injOn hi]; exact h)
    have hh : common ⊆ U.image tag := by
      rw [← eq]
      exact image_mono tag (filter_subset _ _)
    exact hf ⟨hh (by decide),hh (by decide),hh (by decide)⟩
  have e := card_filter_add_card_filter_not (s := U) (fun u => tag u = 1)
  change _ + Y.card = U.card at e
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem relevant {H : Finset (Finset ℕ)} {z : Finset ℕ → ℕ}
    (h : admissible H) (hz : Encodes H z) {i a : ℕ}
    (hj : i ∈ tailIds) (he : H.image z = pick (i,a)) : retained a := by
  have rdy := prep h hz
  have ha : a < 4777 := rdy.1 a (by rw [he]; exact mem_insert_self _ _)
  obtain ⟨x,y⟩ := avoid a (List.mem_range.mpr ha)
  have jump : ∃ k < 4, tr k a = false := x.elim (fun hh => ⟨0,by decide,hh⟩)
    (fun hh => ⟨3,by decide,hh⟩)
  have next : ∃ l, 4 ≤ l ∧ l < 16 ∧ tr l a = false := y.elim (fun hh => ⟨4,by decide,by decide,hh⟩)
    (fun hh => ⟨5,by decide,by decide,hh⟩)
  obtain ⟨k,hk,hk'⟩ := jump
  obtain ⟨l,hl,hl',ht⟩ := next
  have idle (b : ℕ) (hb : b < 16) (hba : tr b a = false) : hits (H.image z) b = ∅ := by
    rw [he]
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hm,hw⟩ := mem_filter.mp hu
    rcases mem_insert.mp hm with hu|hu
    · change u = a at hu
      subst u
      exact Bool.false_ne_true (hba.symm.trans hw)
    exact Bool.false_ne_true (((master_idle u (mem_erase.mp hu).2).1 b (mem_range.mpr hb)).symm.trans hw)
  obtain ⟨n,t⟩ := (dim_data.2.1 k (List.mem_range.mpr hk)).2 l (good_er hl hl')
  have span := no_help reviewed hz h.2.2.2 hk (idle k (by omega) hk') hl hl' (idle l hl' ht)
  obtain ⟨U,hu,hb,ho,hf⟩ := representative t reviewed rdy span
  rw [n] at hb
  rw [he] at hu
  by_contra hh
  have hlim := thin hj hu ho hf hh
  omega

end F.Switch
