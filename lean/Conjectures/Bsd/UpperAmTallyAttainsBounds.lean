import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1

open Conjectures.Bsd.UpperAirMidV1.FlagsRichTally

theorem Conjectures.Bsd.UpperAmTallyAttainsBounds :
    Conjectures.Bsd.UpperAirMidV1.FlagsRichTally.AmTallyAttainsBounds := by
  classical
  intro K _ _ _ ι L Q hA p f g hQ hf hg
  have hbound : ∀ (u v : ι → K), L.Valid u → L.Valid v →
      ((L.mass = 0 ∧ L.S u - L.S v = 0) ∨
        (0 < L.mass ∧ ∃ i, p i ∧ L.S u - L.S v ≤ L.mass * (u i - v i))) := by
    intro u v hu hv
    have hvalid : L.Valid (u - v) := L.valid_sub hu hv
    have hsub : L.S (u - v) = L.S u - L.S v := L.sub_eq hu hv
    have h := hA.bound (p := p) (f := u - v) hQ hvalid
    simpa [hsub, Pi.sub_apply] using h
  have hmono : ∀ (u v : ι → K), L.Valid u → L.Valid v →
      (∀ i, p i → u i ≤ v i) → L.S u ≤ L.S v := by
    intro u v hu hv H
    rcases hbound u v hu hv with ⟨hm0, hs⟩ | ⟨hm, i, hpi, hle⟩
    · linarith
    · have hui : u i - v i ≤ 0 := by linarith [H i hpi]
      have := mul_nonpos_of_nonneg_of_nonpos hm.le hui
      linarith
  refine ⟨hbound f g hf hg, ?_, ?_, ?_, ?_⟩
  · intro Hle
    exact hmono f g hf hg Hle
  · intro Heq
    have Hle : ∀ i, p i → f i ≤ g i := fun i hi => by rw [Heq i hi]
    have Hge : ∀ i, p i → g i ≤ f i := fun i hi => by rw [Heq i hi]
    exact le_antisymm (hmono f g hf hg Hle) (hmono g f hg hf Hge)
  · intro hmass Hlt
    rcases hbound f g hf hg with ⟨hm0, hs⟩ | ⟨hm, i, hpi, hle⟩
    · linarith
    · have hfi : f i - g i < 0 := by linarith [Hlt i hpi]
      have hmul : L.mass * (f i - g i) < 0 := mul_neg_of_pos_of_neg hm hfi
      have hlt0 : L.S f - L.S g < 0 := lt_of_le_of_lt hle hmul
      linarith
  · intro C ε hC hε hmassC Hε
    rcases hbound f g hf hg with ⟨hm0, hs⟩ | ⟨hm, i, hpi, hle⟩
    · have hCE : 0 ≤ C * ε := mul_nonneg hC hε
      linarith
    · have hle1 : f i - g i ≤ ε := by linarith [Hε i hpi]
      have h1 : L.mass * (f i - g i) ≤ L.mass * ε := mul_le_mul_of_nonneg_left hle1 hm.le
      have h2 : L.mass * ε ≤ C * ε := mul_le_mul_of_nonneg_right hmassC hε
      have h3 : L.S f - L.S g ≤ C * ε := le_trans hle (le_trans h1 h2)
      linarith
