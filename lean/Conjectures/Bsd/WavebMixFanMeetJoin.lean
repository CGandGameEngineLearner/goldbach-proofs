import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixFanMeetJoin :
    (∀ {L : Type} [CompleteLattice L] {ι Λ : Type} (lo hi x y u : L) (s : Finset ι) (f : ι → L) (P : Λ → ℝ → L) (t : Finset Λ) (d : Λ → ℝ), Conjectures.Bsd.MegaC14C15.Fan.fmeetOf hi s f ≤ hi ∧ (∀ i ∈ s, Conjectures.Bsd.MegaC14C15.Fan.fmeetOf hi s f ≤ f i) ∧ (x ≤ hi → (∀ i ∈ s, x ≤ f i) → x ≤ Conjectures.Bsd.MegaC14C15.Fan.fmeetOf hi s f) ∧ lo ≤ Conjectures.Bsd.MegaC14C15.Fan.fjoinOf lo s f ∧ (∀ i ∈ s, f i ≤ Conjectures.Bsd.MegaC14C15.Fan.fjoinOf lo s f) ∧ (lo ≤ x → (∀ i ∈ s, f i ≤ x) → Conjectures.Bsd.MegaC14C15.Fan.fjoinOf lo s f ≤ x) ∧ Conjectures.Bsd.MegaC14C15.Fan.packetMeet hi P t d = Conjectures.Bsd.MegaC14C15.Fan.fmeetOf hi t (fun g => P g (d g)) ∧ Conjectures.Bsd.MegaC14C15.Fan.fmeetOf hi ∅ f = hi ∧ Conjectures.Bsd.MegaC14C15.Fan.fjoinOf lo ∅ f = lo ∧ (Conjectures.Bsd.MegaC14C15.IsComplOn lo hi x y → Conjectures.Bsd.MegaC14C15.IsComplOn lo hi y x) ∧ (Conjectures.Bsd.MegaC14C15.SplitsAt x y u → x ⊓ y ≤ u ∧ u ≤ x ⊔ y ∧ (u ⊓ x) ⊔ (u ⊓ y) = u)) := by
  intro L _ ι Λ lo hi x y u s f P t d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact sInf_le (Set.mem_insert hi _)
  · intro i hi
    apply sInf_le
    exact Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩
  · intro hx hf
    apply le_sInf
    rintro z (rfl | ⟨i, hi, rfl⟩)
    · exact hx
    · exact hf i hi
  · exact le_sSup (Set.mem_insert lo _)
  · intro i hi
    apply le_sSup
    exact Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩
  · intro hx hf
    apply sSup_le
    rintro z (rfl | ⟨i, hi, rfl⟩)
    · exact hx
    · exact hf i hi
  · simp [Fan.fmeetOf]
  · simp [Fan.fjoinOf]
  · intro h
    exact ⟨by rw [inf_comm]; exact h.inf, by rw [sup_comm]; exact h.sup⟩
  · intro h
    exact ⟨h.lower, h.upper, h.sup⟩
