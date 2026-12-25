import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

theorem Conjectures.Bsd.WavecStageaAndP11Glue : (Conjectures.Bsd.LowerWaveCV1.StageAFaithfulAndP11Glue) := by
  intro _ _ _ _ _ _ h7
  obtain ⟨s⟩ := h7.2.2.2 ℤ Empty
  have hempty : (Set.univ : Set Empty) = ∅ := by
    ext x
    exact x.elim
  have hu : s.event Set.univ = Set.univ := s.event_univ
  have hc : s.event ∅ = (s.event Set.univ)ᶜ := by
    have h := s.event_compl Set.univ
    rw [Set.compl_univ] at h
    exact h
  have huniv : (Set.univ : Set ℤ) = (Set.univ : Set ℤ)ᶜ := by
    calc (Set.univ : Set ℤ)
        = s.event Set.univ := hu.symm
      _ = s.event ∅ := by rw [hempty]
      _ = (s.event Set.univ)ᶜ := hc
      _ = (Set.univ : Set ℤ)ᶜ := by rw [hu]
  have hmem : (0 : ℤ) ∈ (Set.univ : Set ℤ) := Set.mem_univ 0
  rw [huniv] at hmem
  simpa using hmem