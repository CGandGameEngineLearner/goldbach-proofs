import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1



theorem Conjectures.Bsd.WavebMixReachesMinimalEssential : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} (M : Conjectures.Bsd.MegaC14C15.Mix T W a) {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q P : Conjectures.Bsd.SeedEcTower.HMat ℕ} {s : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr}, M.Reaches b Q P s → ∃ t : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr, t ⊆ s ∧ M.Reaches b Q P t ∧ (∀ u : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr, u ⊆ t → M.Reaches b Q P u → u = t) ∧ (∀ f ∈ t, ∃ U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ (M.H b Q).full ∧ U ≠ ⊥ ∧ (∀ g ∈ t, g ≠ f → U ≤ g.ker) ∧ ¬ U ≤ f.ker)) := by
  intro T W a M b Q P s h
  classical
  let good := s.powerset.filter (M.Reaches b Q P)
  have ok : s ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), h⟩
  obtain ⟨t, ht, best⟩ := Finset.exists_min_image good Finset.card ⟨s,ok⟩
  obtain ⟨sub, reach⟩ := Finset.mem_filter.mp ht
  have ts := Finset.mem_powerset.mp sub
  have minimal : ∀ u ⊆ t, M.Reaches b Q P u → u = t := by
    intro u ut hu
    exact Finset.eq_of_subset_of_card_le ut
      (best u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ut.trans ts), hu⟩))
  refine ⟨t, ts, reach, minimal, ?_⟩
  intro f hf
  by_contra! bad
  have et : t.erase f = t := by
    have et := Finset.erase_subset f t
    refine minimal _ et ⟨fun h => reach.typed (et h), fun h => reach.integral (et h),
      fun h => reach.map_ker (et h), ?_⟩
    intro U le ker
    by_contra hn
    have k : ∀ g ∈ t, g ≠ f → U ≤ g.ker :=
      fun g hg ne => ker g (Finset.mem_erase.mpr ⟨ne,hg⟩)
    apply hn
    apply reach.joint le
    intro g hg
    by_cases eq : g = f
    · subst g
      exact bad U le hn k
    · exact k g hg eq
  exact Finset.notMem_erase f t (et.symm ▸ hf : f ∈ t.erase f)
