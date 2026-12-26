import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixQintCoeffColorsDom :
    (∀ {ι κ a : ℕ} (n : ℤ) (x : Quaternion ℝ) (gauss : Prop) (A : Conjectures.Bsd.SeedEcTower.QMat (Fin ι) (Fin κ)) (cc : Fin ι → Conjectures.Bsd.SeedEcTower.Color) (dd : Fin κ → Conjectures.Bsd.SeedEcTower.Color) (b : Conjectures.Bsd.MegaC14C15.Mix.Frame a) (m u u' : Finset ℕ) (tail W : Conjectures.Bsd.SeedEcTower.HMat ℕ) (r : ℝ), ((n : Quaternion ℝ) ∈ Conjectures.Bsd.MegaC14C15.qInt) ∧ (x ∈ Conjectures.Bsd.MegaC14C15.qInt ↔ ∃ k : ℤ, (k : Quaternion ℝ) = x) ∧ Conjectures.Bsd.MegaC14C15.qInt ≤ Conjectures.Bsd.MegaC14C15.qIntI ∧ ((⟨0, 1, 0, 0⟩ : Quaternion ℝ) ∈ Conjectures.Bsd.MegaC14C15.qIntI) ∧ ((⟨0, 1, 0, 0⟩ : Quaternion ℝ) ∉ Conjectures.Bsd.MegaC14C15.qInt) ∧ Conjectures.Bsd.MegaC14C15.intCoeff gauss Conjectures.Bsd.SeedEcTower.Color.E = Conjectures.Bsd.MegaC14C15.qInt ∧ (gauss → Conjectures.Bsd.MegaC14C15.intCoeff gauss Conjectures.Bsd.SeedEcTower.Color.M = Conjectures.Bsd.MegaC14C15.qIntI) ∧ (¬ gauss → Conjectures.Bsd.MegaC14C15.intCoeff gauss Conjectures.Bsd.SeedEcTower.Color.M = Conjectures.Bsd.MegaC14C15.qInt) ∧ Conjectures.Bsd.MegaC14C15.QMatIntegral 0 gauss cc dd ∧ (Conjectures.Bsd.MegaC14C15.QMatIntegral A gauss cc dd → ∀ i j, A i j ∈ Conjectures.Bsd.MegaC14C15.intCoeff gauss (cc i)) ∧ (Conjectures.Bsd.MegaC14C15.QMatIntegral A gauss cc dd → ∀ i j, A i j ≠ 0 → cc i = dd j) ∧ (r ∈ Conjectures.Bsd.MegaC14C15.Mix.Frame.colors b ↔ ∃ k ∈ Conjectures.Bsd.MegaC14C15.Mix.Frame.axes b, (k : ℝ) = r) ∧ (W ∈ Conjectures.Bsd.MegaC14C15.Mix.Frame.dom b ↔ W.Width (Conjectures.Bsd.MegaC14C15.Mix.Frame.mark b ∪ Conjectures.Bsd.MegaC14C15.Mix.Frame.aux b) ∧ W.PosDefOn (Conjectures.Bsd.MegaC14C15.Mix.Frame.mark b)) ∧ (W ∈ Conjectures.Bsd.MegaC14C15.mixedDom m u tail ↔ W.Width (m ∪ u) ∧ (W - tail).PosDefOn m) ∧ (u ⊆ u' → Conjectures.Bsd.MegaC14C15.mixedDom m u tail ⊆ Conjectures.Bsd.MegaC14C15.mixedDom m u' tail)) := by
  classical
  intro ι κ a n x gauss A cc dd b m u u' tail W r
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨n, rfl⟩
  · constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, rfl⟩
  · intro y hy
    obtain ⟨k, rfl⟩ := hy
    exact intCast_mem _ k
  · exact Subring.subset_closure (Set.mem_singleton _)
  · rintro ⟨k, hk⟩
    have h := congrArg (fun q : Quaternion ℝ => q.imI) hk
    simp at h
  · intro h
    unfold intCoeff
    rw [if_pos h]
  · intro h
    unfold intCoeff
    rw [if_neg h]
  · constructor
    · intro i j hij
      simp at hij
    · intro i j
      show (0 : Conjectures.Bsd.SeedEcTower.QMat (Fin ι) (Fin κ)) i j
          ∈ intCoeff gauss (cc i)
      simp
  · intro h i j
    exact h.mem i j
  · intro h i j hij
    exact h.color hij
  · constructor
    · intro hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl⟩
  · constructor
    · intro hW
      obtain ⟨hwidth, hpd⟩ := hW
      refine ⟨hwidth, ?_⟩
      simpa using hpd
    · rintro ⟨hwidth, hpd⟩
      refine ⟨hwidth, ?_⟩
      simpa using hpd
  · exact Iff.rfl
  · intro hu W hW
    obtain ⟨hwidth, hpd⟩ := hW
    refine ⟨?_, hpd⟩
    exact ⟨hwidth.allowed,
      hwidth.on.mono (Finset.union_subset_union (Finset.Subset.refl m) hu)⟩
