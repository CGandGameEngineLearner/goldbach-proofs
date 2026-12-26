import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixFrameIncidenceEnergy :
    (∀ {a : ℕ} (b : Conjectures.Bsd.MegaC14C15.Mix.Frame a) (Q : Conjectures.Bsd.SeedEcTower.HMat ℕ) (s : Finset ℕ) (p q : Conjectures.Bsd.MegaC14C15.Mix.Post a) (i : ℕ) (l : Conjectures.Bsd.MegaC14C15.Mix.Lane a) {ι : Type} [Fintype ι] (posts : ι → Conjectures.Bsd.MegaC14C15.Mix.Post a) (cc : ι → ℚ) (w : ℚ), Conjectures.Bsd.MegaC14C15.Mix.Frame.incidence (⊥ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = 0 ∧ Conjectures.Bsd.MegaC14C15.Mix.Frame.gram (⊥ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = 0 ∧ Conjectures.Bsd.MegaC14C15.Mix.Frame.energy (⊥ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) Q = 0 ∧ Conjectures.Bsd.MegaC14C15.Mix.Frame.energy b Q = Conjectures.Bsd.MegaC14C15.hmatInner (Conjectures.Bsd.MegaC14C15.hmatElimOn Q b.mark) (Conjectures.Bsd.MegaC14C15.Mix.Frame.gram b) ∧ Conjectures.Bsd.MegaC14C15.Mix.Frame.gram b = (Conjectures.Bsd.MegaC14C15.Mix.Frame.incidence b).cov ∧ Conjectures.Bsd.MegaC14C15.Mix.Frame.incidence b = ∑ m ∈ b.slots, ∑ j : Fin 4, Conjectures.Bsd.SeedEcTower.QMat.single (Conjectures.Bsd.MegaC14C15.Mix.mu m j) (m.1, j) 1 ∧ Conjectures.Bsd.MegaC14C15.Mix.Frame.incidence (Conjectures.Bsd.MegaC14C15.Mix.Frame.unary i l) = ∑ j : Fin 4, Conjectures.Bsd.SeedEcTower.QMat.single (Conjectures.Bsd.MegaC14C15.Mix.mu l j) (l.1, j) 1 ∧ Conjectures.Bsd.MegaC14C15.hmatElimOn Q s = Conjectures.Bsd.MegaC14C15.hmatSchur (Q.restr s) (Conjectures.Bsd.SeedEcTower.QMat.select (Subtype.val : s → ℕ) * Q.mat) Q ∧ Conjectures.Bsd.MegaC14C15.Mix.Post.sq p = (Conjectures.Bsd.SeedEcTower.QMat.unitRow p.z).sq ∧ Conjectures.Bsd.MegaC14C15.Mix.Post.ray p 0 = Conjectures.Bsd.MegaC14C15.Mix.Post.sq p ∧ Conjectures.Bsd.MegaC14C15.Mix.Post.ray p 1 = (Conjectures.Bsd.SeedEcTower.QMat.unitRow p.z - Conjectures.Bsd.SeedEcTower.QMat.unitRow p.u).sq ∧ Conjectures.Bsd.MegaC14C15.Mix.Post.diff p p = 0 ∧ Conjectures.Bsd.MegaC14C15.Mix.Post.diff p q = -Conjectures.Bsd.MegaC14C15.Mix.Post.diff q p ∧ (Conjectures.Bsd.MegaC14C15.Mix.Post.fr p).mark = {p.z} ∧ (Conjectures.Bsd.MegaC14C15.Mix.Post.fr p).slots = {p.lane} ∧ (Conjectures.Bsd.MegaC14C15.Mix.Post.fr p).aux = Conjectures.Bsd.MegaC14C15.Mix.muSupp {p.lane} ∧ Conjectures.Bsd.MegaC14C15.Mix.rays posts cc w = ∑ n, w • Conjectures.Bsd.MegaC14C15.Mix.Post.ray (posts n) (cc n) ∧ (∀ {κ μ : Type} [Finite κ] (A : Conjectures.Bsd.SeedEcTower.HMat κ) (A0 : Conjectures.Bsd.SeedEcTower.HMat ℕ) (X Y : Conjectures.Bsd.SeedEcTower.QMat κ μ) (v v' : Conjectures.Bsd.SeedEcTower.QMat μ Unit) (r : ℝ) (t : Finset ℕ), (Conjectures.Bsd.MegaC14C15.hmatPD A0 t ↔ A0.Width t ∧ A0.PosDefOn t) ∧ (A0 ∈ Conjectures.Bsd.MegaC14C15.PenExt.pdDom t ↔ Conjectures.Bsd.MegaC14C15.hmatPD A0 t) ∧ Conjectures.Bsd.MegaC14C15.qmatColMap X v = X * v ∧ Conjectures.Bsd.MegaC14C15.qmatColMap X (v + v') = Conjectures.Bsd.MegaC14C15.qmatColMap X v + Conjectures.Bsd.MegaC14C15.qmatColMap X v' ∧ Conjectures.Bsd.MegaC14C15.qmatColMap X (r • v) = r • Conjectures.Bsd.MegaC14C15.qmatColMap X v ∧ Conjectures.Bsd.MegaC14C15.qmatColMap (0 : Conjectures.Bsd.SeedEcTower.QMat κ μ) v = 0 ∧ 0 ≤ Conjectures.Bsd.MegaC14C15.hmatDet A ∧ (Conjectures.Bsd.MegaC14C15.hmatDet A) ^ 4 = |LinearMap.det (Conjectures.Bsd.MegaC14C15.qmatColMap A.mat : Conjectures.Bsd.SeedEcTower.QMat κ Unit →ₗ[ℝ] Conjectures.Bsd.SeedEcTower.QMat κ Unit)|)) := by
  intro a b Q s p q i l ι _ posts cc w
  have hinner_zero : ∀ X : Conjectures.Bsd.SeedEcTower.HMat ℕ,
      hmatInner X 0 = 0 := by
    intro X
    simp [hmatInner]
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl,
    rfl, rfl, ?_⟩
  · simp [Mix.Frame.incidence, show (⊥ : Mix.Frame a).slots = ∅ from rfl]
  · have hinc : Mix.Frame.incidence (⊥ : Mix.Frame a) = 0 := by
      simp [Mix.Frame.incidence, show (⊥ : Mix.Frame a).slots = ∅ from rfl]
    rw [Mix.Frame.gram, hinc]
    apply Conjectures.Bsd.SeedEcTower.HMat.ext
    show (0 : Conjectures.Bsd.SeedEcTower.QMat ℕ (Fin a × Fin 4)).cov.mat = 0
    simp [Conjectures.Bsd.SeedEcTower.QMat.cov]
  · rw [Mix.Frame.energy]
    have hgram : Mix.Frame.gram (⊥ : Mix.Frame a) = 0 := by
      have hinc : Mix.Frame.incidence (⊥ : Mix.Frame a) = 0 := by
        simp [Mix.Frame.incidence, show (⊥ : Mix.Frame a).slots = ∅ from rfl]
      rw [Mix.Frame.gram, hinc]
      apply Conjectures.Bsd.SeedEcTower.HMat.ext
      show (0 : Conjectures.Bsd.SeedEcTower.QMat ℕ (Fin a × Fin 4)).cov.mat = 0
      simp [Conjectures.Bsd.SeedEcTower.QMat.cov]
    rw [hgram]
    exact hinner_zero _
  · simp [Mix.Frame.incidence, Mix.Frame.unary]
  · simp [Mix.Post.ray, Mix.Post.sq]
  · simp [Mix.Post.ray]
  · simp [Mix.Post.diff]
  · simp [Mix.Post.diff]
  · intro κ μ _ A A0 X Y v v' r t
    refine ⟨Iff.rfl, Iff.rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact (qmatColMap X).map_add v v'
    · exact (qmatColMap X).map_smul r v
    · show (0 : Conjectures.Bsd.SeedEcTower.QMat κ μ) * v = 0
      apply Conjectures.Bsd.SeedEcTower.QMat.ext
      intro x y
      simp [Conjectures.Bsd.SeedEcTower.QMat.mul_apply]
    · unfold hmatDet
      positivity
    · unfold hmatDet
      rw [show (Real.sqrt (Real.sqrt
          |LinearMap.det (qmatColMap A.mat :
            Conjectures.Bsd.SeedEcTower.QMat κ Unit →ₗ[ℝ]
              Conjectures.Bsd.SeedEcTower.QMat κ Unit)|)) ^ 4
          = (Real.sqrt (Real.sqrt
            |LinearMap.det (qmatColMap A.mat :
              Conjectures.Bsd.SeedEcTower.QMat κ Unit →ₗ[ℝ]
                Conjectures.Bsd.SeedEcTower.QMat κ Unit)|) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (abs_nonneg _)]
