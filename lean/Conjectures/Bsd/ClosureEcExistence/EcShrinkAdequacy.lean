import Conjectures.Bsd.ClosureEcExistence.EcHamelSeedShrink
import Conjectures.Bsd.ClosureEcExistence.EcHamelSigma
import Conjectures.Bsd.ClosureEcExistence.EcAdequateGridRoots

-- Transfer the finite seed and field membership without changing the field.
noncomputable section

namespace Conjectures.Bsd.SeedEc.Transfer

abbrev OldBase := OAI.NumberTheory.RankCircuits.EC.Base

abbrev shrink (S : AddSubgroup Pt) (M : ℕ) : AddSubgroup Pt :=
  S.map (nsmulAddMonoidHom M)

abbrev shrunkLevel (S : AddSubgroup Pt) (M n : ℕ) : AddSubgroup Pt :=
  (shrink S M).comap (nsmulAddMonoidHom n)

lemma shrink_le (S : AddSubgroup Pt) (M : ℕ) : shrink S M ≤ S := by
  rintro _ ⟨P,hP,rfl⟩
  exact nsmul_mem hP M

lemma shrink_level_le (B : OldBase) (M n : ℕ) :
    shrunkLevel B.seed M n ≤ B.level n := by
  intro P hP
  change n • P ∈ shrink B.seed M at hP
  change n • P ∈ B.seed
  exact shrink_le B.seed M hP

lemma shrink_dense (B : OldBase) {M : ℕ} (hM : 0 < M)
    (v : EuclideanSpace ℝ (Fin B.r)) :
    ∃ P ∈ shrink B.seed M, dist (B.vec P) v ≤ ((M*B.C:ℕ):ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨P,hP,hD⟩ := B.dense ((M:ℝ)⁻¹ • v)
  refine ⟨M • P,⟨P,hP,rfl⟩,?_⟩
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  calc
    dist ((M:ℝ) • B.vec P) v =
        dist ((M:ℝ) • B.vec P) ((M:ℝ) • ((M:ℝ)⁻¹ • v)) :=
      congrArg (dist ((M:ℝ) • B.vec P)) (smul_inv_smul₀ hm.ne' v).symm
    _ = ‖(M:ℝ)‖ * dist (B.vec P) ((M:ℝ)⁻¹ • v) := dist_smul₀ _ _ _
    _ ≤ (M:ℝ) * (B.C:ℝ) := by
      rw [Real.norm_eq_abs,abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left hD hm.le
    _ = _ := by rw [Nat.cast_mul]

lemma shrunk_bars {S : AddSubgroup Pt} {M n : ℕ}
    (ho : ∀ z : Z, pr z ∈ S → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink S M → pr (bar z) = 0)
    {z : Z} (hz : pr z ∈ shrunkLevel S M n) :
    pr (n • bar z) = 0 ∧ pr (n • oldBar z) = 0 := by
  have hz' : pr (n • z) ∈ shrink S M := by
    rw [map_nsmul]
    exact hz
  have h₁ := hn (n • z) hz'
  have h₂ := ho (n • z) (shrink_le S M hz')
  simpa only [map_nsmul] using And.intro h₁ h₂

lemma sigma_mem_shrink {B : OldBase} {k M : ℕ} {S : Subfield ℂ}
    (A : OAI.NumberTheory.RankCircuits.EC.Adequate B k S)
    (ho : ∀ z : Z, pr z ∈ B.seed → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink B.seed M → pr (bar z) = 0)
    (z : Z) (hz : pr z ∈ shrunkLevel B.seed M
      (OAI.NumberTheory.RankCircuits.EC.fullLevel B k)) :
    (theta B.T).sigma z ∈ S := by
  have H := shrunk_bars ho hn hz
  have hc := OAI.NumberTheory.RankCircuits.EC.adequate_grid_roots A
    (sigma_correction_pow H.1 H.2)
  rw [sigma_transfer]
  exact S.mul_mem (A.sigma z (shrink_level_le B M _ hz)) hc

lemma phase_mem_shrink {B : OldBase} {k M : ℕ} {S : Subfield ℂ}
    (A : OAI.NumberTheory.RankCircuits.EC.Adequate B k S)
    (hn : ∀ z : Z, pr z ∈ shrink B.seed M → pr (bar z) = 0)
    (z w : Z)
    (hz : pr z ∈ shrunkLevel B.seed M (OAI.NumberTheory.RankCircuits.EC.fullLevel B k))
    (hw : pr w ∈ shrunkLevel B.seed M (OAI.NumberTheory.RankCircuits.EC.fullLevel B k)) :
    phase z w ∈ S := by
  let n := OAI.NumberTheory.RankCircuits.EC.fullLevel B k
  have b (u : Z) (hu : pr u ∈ shrunkLevel B.seed M n) : pr (n • bar u) = 0 := by
    have h : pr (n • u) ∈ shrink B.seed M := by
      rw [map_nsmul]
      exact hu
    simpa only [map_nsmul] using hn (n • u) h
  change turn (Z.area (bar z) (bar w)) ∈ S
  exact OAI.NumberTheory.RankCircuits.EC.adequate_grid_roots A
    (turn_area_power (b z hz) (b w hw))

lemma shrink_degree {B : OldBase} {k M : ℕ} {S : Subfield ℂ}
    (A : OAI.NumberTheory.RankCircuits.EC.Adequate B k S) (hM : 0 < M) :
    Module.finrank ℚ S ∣ (M*B.C)*B.ℓ^(k*(M*B.C)) := by
  have hC : B.C ≤ M*B.C := Nat.le_mul_of_pos_left _ hM
  exact A.degree.trans (mul_dvd_mul (dvd_mul_left B.C M)
    (pow_dvd_pow _ (Nat.mul_le_mul_left k hC)))

theorem exists_shrunk_transfer {B : OldBase} {ι : Type} [Finite ι] (gen : ι → Z)
    (hgen : AddSubgroup.closure (Set.range gen) = B.seed.comap pr)
    (ho : ∀ z : Z, pr z ∈ B.seed → pr (oldBar z) = 0) :
    ∃ M : ℕ, 0 < M ∧
      (∀ v : EuclideanSpace ℝ (Fin B.r),
        ∃ P ∈ shrink B.seed M, dist (B.vec P) v ≤ ((M*B.C:ℕ):ℝ)) ∧
      (∀ (k : ℕ) (S : Subfield ℂ),
        OAI.NumberTheory.RankCircuits.EC.Adequate B k S →
          (∀ z : Z, pr z ∈ shrunkLevel B.seed M (OAI.NumberTheory.RankCircuits.EC.fullLevel B k) →
            (theta B.T).sigma z ∈ S) ∧
          (∀ z w : Z,
            pr z ∈ shrunkLevel B.seed M (OAI.NumberTheory.RankCircuits.EC.fullLevel B k) →
            pr w ∈ shrunkLevel B.seed M (OAI.NumberTheory.RankCircuits.EC.fullLevel B k) →
            phase z w ∈ S)) := by
  obtain ⟨M,hM,hn⟩ := shrink_bar_ok gen hgen
  refine ⟨M,hM,shrink_dense B hM,?_⟩
  intro k S A
  exact ⟨sigma_mem_shrink A ho hn,phase_mem_shrink A hn⟩

end Conjectures.Bsd.SeedEc.Transfer
