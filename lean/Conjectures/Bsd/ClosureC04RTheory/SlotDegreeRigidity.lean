import Conjectures.Bsd.ClosureC04RTheory.Compat
/-!
Source: openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/BSD/RADCOM/C04/Exact/Proof/Degree.lean,
blob dc4100f9babfa2b4d2fa4e6db10f99ebfcd09b59, lines 33--49,
Sheet.Table.sd_of_kd (Apache-2.0).
Here the degree proportionality is proved solely from the accepted interfaces.
-/

open Filter
open scoped Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04

theorem Conjectures.Bsd.C04RTheoryImpl_SlotDegreeRigidity : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here]
    {P : Conjectures.Bsd.SeedC04.GoodSet} [W.KD P]
    [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] {F G : W.C.RF},
    F.IsRF P → G.IsRF P →
    ∀ i : Conjectures.Bsd.SeedC04.SlotV,
      W.d (F.obj i) * G.ρ = W.d (G.obj i) * F.ρ) := by
  intro W _ P _ _ F G hf hg i
  cases i with
  | tape w =>
    change W.d (F.T w) * G.ρ = W.d (G.T w) * F.ρ
    rw [Coh.Neutral.eq (hf.tape.neutral w), Coh.Neutral.eq (hg.tape.neutral w)]
    simp
  | slot B u =>
    change W.d (F.S B u) * G.ρ = W.d (G.S B u) * F.ρ
    let d (v : ℝ) : ℝ := W.d (F.S B v) * G.ρ - W.d (G.S B v) * F.ρ
    have hconst (v : ℝ) : d v = d u := by
      have hF := Conjectures.Bsd.C04RTheoryCompat.degree_slope_of hf.toWeakRF.toSharpRF B u v
      have hG := Conjectures.Bsd.C04RTheoryCompat.degree_slope_of hg.toWeakRF.toSharpRF B u v
      dsimp [d]
      linear_combination G.ρ * hF - F.ρ * hG
    have hdefect (v : ℝ) : d v = F.defect B v * G.ρ - G.defect B v * F.ρ := by
      have h := Coh.deg_evalKer_prop hf.toWeakRF hg.toWeakRF B v
      dsimp [d, Table.defect]
      linear_combination -h
    have ht : Tendsto (fun v => F.defect B v * G.ρ - G.defect B v * F.ρ)
        atTop (𝓝 0) := by
      simpa using ((hf.full B).mul_const G.ρ).sub ((hg.full B).mul_const F.ρ)
    have hlim : Tendsto (fun _ : ℝ => d u) atTop (𝓝 0) := by
      have he : (fun v => F.defect B v * G.ρ - G.defect B v * F.ρ) =
          (fun _ : ℝ => d u) := funext fun v => (hdefect v).symm.trans (hconst v)
      rwa [he] at ht
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

