import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part002
-- SPDX-License-Identifier: Apache-2.0

-- RawDraw
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the faithful base-change Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/
/- Adapted from ShaAvArenaV2MxTheory and ShaAvMxP281GlueMxTheory.
   Retain the finite transfer data before choosing a nonstandard model. -/
noncomputable section
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvMxBaseV1
theorem Conjectures.Bsd.finiteDrawBc (arch : ArchTorusKit) : FiniteDrawBc := by
  obtain ⟨hNNData, hNNTheory⟩ :=
    Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge.exists_nnTheory_p257
  let _ : Conjectures.Bsd.ShaAvApproxBaseV1.NNData := hNNData
  have _ : Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory := hNNTheory
  have hMetric : Conjectures.Bsd.ShaAvCoarseV1.SAV.MetricKit :=
    Conjectures.Bsd.ShaAvCoarseShiftLaw.MetricBuild.metricKit_uncond
  have hShift : Conjectures.Bsd.ShaAvCoarseV1.SAV.ShiftLaw :=
    Conjectures.Bsd.ShaAvCoarseShiftLaw
  have _ : Conjectures.Bsd.ShaAvCoarseV1.SAV.TorusKit :=
    Conjectures.Bsd.ShaAvTorusV1.torusKit_uncond
  have hSmooth : Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit :=
    Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge.smoothKit_p257
  have hDisc : Conjectures.Bsd.ShaAvApproxBaseV1.DiscKit :=
    Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge.discKit_p257
  have hPath : Conjectures.Bsd.ShaAvMxBaseV1.PathKit :=
    Conjectures.Bsd.ShaAvMxP281M1PathAdm.2
  have hEval : Conjectures.Bsd.ShaAvMxBaseV1.EvalKit :=
    Conjectures.Bsd.ShaAvMxV2P383Eval
  have _ : Conjectures.Bsd.ShaAvMxBaseV1.WordKit :=
    Conjectures.Bsd.ShaAvMxV2P383Word
  have _ : Conjectures.Bsd.ShaAvMxBaseV1.WordLocalKit :=
    Conjectures.Bsd.ShaAvMxV2P383WordLocal
  have _ : Conjectures.Bsd.ShaAvMxBaseV1.GridRIKit :=
    Conjectures.Bsd.ShaAvMxV2P383GridRi
  have hRI : Conjectures.Bsd.ShaAvMxBaseV1.RIKit :=
    Conjectures.Bsd.ShaAvMxV2P383Ri
  have hTransfers :
      ∀ [Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit],
        Conjectures.Bsd.ShaAvMxBaseV1.WalkKit ∧
        Conjectures.Bsd.ShaAvMxBaseV1.BridgeKit ∧
        Conjectures.Bsd.ShaAvMxBaseV1.LocalizationKit ∧
        ∀ (X : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV) [X.Algebraic] [X.Standard]
          [NeZero (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)]
          (F : Conjectures.Bsd.ShaAvCoarseV1.Amb) [NumberField F],
          X.Defined F →
          ∀ᶠ A in Conjectures.Bsd.ShaAvMxBaseV1.large X, F ≤ A.K →
            @Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Theory A.u A.K A.num A.gal A.arena := by
    intro hArch
    obtain ⟨hWalk, hBridge, hLoc⟩ := @Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc
      hNNData hNNTheory hMetric hShift hArch hPath hSmooth hDisc hEval
    have hReal := @Conjectures.Bsd.ShaAvMxP281M7RealizeCosts
      hNNData hNNTheory hArch hPath hWalk hBridge hLoc hRI
    exact ⟨hWalk, hBridge, hLoc, hReal⟩
  constructor
  intro X alg std dim F nf hF
  let : AddCommGroup X.pts := X.add
  have height_zero : X.height 0 = 0 := by
    have hc := MetricKit.exists_laws X
    let : Nonempty Slack := hc.nonempty
    have hs : ∀ w, ∃ wt, X.MetricLaws w (X.slack.toFun w) wt :=
      Classical.epsilon_spec hc
    have hw (w : World) : X.weight w 0 = 1 := by
      have laws : X.MetricLaws w (X.slack.toFun w) (X.weight w) :=
        Classical.epsilon_spec (hs w)
      exact laws.zero
    have hz : (fun w => Real.log (X.weight w 0)) = (0 : World → ℝ) := by
      funext w
      exact (congrArg Real.log (hw w)).trans Real.log_one
    rw [AV.height, hz, map_zero, neg_zero]
  obtain ⟨S, hS⟩ := (@hTransfers arch).2.2.2 X F hF
  refine ⟨S, hS.mono ?_⟩
  intro u hu A hAu hK hAvoid
  let := A.num
  let := A.gal
  have hx : 0 ≤ A.u.X := Nat.cast_nonneg A.u.r
  have hp : 0 ≤ A.u.P := pow_nonneg (Nat.cast_nonneg A.u.big.r : (0 : ℝ) ≤ _) 100
  have idle : ∀ M : Type, ∃ T : SwitchV A.arena M,
      T.z = fun _ _ => A.arena.zero.zero := by
    intro M
    refine ⟨{
      β := fun _ _ => 0
      β_bound := by
        intro i m
        rw [abs_zero]
        exact Int.natCast_nonneg _
      z := fun _ _ => A.arena.zero.zero
      z_off := fun _ _ _ => rfl
      valid := ?_
      light := ?_ }, rfl⟩
    · change A.Valid (fun _ _ => (0 : X.pts))
      refine ⟨fun _ _ => A.full 0 (smul_zero _), ?_, fun _ _ _ _ _ => Or.inl (fun _ _ => rfl)⟩
      intro i σ
      rw [height_zero]
      cases i with
      | none => exact pow_nonneg hx 22
      | some _ => exact div_nonneg zero_le_one (pow_nonneg hp 100000000)
    · intro s _
      simpa using (pow_nonneg hp Param.A)
  exact ⟨hu A hAu hAvoid hK,idle⟩
end
end
