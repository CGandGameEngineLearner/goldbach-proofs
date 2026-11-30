import New.Reduction.PhysicalArithmeticOriginAtlas

/-! # The ramified–unramified residual of the physical signed frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.Space New.MarkedFrame
open NumberField MvPowerSeries WildThetaDisc
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

private theorem rescale_subsetPairQuotient {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    {F : MvPowerSeries I ℂ_[p]} (one : constantCoeff F = 1) (a : I → ℂ_[p]) (S T : Finset I) :
    (subsetPairQuotient F S T).rescale a = subsetPairQuotient (F.rescale a) S T := by
  have faces (D : Finset I) : rescale a (face D F) = face D (rescale a F) := by
    simp only [face, rescale_rescale, mul_comm a]
  let H := face S F * face T F
  have hH : constantCoeff H = 1 := by simp [H, face, Raynaud.constantCoeff_rescale_mv, one]
  have hA : constantCoeff (H.rescale a) = 1 := (Raynaud.constantCoeff_rescale_mv _ _).trans hH
  have inv : rescale a (H.invOfUnit 1) = (rescale a H).invOfUnit 1 := by
    apply (isUnit_iff_constantCoeff.mpr (hA ▸ isUnit_one)).mul_left_cancel
    rw [← map_mul, mul_invOfUnit H 1 hH, map_one, mul_invOfUnit _ 1 hA]
  unfold subsetPairQuotient
  rw [map_mul, faces, inv, show H = _ from rfl, map_mul, faces, faces]

/-- The normalized one-copy frame at the signed origin is the selected theta series. -/
theorem physicalAuxiliaryFrame_readings (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
    let F := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
    constantCoeff B = 1 ∧ (rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ = F ∧
      B.map ιₚ = rename (fun j : P.Φ s ↦ (j, ())) F := by
  intro R B F
  have unit := congrArg PowerSeries.constantCoeff ((JointStageRealization.physicalFrame_reading P s).2 0)
  change PowerSeries.constantCoeff (alongLine 0 (R.model.U.map R.model.K.val.toRingHom)) = _ at unit
  rw [constantCoeff_alongLine, constantCoeff_taylorAtZero] at unit
  have one : constantCoeff B = 1 := by
    rw [show B = _ from rfl, constantCoeff_rename, unit]
    simpa only [Pi.zero_apply, mul_zero, Pi.zero_def] using (JointStageRealization.physicalFrame_reading P s).1
  have normalize : (rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ = F := by
    rw [one, inv_one, one_smul, show B = _ from rfl, rename_rename]
    change (rename id (R.model.U.map R.model.K.val.toRingHom)).map ιₚ = F
    rw [rename_id_apply, MvPowerSeries.map_map]
  exact ⟨one, normalize, by rw [show B = _ from rfl, ← rename_map, MvPowerSeries.map_map]⟩

/-- The physical signed frame splits into its two block restrictions and one residual.
The residual is integral for every local tuple up to the auxiliary radii. -/
theorem _root_.ERH.JointStageRealization.physicalAuxiliaryResidual
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let F := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
    let S := Finset.univ.filter fun j : P.Φ s ↦ ‖ιₚ (Φ j (P.rE s))‖ < 1
    let T := Finset.univ.filter fun j : P.Φ s ↦ ¬‖ιₚ (Φ j (P.rE s))‖ < 1
    let H := subsetPairQuotient F S T
    F = face S F * face T F * H ∧
      ∀ (t : P.Φ s → ℂ_[P.d]),
        (∀ j, ‖t j‖ ≤ (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s j : ℝ) / AuxPrimeMarked.denom P s))) →
          H.rescale t ∈ seriesToCp.range := by
  intro R F S T H
  let G := canonicalCMStage P s
  let i := canonicalCMStage_originIdx P s
  let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
  obtain ⟨r, hr⟩ := AuxPrimeMarked.exists_complex_scales P s
  obtain ⟨D, inside, read, _⟩ := JointStageRealization.physicalAuxiliarySignedDisk P s r (fun j ↦ (hr j).2)
  obtain ⟨_, _, _, _, _, embedding, _⟩ := physicalIntegralModel_globalProjectivePower P s
  let : HasProjEmbedding (G.principal.model G.parallelogram).group.hom := ⟨embedding⟩
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  obtain ⟨one, normalize, _⟩ := physicalAuxiliaryFrame_readings P s
  change constantCoeff B = 1 at one
  change (rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ = F at normalize
  have oneF : constantCoeff F = 1 := by
    rw [← normalize, one, inv_one, one_smul, constantCoeff_map, constantCoeff_rename, one, map_one]
  let a := fun j ↦ ιₚ (r j)
  have radial : IntegralCoeffs (subsetPairQuotient (F.rescale a) S T) := by
    apply And.left (b := F.rescale a = _)
    apply AuxPrimeRamified.integral_twoBlock_residual_of_cube_and_delta_adj P s
      ((Raynaud.constantCoeff_rescale_mv _ _).trans oneF)
      (JointStageRealization.physicalAuxiliaryFrameCube P s r (fun j ↦ (hr j).2))
    intro S₀ v hv T₀ e
    let row := P.placeRow s (AuxPrimeRamified.nonempty_ramRow P s).some.val
    have left (j) (hj : j ∈ S₀) : P.placeRow s j = row :=
      AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.mp hj).2
        (AuxPrimeRamified.nonempty_ramRow P s).some.property
    have right (j) (hj : j ∈ T₀) : P.placeRow s j = v := (Finset.mem_filter.mp hj).2
    have disjoint : Disjoint S₀ T₀ :=
      Finset.disjoint_left.mpr fun j h₁ h₂ ↦ hv ((right j h₂).symm.trans (left j h₁))
    let b := algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ
    have value (j : P.Φ s) : Φ j (b : P.E s) = (P.placeRow s j).embedding (P.δ : k) :=
      RingHom.congr_fun (P.placeRow_embedding s j).symm _
    have starValue (j : P.Φ s) : Φ j (star b : P.E s) = (P.placeRow s j).embedding (P.δ : k) := by
      rw [map_star_complex (Φ j), value]
      exact RingHom.congr_fun (InfinitePlace.isReal_iff.1 (IsTotallyReal.isReal _)) _
    have adj := G.chart.integral_blockAdjoint_on_auxOriginDisk G.cm_marked b (G.rosati P s b _ _)
      disjoint e (fun _ ↦ rfl) (fun _ ↦ rfl) (row.embedding (P.δ : k)) (v.embedding (P.δ : k))
      (fun j hj ↦ (value j).trans (congrArg (fun w : InfinitePlace k ↦ w.embedding (P.δ : k)) (left j hj)))
      (fun j hj ↦ (starValue j).trans (congrArg (fun w : InfinitePlace k ↦ w.embedding (P.δ : k)) (right j hj)))
      r B D i inside read
    change IntegralCoeffs (blockAdjointQuotient (blockPairMixed
      (((rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale a) e) _ _) at adj
    rwa [normalize] at adj
  constructor
  · have union : S ∪ T = Finset.univ := by
      ext j
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have full : face Finset.univ F = F := by
      simp only [face, Finset.mem_univ, ↓reduceIte]
      change rescale 1 F = F
      rw [rescale_one]; rfl
    have h1 : constantCoeff (face S F * face T F) = 1 := by
      simp [face, Raynaud.constantCoeff_rescale_mv, oneF]
    change F = _ * subsetPairQuotient F S T
    rw [subsetPairQuotient, union, full, mul_left_comm, mul_invOfUnit _ 1 h1, mul_one]
  · intro t ht
    rw [← rescale_subsetPairQuotient oneF] at radial
    refine Raynaud.mem_range_seriesToCp_iff.mpr fun d ↦ le_trans ?_ (radial d)
    simp only [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((ht j).trans_eq (hr j).2.symm) _)

private theorem restrictedRow {Φ : Type} [Fintype Φ] {p : ℕ} [Fact p.Prime]
    (block : Φ → Bool) (b : Bool) (F : MvPowerSeries Φ ℂ_[p]) :
    let e : AuxPrimeMarked.Row block b ↪ Φ := ⟨Subtype.val, Subtype.val_injective⟩
    rename e (killCompl e F) = face (Finset.univ.filter fun j ↦ block j = b) F := by
  intro e
  let S := Finset.univ.filter fun j ↦ block j = b
  have hit (j : Φ) : j ∈ Set.range e ↔ j ∈ S := by
    change (∃ x : {i // block i = b}, x.val = j) ↔ _
    simp [S]
  ext d
  rw [face, coeff_rescale, Finsupp.prod]
  by_cases h : d.support ⊆ S
  · obtain ⟨v, hv⟩ := (Finsupp.mem_range_embDomain_iff e d).2 (fun j hj ↦ (hit j).2 (h hj))
    rw [Finset.prod_eq_one (fun j hj ↦ by simp [(Finset.mem_filter.mp (h hj)).2]), one_mul,
      ← hv, coeff_embDomain_rename, coeff_killCompl]
  · obtain ⟨j, hj, outside⟩ := Finset.not_subset.mp h
    have different : block j ≠ b := fun eq ↦ outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩)
    rw [Finset.prod_eq_zero hj (by simp [different, Finsupp.mem_support_iff.mp hj]), zero_mul]
    exact coeff_rename_eq_zero e _ fun hmap ↦ (Finsupp.mem_support_iff.mp hj)
      ((Finsupp.mem_range_mapDomain_iff e e.injective d).1 hmap j (fun h ↦ outside ((hit j).1 h)))

/-- The residual on the actual one-copy frame supplies the last two clauses of the
canonical two-block factorization for every choice of local scales. -/
theorem _root_.ERH.JointStageRealization.physicalAuxiliaryBlockResidual
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
    let Bnorm := (rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
    let θ := fun b ↦ killCompl (AuxPrimeMarked.ramBlockEmb P s b) Bnorm
    ∃ residual : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d],
      B.map ιₚ = rename AuxPrimeMarked.rowVar (θ true) * rename AuxPrimeMarked.rowVar (θ false) * residual ∧
        ∀ (t : P.Φ s → ℂ_[P.d]),
          (∀ j, ‖t j‖ ≤ (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s j : ℝ) / AuxPrimeMarked.denom P s))) →
            residual.rescale (fun z ↦ t z.1) ∈ seriesToCp.range := by
  intro R B Bnorm θ
  let F := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
  obtain ⟨_, normalize, same⟩ := physicalAuxiliaryFrame_readings P s
  change Bnorm = F at normalize
  change B.map ιₚ = rename (fun j : P.Φ s ↦ (j, ())) F at same
  let S := Finset.univ.filter fun j : P.Φ s ↦ ‖ιₚ (Φ j (P.rE s))‖ < 1
  let T := Finset.univ.filter fun j : P.Φ s ↦ ¬‖ιₚ (Φ j (P.rE s))‖ < 1
  let H := subsetPairQuotient F S T
  let u := (Equiv.prodPUnit (P.Φ s)).symm
  obtain ⟨eqn, integral⟩ := JointStageRealization.physicalAuxiliaryResidual P s
  have row (b : Bool) : rename AuxPrimeMarked.rowVar (θ b) =
      rename u (face (Finset.univ.filter fun j ↦ AuxPrimeMarked.ramBlock P s j = b) F) := by
    dsimp only [θ]
    rw [normalize, ← restrictedRow (AuxPrimeMarked.ramBlock P s) b F, rename_rename]
    rfl
  refine ⟨rename u H, ?_, ?_⟩
  · have r := row true
    have q := row false
    simp only [AuxPrimeMarked.ramBlock, decide_eq_true_eq] at r
    simp only [AuxPrimeMarked.ramBlock, decide_eq_false_iff_not] at q
    rw [same, r, q, ← map_mul, ← map_mul]
    exact congrArg (rename u) eqn
  · intro t ht
    obtain ⟨U, hU⟩ := integral t ht
    refine ⟨rename u U, ?_⟩
    change (rename u U).map _ = _
    rw [← rename_map, show MvPowerSeries.map _ U = H.rescale t from hU, ERH.rename_rescale]
    rfl

end ERH.VacuumDescent.CubicalFibreModel
