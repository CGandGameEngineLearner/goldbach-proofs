import New.Derivatives.Divisibility.AuxPrimeUnramifiedFormalGroup
import New.Derivatives.Divisibility.AuxPrimeOriginDisk
import New.Reduction.PhysicalRamifiedCartierBlock
import New.Derivatives.Divisibility.AuxPrimeCartierBlocks

/-! # The common auxiliary scales for the physical ramified factor and unramified chart -/

noncomputable section

open New New.Raynaud NumberField MvPowerSeries
open ERH.AuxPrimeMarked ERH.AuxPrimeRamified ERH.AuxPrimeDieudonne ERH.AuxPrimeCartierBlocks
open scoped Classical

namespace ERH.JointStageRealization

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- One tuple of Cartier scales gives the weighted factor on the physical ramified face
and the scaled unramified coordinates and multiplication equations on the other face. -/
theorem physicalAuxiliaryCartierFactors (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let T := (physicalRamifiedCartierUnit P s).choose
    let eU := unramWordMarkEquiv P s
    let T_unram (y : (unramWord P s).Mark) := rename eU.symm (restrictBlock P s false T (eU y))
    let R := (JointStageRealization.exists_physical P s).choose
    let θ := killCompl (ramBlockEmb P s true) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let g := ramBlockPermG P s
    let m := ramBlockPermM P s
    ∃ (t : P.Φ s → ℂ_[P.d]),
      (∀ τ, ‖t τ‖ = (P.d : ℝ) ^ (-((numer P s τ : ℝ) / denom P s))) ∧
      (∀ τ, (T τ).rescale t ∈ seriesToCp.range) ∧
      (∃ (W Ξ : MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d))
        (c d : Row (ramBlock P s) true → valRingCp P.d),
        constantCoeff W = 1 ∧ constantCoeff Ξ = 0 ∧
        rescale (fun j ↦ t j.val) θ = seriesToCp W *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ) ∧
        C (auxPrimePiRam P.d) ∣ Ξ - ((∑ j, c j • (2 • (frobeniusArtinSeries g j * frobeniusArtinSeries g (m j))
          - X j * X (m j))) + ∑ j, d j • (frobeniusArtinSeries g j * frobeniusArtinSeries g (g.symm (m j)) ^ P.d))) ∧
      ∃ (ϖ_u : valRingCp P.d) (cc_u : (unramWord P s).Mark → valRingCp P.d)
        (Nl_u N'_u Y_unram : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d)),
      (‖(ϖ_u : ℂ_[P.d])‖ ^ AuxPrimeMarked.denom P s = (P.d : ℝ)⁻¹) ∧
      (∀ y, ‖(cc_u y : ℂ_[P.d])‖ = 1) ∧
      (∀ y, t (eU y).val = ((cc_u y * ϖ_u ^ AuxPrimeMarked.numer P s (eU y).val : valRingCp P.d) : ℂ_[P.d])) ∧
      (∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree < 2 → coeff d (N'_u y) = 0) ∧
      (∀ y, Nl_u y = -MvPowerSeries.X ((unramWord P s).predMark y) ^ P.d ^ (unramWord P s).predExp y +
        (P.d : valRingCp P.d) • N'_u y) ∧
      (∀ (η : auxFullTorus P s) y,
        rescale (fun j : (unramWord P s).Mark ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
            (seriesToCp (Nl_u y)) =
          (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) • seriesToCp (Nl_u y)) ∧
      (∀ y, constantCoeff (Y_unram y) = 0) ∧
      (∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
        coeff d (Y_unram y) = coeff d (MvPowerSeries.X y : MvPowerSeries _ (valRingCp P.d))) ∧
      (∀ y, (T_unram y).rescale (fun j ↦ t (eU j).val) = t (eU y).val • seriesToCp (Y_unram y)) ∧
      (∀ y, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (seriesToCp (Y_unram y)) =
        (P.d : ℂ_[P.d]) • (seriesToCp (Y_unram y) + (seriesToCp (Nl_u y)).subst (fun j ↦ seriesToCp (Y_unram j)))) := by
  intro T eU T_unram R θ g m
  obtain ⟨_, Mp, Mπ, _, _, _, _, t₀, strict, place, eqv, mp, mpl, mps, mpe, piAct, pil, pis, pie,
    unitR, unitU, _⟩ := (physicalRamifiedCartierUnit P s).choose_spec
  obtain ⟨t, Y, ϖ, cc, N, N', Y', ht, integral, y₀, _, scaled, frob, equiv, unram⟩ :=
    exists_aux_cartier_charts_of_unit_predCoeff P s T Mp Mπ t₀ strict place eqv mp mpl mps mpe
      piAct pil pis pie unitR unitU
  exact ⟨t, ht, integral, physicalWeightedRamifiedBlock P s t ht Y y₀ frob equiv scaled,
    ϖ, cc, N, N', Y', unram⟩

private theorem unramifiedMarkedSimilitude (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (t : P.Φ s → ℂ_[P.d])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s P.d i).choose‖)
    (η : auxFullTorus P s) (z : (ZMod P.d)ˣ)
    (norm : ∀ j : P.Φ s, ¬ ‖ιₚ (Φ j (P.rE s))‖ < 1 →
      embAuxTorusWeight P s (Φ j) η * embAuxTorusWeight P s ((starRingEnd ℂ).comp (Φ j)) η =
        teichmullerZMod P.d z) :
    let R := (JointStageRealization.exists_physical P s).choose
    let eU := unramWordMarkEquiv P s
    let θ := rename eU.symm (killCompl (ramBlockEmb P s false) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)))
    let B := rescale (fun j ↦ t (eU j).val) θ
    let a (j : (unramWord P s).Mark) : ℂ_[P.d] := embAuxTorusWeight P s (Φ (eU j).val) η
    ∃ A : MvPowerSeries (unramWord P s).Mark (valRingCp P.d), constantCoeff A = 1 ∧
      rescale a (mvLogOf B) = (teichmullerZMod P.d z : ℂ_[P.d]) • mvLogOf B + mvLogOf (seriesToCp A) := by
  intro R eU θ B a
  let e := ramBlockEmb P s false
  let U := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
  let mask (j : P.Φ s) : ℂ_[P.d] := if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 0 else 1
  let F := rescale mask (mvLogOf U)
  let w (j : P.Φ s) : ℂ_[P.d] := embAuxTorusWeight P s (Φ j) η
  let q : ℂ_[P.d] := teichmullerZMod P.d z
  let G := rescale w F - q • F
  let read : MvPowerSeries (P.Φ s) ℂ_[P.d] →ₐ[ℂ_[P.d]] MvPowerSeries (unramWord P s).Mark ℂ_[P.d] :=
    (rename eU.symm).comp (killCompl e)
  have cc {A : Type} [CommRing A] (f : MvPowerSeries (P.Φ s) A) :
      constantCoeff (killCompl e f) = constantCoeff f := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_killCompl,Finsupp.embDomain_zero,coeff_zero_eq_constantCoeff_apply]
  have readCC (f) : constantCoeff (read f) = constantCoeff f :=
    (constantCoeff_rename _ _).trans (cc f)
  have rs (b : P.Φ s → ℂ_[P.d]) (f) : read (rescale b f) = rescale (fun j ↦ b (eU j).val) (read f) := by
    have k : killCompl e (rescale b f) = rescale (b ∘ e) (killCompl e f) := by
      ext d; simp only [coeff_killCompl,coeff_rescale,Finsupp.prod_embDomain,Function.comp_apply]
    change rename eU.symm (killCompl e (rescale b f)) = _
    rw [k,rename_rescale]; rfl
  have logRead (f) (one : constantCoeff f = 1) : read (mvLogOf f) = mvLogOf (read f) := by
    have k : killCompl e (mvLogOf f) = mvLogOf (killCompl e f) := by
      rw [mvLogOf,mvLogOf,PowerSeries.subst_def,PowerSeries.subst_def,
        Cubical.killCompl_subst e (fun _ ↦ by simp [one])]
      simp [map_sub]
    change rename eU.symm (killCompl e (mvLogOf f)) = mvLogOf (rename eU.symm (killCompl e f))
    rw [k,mvLogOf,mvLogOf,rename_eq_subst,PowerSeries.subst_def,subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero (by simp [cc,one])).const (HasSubst.X_comp _)]
    rw [← rename_eq_subst,map_sub,map_one,PowerSeries.subst_def]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,one,_,_⟩ := physicalAuxiliaryCMComparison P s
  have maskOn : (fun j ↦ mask (eU j).val) = 1 := by
    funext j
    have h : ¬ ‖ιₚ (Φ (eU j).val (P.rE s))‖ < 1 := by simpa [ramBlock] using (eU j).property
    simp [mask,h]
  have faceF : read F = mvLogOf θ := by
    rw [show F = _ from rfl,rs,maskOn,rescale_one,RingHom.id_apply,logRead U one]; rfl
  have l₀ : constantCoeff (mvLogOf U) = 0 := constantCoeff_mvLogOf one
  have zero : constantCoeff G = 0 := by simp [G,F,constantCoeff_rescale_mv,l₀]
  obtain ⟨H,eval⟩ := physicalUnramifiedSimilitude_at_localScales P s t ht η z norm
  change seriesToCp H = rescale t (expSubst G) at eval
  have H₁ : constantCoeff (seriesToCp H) = 1 := by
    rw [eval,constantCoeff_rescale_mv,expSubst,constantCoeff_subst_of_constantCoeff_eq_zero _ zero]
    simp
  have identity := congrArg read (congrArg mvLogOf eval)
  rw [mvLogOf_rescale _ (by
    rw [expSubst,constantCoeff_subst_of_constantCoeff_eq_zero _ zero]; simp)] at identity
  let A := rename eU.symm (killCompl e H)
  have mapped : read (seriesToCp H) = seriesToCp A := by
    have eq : killCompl e (seriesToCp H) = seriesToCp (killCompl e H) := by ext d; rfl
    change rename eU.symm (killCompl e (seriesToCp H)) = _
    rw [eq,seriesToCp,rename_map]
  have hθ : constantCoeff θ = 1 := (readCC U).trans one
  have comm (b c : (unramWord P s).Mark → ℂ_[P.d]) (f) : rescale b (rescale c f) = rescale c (rescale b f) := by
    rw [rescale_rescale,rescale_rescale,mul_comm]
  have scalar (b : (unramWord P s).Mark → ℂ_[P.d]) (f) : rescale b (q • f) = q • rescale b f := by
    ext d; simp only [coeff_rescale,coeff_smul]; ring
  change read (mvLogOf (seriesToCp H)) = read (rescale t (mvLogOf (expSubst G))) at identity
  rw [mvLogOf_expSubst zero,logRead _ H₁,mapped,rs,show G = _ from rfl,map_sub,map_smul,rs,faceF,
    map_sub,scalar,comm,← mvLogOf_rescale _ hθ] at identity
  refine ⟨A,Subtype.ext ((congrArg constantCoeff mapped).symm.trans ((readCC _).trans H₁)),?_⟩
  exact (eq_add_of_sub_eq' identity.symm)

/-- The physical similitude compares the actual Cartier frame on the unramified rows.
Any integral strict equivariant reading of that same frame gives the required unit. -/
theorem physicalUnramifiedCartierSimilitude (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (t : P.Φ s → ℂ_[P.d])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s P.d i).choose‖)
    (η : auxFullTorus P s) (z : (ZMod P.d)ˣ)
    (norm : ∀ j : P.Φ s, ¬ ‖ιₚ (Φ j (P.rE s))‖ < 1 →
      embAuxTorusWeight P s (Φ j) η * embAuxTorusWeight P s ((starRingEnd ℂ).comp (Φ j)) η =
        teichmullerZMod P.d z) :
    let R := (JointStageRealization.exists_physical P s).choose
    let eU := unramWordMarkEquiv P s
    let θ := rename eU.symm (killCompl (ramBlockEmb P s false) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)))
    let B := rescale (fun j ↦ t (eU j).val) θ
    let a (j : (unramWord P s).Mark) : ℂ_[P.d] := embAuxTorusWeight P s (Φ (eU j).val) η
    ∀ (Y : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
      (Fc : MvPowerSeries (unramWord P s).Mark ℂ_[P.d]),
      (∀ j (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 → coeff d (Y j) = coeff d (X j : MvPowerSeries _ (valRingCp P.d))) →
      (∀ j, rescale a (seriesToCp (Y j)) = a j • seriesToCp (Y j)) →
      Fc.subst (fun j ↦ seriesToCp (Y j)) = B →
      ∃ V : MvPowerSeries (unramWord P s).Mark (valRingCp P.d), constantCoeff V = 1 ∧
        rescale a (mvLogOf Fc) = (teichmullerZMod P.d z : ℂ_[P.d]) • mvLogOf Fc + mvLogOf (seriesToCp V) := by
  intro R eU θ B a Y Fc strict equiv repr
  obtain ⟨A,one,law⟩ := unramifiedMarkedSimilitude P s t ht η z norm
  change rescale a (mvLogOf B) = (teichmullerZMod P.d z : ℂ_[P.d]) • mvLogOf B + mvLogOf (seriesToCp A) at law
  let Yc (j) := seriesToCp (Y j)
  have y₀ (j) : constantCoeff (Y j) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,strict j 0 (by simp),coeff_zero_X]
  have yc₀ (j) : constantCoeff (Yc j) = 0 := congrArg Subtype.val (y₀ j)
  have sy := hasSubst_of_constantCoeff_zero yc₀
  obtain ⟨Z,z₀,_,yz⟩ := CMCartierParameters.strictRightInverse Y strict
  let Zc (j) := seriesToCp (Z j)
  have sz := (hasSubst_of_constantCoeff_zero z₀).map (valRingCp P.d).subtype
  have inv : (fun j ↦ (Yc j).subst Zc) = X := by
    funext j
    change ((MvPowerSeries.map _) (Y j)).subst _ = _
    rw [← map_subst (hasSubst_of_constantCoeff_zero z₀),yz,map_X]
  have Fc₁ : constantCoeff Fc = 1 := by
    rw [← Cubical.constantCoeff_subst_of_zero yc₀,repr,constantCoeff_rescale_mv,constantCoeff_rename,
      ← coeff_zero_eq_constantCoeff_apply,coeff_killCompl,Finsupp.embDomain_zero,coeff_zero_eq_constantCoeff_apply]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u,_,_⟩ := physicalAuxiliaryCMComparison P s
    exact u
  rw [← repr,mvLogOf_subst Fc₁ sy,rescale_subst_of_equivariant a sy equiv] at law
  have idn := congrArg (fun f : MvPowerSeries (unramWord P s).Mark ℂ_[P.d] ↦ f.subst Zc) law
  rw [subst_comp_subst_apply sy sz,inv,subst_self,id_eq,
    ← coe_substAlgHom sz,map_add,coe_substAlgHom sz,subst_smul sz,
    subst_comp_subst_apply sy sz,inv,subst_self,id_eq,
    ← mvLogOf_subst (show constantCoeff (seriesToCp A) = 1 from congrArg Subtype.val one) sz] at idn
  refine ⟨A.subst Z,(Cubical.constantCoeff_subst_of_zero z₀ A).trans one,?_⟩
  simpa only [Zc,seriesToCp,map_subst (hasSubst_of_constantCoeff_zero z₀)] using idn

/-- One normalized unramified Cartier frame on the physical tuple retained by
`physicalAuxiliaryCartierFactors` carries both the multiplication quotient and all unramified norm similitudes. -/
theorem physicalUnramifiedCommonCartierFrame (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let t := (physicalAuxiliaryCartierFactors P s).choose
    let T := (physicalRamifiedCartierUnit P s).choose
    let R := (JointStageRealization.exists_physical P s).choose
    let eU := unramWordMarkEquiv P s
    let θ := rename eU.symm (killCompl (ramBlockEmb P s false) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)))
    let tU (j : (unramWord P s).Mark) := t (eU j).val
    let w (η : auxFullTorus P s) (j : (unramWord P s).Mark) : ℂ_[P.d] := embAuxTorusWeight P s (Φ (eU j).val) η
    ∃ (Y : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
      (Fc : MvPowerSeries (unramWord P s).Mark ℂ_[P.d]),
      (∀ j, rescale tU (rename eU.symm (restrictBlock P s false T (eU j))) = tU j • seriesToCp (Y j)) ∧
      (∀ j (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 → coeff d (Y j) = coeff d (X j : MvPowerSeries _ (valRingCp P.d))) ∧
      constantCoeff Fc = 1 ∧ Fc.subst (fun j ↦ seriesToCp (Y j)) = rescale tU θ ∧
      (∀ (η : auxFullTorus P s) (z : (ZMod P.d)ˣ),
        (∀ j : P.Φ s, ¬ ‖ιₚ (Φ j (P.rE s))‖ < 1 →
          embAuxTorusWeight P s (Φ j) η * embAuxTorusWeight P s ((starRingEnd ℂ).comp (Φ j)) η = teichmullerZMod P.d z) →
        ∃ V : MvPowerSeries (unramWord P s).Mark (valRingCp P.d), constantCoeff V = 1 ∧
          rescale (w η) (mvLogOf Fc) = (teichmullerZMod P.d z : ℂ_[P.d]) • mvLogOf Fc + mvLogOf (seriesToCp V)) ∧
      ∃ (ϖ : valRingCp P.d) (c : (unramWord P s).Mark → valRingCp P.d)
        (N N' : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
        (A : (MvPowerSeries (unramWord P s).Mark (valRingCp P.d))ˣ)
        (D H₀ : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)),
      (‖(ϖ : ℂ_[P.d])‖ ^ denom P s = (P.d : ℝ)⁻¹) ∧
      (∀ j, ‖(c j : ℂ_[P.d])‖ = 1) ∧
      (∀ j, tU j = ((c j * ϖ ^ numer P s (eU j).val : valRingCp P.d) : ℂ_[P.d])) ∧
      (∀ j (e : (unramWord P s).Mark →₀ ℕ), e.degree < 2 → coeff e (N' j) = 0) ∧
      (∀ j, N j = -X ((unramWord P s).predMark j) ^ P.d ^ (unramWord P s).predExp j + (P.d : valRingCp P.d) • N' j) ∧
      (∀ η j, rescale (w η) (seriesToCp (N j)) = w η j • seriesToCp (N j)) ∧
      (∀ η j, rescale (w η) (seriesToCp (Y j)) = w η j • seriesToCp (Y j)) ∧
      (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (seriesToCp (Y j)) =
        (P.d : ℂ_[P.d]) • (seriesToCp (Y j) + (seriesToCp (N j)).subst (fun l ↦ seriesToCp (Y l)))) ∧
      (∀ Yc : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark ℂ_[P.d],
        (∀ j, constantCoeff (Yc j) = 0) →
        (∀ j (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
          coeff d (Yc j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) →
        (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (Yc j) =
          (P.d : ℂ_[P.d]) • (Yc j + (seriesToCp (N j)).subst Yc)) →
        (MvPowerSeries.rename (Equiv.prodPUnit (unramWord P s).Mark).symm θ).rescale
            (fun x : (unramWord P s).Mark × Unit ↦ tU x.1) =
          MvPowerSeries.rename (Equiv.prodPUnit (unramWord P s).Mark).symm (Fc.subst Yc)) ∧
      constantCoeff (A : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) = 1 ∧
      (A : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) =
        D ^ P.d + (P.d : valRingCp P.d) • H₀ ∧
      (rescale (fun _ ↦ (P.d : ℂ_[P.d])) Fc).subst
          (fun j ↦ seriesToCp (MvPowerSeries.X j + N j)) =
        Fc ^ P.d ^ 2 *
          rescale tU (seriesToCp (A : MvPowerSeries (unramWord P s).Mark (valRingCp P.d))) := by
  intro t T R eU θ tU w
  obtain ⟨ht, _, _, ϖ, c, N, N', Y, radius, units, scale, low, nonlin, neq, y₀, strict, scaled, mul⟩ :=
    (physicalAuxiliaryCartierFactors P s).choose_spec
  obtain ⟨Z, _, _, _, z₀, tz, zt, t₀, linear, place, action, _, _, _, _, _, _, _, _, _, _,
    ⟨⟨addition, _, u, frame, cube, _, symmetry⟩, _⟩, _⟩ := (physicalRamifiedCartierUnit P s).choose_spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, one, _⟩ := physicalAuxiliaryCMComparison P s
  have u₁ : constantCoeff u.val = 1 := frame ▸ one
  have nonzero (j) : tU j ≠ 0 := norm_ne_zero_iff.1 (by
    change ‖t (eU j).val‖ ≠ 0
    rw [ht]
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr P.d_prime.pos) _).ne')
  obtain ⟨Fc, A, D, H₀, Fc₁, repr, all_readings, A₁, power, multiplication⟩ :=
    AuxPrimeUnramifiedFormalGroup.exists_unramified_mul_of_separated_chart P s T Z t₀ linear z₀ tz zt
      place action u u₁ addition cube symmetry tU nonzero N N' Y low nonlin y₀ strict scaled mul
  rw [frame] at repr all_readings
  let Yc (j) := seriesToCp (Y j)
  have yc₀ (j) : constantCoeff (Yc j) = 0 := congrArg Subtype.val (y₀ j)
  have zeroN (j : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) (hd : d.degree < 2) :
      coeff d (seriesToCp (N j)) = 0 := by
    have ge : 2 ≤ P.d ^ (unramWord P s).predExp j :=
      P.d_prime.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) P.d)
    change ((coeff d (N j) : valRingCp P.d) : ℂ_[P.d]) = 0
    rw [nonlin j,map_add,map_neg,coeff_X_pow,coeff_smul,low j d hd, mul_zero,add_zero,
      ite_eq_right (fun h ↦ by subst d; rw [Finsupp.degree_single] at hd; omega),neg_zero]
    rfl
  have lin (j) (d : (unramWord P s).Mark →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Yc j) = coeff d (X j : MvPowerSeries _ ℂ_[P.d]) := by
    change ((coeff d (Y j) : valRingCp P.d) : ℂ_[P.d]) = _
    rw [strict j d hd,coeff_X,coeff_X]
    split <;> rfl
  have equiv (η : auxFullTorus P s) : ∀ j, rescale (w η) (Yc j) = w η j • Yc j :=
    rescale_eq_smul_of_functionalEquation _ zeroN Yc yc₀ lin mul (w η) (fun _ ↦ Units.ne_zero _) (neq η)
  refine ⟨Y, Fc, scaled, strict, Fc₁, repr, ?_, ϖ, c, N, N', A, D, H₀, radius, units, scale,
    low, nonlin, neq, equiv, mul, all_readings, A₁, power, multiplication⟩
  intro η z norm
  exact physicalUnramifiedCartierSimilitude P s t (fun j ↦ (ht j).trans_le
    (AuxPrimeOriginDisk.norm_splitWildExitScale_at_d P s j).symm.le) η z norm Y Fc strict (equiv η) repr

end ERH.JointStageRealization
