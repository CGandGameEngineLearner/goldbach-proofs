import New.Derivatives.Divisibility.AuxPrimeUnramifiedTorusAndMul
import New.Derivatives.Divisibility.NativeFormalParamTransport
import New.Reduction.PhysicalUnramifiedCommonMulSimFrame
import New.Reduction.PhysicalAuxiliaryBasisAssembly

noncomputable section
open New New.Raynaud NumberField MvPowerSeries Finset
open ERH.AuxPrimeMarked ERH.AuxPrimeDieudonne ERH.AuxPrimeUnramifiedFormalGroup
open scoped Classical
namespace ERH.AuxPrimeUnramifiedTorus
variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

section NativeFormalParamBridge

private lemma coeff_rename_equiv {α β A : Type*} [CommRing A] (e : α ≃ β)
    (F : MvPowerSeries α A) (d : β →₀ ℕ) :
    coeff d (rename e F) = coeff (d.comapDomain e e.injective.injOn) F := by
  have h_emb : Finsupp.embDomain e.toEmbedding (d.comapDomain e e.injective.injOn) = d := by
    ext x
    rw [Finsupp.embDomain_apply, dite_eq_left ⟨e.symm x, e.apply_symm_apply x⟩,
      Finsupp.comapDomain_apply]
    congr 1
    exact Classical.choose_spec (⟨e.symm x, e.apply_symm_apply x⟩ : ∃ y, e y = x)
  conv_lhs => rw [← h_emb]
  exact coeff_embDomain_rename e.toEmbedding F _

private lemma comapDomain_equiv_eq_embDomain_symm {α β : Type*} (e : α ≃ β) (d : β →₀ ℕ) :
    d.comapDomain e e.injective.injOn = Finsupp.embDomain e.symm.toEmbedding d := by
  ext x
  rw [Finsupp.embDomain_apply, dite_eq_left ⟨e x, e.symm_apply_apply x⟩, Finsupp.comapDomain_apply]
  congr 1
  exact (e.symm.injective
    ((Classical.choose_spec (⟨e x, e.symm_apply_apply x⟩ : ∃ y, e.symm y = x)).trans
      (e.symm_apply_apply x).symm)).symm

private lemma rename_seriesToCp {α β : Type} {p : ℕ} [Fact p.Prime] (e : α ≃ β)
    (F : MvPowerSeries α (valRingCp p)) :
    rename e (seriesToCp F) = seriesToCp (rename e F) := by
  ext d
  change coeff d (rename e (seriesToCp F)) = ((coeff d (rename e F) : valRingCp p) : ℂ_[p])
  rw [coeff_rename_equiv, coeff_rename_equiv]
  rfl

private lemma embDomain_equiv_symm {α β : Type*} (e : α ≃ β) (d : β →₀ ℕ) :
    Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding d) = d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.embDomain_add, Finsupp.embDomain_add, ha, hb]
  | single x k => rw [Finsupp.embDomain_single, Finsupp.embDomain_single]; simp

private lemma degree_embDomain {α β : Type*} (e : α ↪ β) (d : α →₀ ℕ) :
    (Finsupp.embDomain e d).degree = d.degree := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.embDomain_add, map_add, map_add, ha, hb]
  | single x k => rw [Finsupp.embDomain_single, Finsupp.degree_single, Finsupp.degree_single]

private lemma rename_eq_subst_X {α β A : Type*} [CommRing A] [Finite α] [Finite β] (e : α ≃ β)
    (H : MvPowerSeries α A) :
    rename e H = H.subst (fun i ↦ (X (e i) : MvPowerSeries β A)) := by
  have hX : HasSubst (fun i : α ↦ (X (e i) : MvPowerSeries β A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  ext d
  rw [coeff_rename_equiv, coeff_subst hX, comapDomain_equiv_eq_embDomain_symm]
  have hprod (a : α →₀ ℕ) :
      a.prod (fun x k ↦ (X (e x) : MvPowerSeries β A) ^ k) =
        monomial (Finsupp.embDomain e.toEmbedding a) 1 := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), ha, hb,
        monomial_mul_monomial, one_mul, Finsupp.embDomain_add]
    | single x k =>
      rw [Finsupp.prod_single_index (h := fun x k ↦ (X (e x) : MvPowerSeries β A) ^ k)
          (pow_zero _), X_pow_eq, Finsupp.embDomain_single]
      rfl
  have h_emb : Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding d) = d :=
    embDomain_equiv_symm e d
  rw [finsum_eq_single _ (Finsupp.embDomain e.symm.toEmbedding d)]
  · rw [hprod, h_emb, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro a ha
    rw [hprod, coeff_monomial, ite_eq_right, smul_zero]
    intro heq
    apply ha
    apply Finsupp.embDomain_injective e.toEmbedding
    exact heq.symm.trans h_emb.symm

private lemma rename_subst_equiv {α β A : Type*} [CommRing A] [Finite α] [Finite β] (e : α ≃ β)
    (F : MvPowerSeries α A) (G : α → MvPowerSeries α A) (hG : ∀ i, constantCoeff (G i) = 0) :
    rename e (F.subst G) = (rename e F).subst (fun j ↦ rename e (G (e.symm j))) := by
  have hGe : HasSubst (fun j : β ↦ rename e (G (e.symm j))) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by rw [constantCoeff_rename, hG]
  have hX : HasSubst (fun i : α ↦ (X (e i) : MvPowerSeries β A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have h_lhs : rename e (F.subst G) = F.subst (fun i ↦ rename e (G i)) := by
    rw [rename_eq_subst_X e (F.subst G),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hG) hX]
    congr 1; funext i; exact (rename_eq_subst_X e (G i)).symm
  have h_rhs : (rename e F).subst (fun j ↦ rename e (G (e.symm j))) =
      F.subst (fun i ↦ rename e (G i)) := by
    rw [rename_eq_subst_X e F, subst_comp_subst_apply hX hGe]
    congr 1; funext i; rw [subst_X hGe, e.symm_apply_apply]
  exact h_lhs.trans h_rhs.symm

private lemma rename_mvLogOf {α β : Type} [Finite α] [Finite β] {p : ℕ} [Fact p.Prime] (e : α ≃ β)
    (F : MvPowerSeries α ℂ_[p]) (hF : constantCoeff F = 1) :
    rename e (mvLogOf F) = mvLogOf (rename e F) := by
  have h1 : PowerSeries.HasSubst (F - 1) := .of_constantCoeff_zero (by simp [hF])
  have hX : HasSubst (fun i : α ↦ (X (e i) : MvPowerSeries β ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  rw [mvLogOf, mvLogOf, rename_eq_subst_X e, PowerSeries.subst,
    subst_comp_subst_apply h1.const hX]
  change (PowerSeries.log ℂ_[p]).subst ((F - 1).subst fun i ↦ X (e i)) = _
  rw [← rename_eq_subst_X e, map_sub, map_one]

/-- **General unramified `NativeFormalParamInputs` bridge at `p = P.d`:**
packages the unramified torus word `unramTorusWord P s` and physical similitude torus
`unramSimilitudeTorus P s` together with ANY unramified Cartier multiplication & similitude data
`(t, ϖ_u, cc_u, Nl_u, N'_u, Fc, U_mul, D, H₀)` (such as `carbon-14`'s `physicalUnramifiedFormalGroupMul`
or `erh-20`'s `physicalAuxiliaryCartierFactors` + `physicalCartierMultiplication` +
`physicalUnramifiedCartierSimilitude`) into the exact `NativeFormalParamInputs P.d (unramWord P s)`
consumed by `AuxPrimeUnramified.exists_unramified_block_of_formalParamInputs` and `erh-19`'s
`physicalAuxBasis_of_unramifiedParameters`. -/
theorem exists_unramified_nativeFormalParamInputs_of_mul_and_sim
    (θ : MvPowerSeries (unramWord P s).Mark ℂ_[P.d])
    (t : P.Φ s → ℂ_[P.d])
    (ϖ_u : valRingCp P.d)
    (cc_u : (unramWord P s).Mark → valRingCp P.d)
    (Nl_u N'_u : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
    (Fc : MvPowerSeries (unramWord P s).Mark ℂ_[P.d])
    (U_mul : (MvPowerSeries (unramWord P s).Mark (valRingCp P.d))ˣ)
    (D H₀ : MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
    (hϖ_norm : ‖(ϖ_u : ℂ_[P.d])‖ ^ AuxPrimeMarked.denom P s = (P.d : ℝ)⁻¹)
    (hcc_unit : ∀ y, ‖(cc_u y : ℂ_[P.d])‖ = 1)
    (ht_eq : ∀ y, t (unramWordMarkEquiv P s y).val =
      ((cc_u y * ϖ_u ^ AuxPrimeMarked.numer P s (unramWordMarkEquiv P s y).val : valRingCp P.d) : ℂ_[P.d]))
    (hN'_low : ∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree < 2 → coeff d (N'_u y) = 0)
    (hNN' : ∀ y, Nl_u y = -X ((unramWord P s).predMark y) ^ P.d ^ (unramWord P s).predExp y +
      (P.d : valRingCp P.d) • N'_u y)
    (hNeq : ∀ (η : auxFullTorus P s) y,
      rescale (fun j : (unramWord P s).Mark ↦
          (embAuxTorusWeight P s (Φ (unramWordMarkEquiv P s j).val) η : ℂ_[P.d]))
          (seriesToCp (Nl_u y)) =
        (embAuxTorusWeight P s (Φ (unramWordMarkEquiv P s y).val) η : ℂ_[P.d]) •
          seriesToCp (Nl_u y))
    (hFc1 : constantCoeff Fc = 1)
    (hu_eq : ∀ Yc : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark ℂ_[P.d],
      (∀ j, constantCoeff (Yc j) = 0) →
      (∀ j (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
        coeff d (Yc j) = coeff d (X j : MvPowerSeries _ ℂ_[P.d])) →
      (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (Yc j) =
        (P.d : ℂ_[P.d]) • (Yc j + (seriesToCp (Nl_u j)).subst Yc)) →
      (rename (Equiv.prodPUnit (unramWord P s).Mark).symm θ).rescale
          (fun x : (unramWord P s).Mark × Unit ↦ t (unramWordMarkEquiv P s x.1).val) =
        rename (Equiv.prodPUnit (unramWord P s).Mark).symm (Fc.subst Yc))
    (hu : constantCoeff (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) = 1)
    (hpow : (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) =
      D ^ P.d + (P.d : valRingCp P.d) • H₀)
    (hFmul : (rescale (fun _ ↦ (P.d : ℂ_[P.d])) Fc).subst
        (fun j ↦ seriesToCp (X j + Nl_u j)) =
      Fc ^ P.d ^ 2 *
        rescale (fun j ↦ t (unramWordMarkEquiv P s j).val)
          (seriesToCp (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d))))
    (hFsim : ∀ (η : auxFullTorus P s) (z : (ZMod P.d)ˣ),
      (∀ j : P.Φ s, ¬‖ιₚ (Φ j (P.rE s))‖ < 1 →
        embAuxTorusWeight P s (Φ j) η *
          embAuxTorusWeight P s ((starRingEnd ℂ).comp (Φ j)) η = teichmullerZMod P.d z) →
      ∃ V : MvPowerSeries (unramWord P s).Mark (valRingCp P.d), constantCoeff V = 1 ∧
        rescale (fun j : (unramWord P s).Mark ↦
            (embAuxTorusWeight P s (Φ (unramWordMarkEquiv P s j).val) η : ℂ_[P.d])) (mvLogOf Fc) =
          (teichmullerZMod P.d z : ℂ_[P.d]) • mvLogOf Fc + mvLogOf (seriesToCp V)) :
    ∃ F : NativeFormalParamInputs P.d (unramWord P s)
        (rename (Equiv.prodPUnit (unramWord P s).Mark).symm θ),
      ∀ y, (F.t y : ℂ_[P.d]) = t (unramWordMarkEquiv P s y).val := by
  let W := unramTorusWord P s
  let e := unramTorusEquiv P s
  let eM : W.toNativeCMWord.Mark ≃ (unramWord P s).Mark := unramTorusMarkEquiv P s
  let eP : W.toNativeCMWord.Mark × Unit ≃ (unramWord P s).Mark × Unit :=
    eM.prodCongr (Equiv.refl Unit)
  let u₂ := rename (Equiv.prodPUnit (unramWord P s).Mark).symm θ
  let u₁ := rename eP.symm u₂
  have hΦ_eq (r : W.toNativeCMWord.Mark) :
      Φ (unramWordMarkEquiv P s (eM r)).val = (e r.val).val :=
    by
      change Φ (InfinitePlace.mk (eM r).val.val) = (eM r).val.val
      exact (eM r).property.symm
  let wI : UnramInertPlace P s → ℕ → unramSimilitudeTorus P s →* ℂ_[P.d]ˣ := fun i t ↦
        { toFun := fun g ↦ unramTauI P s i (g.1.1 i) ^ P.d ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let wS : UnramSplitPair P s → ℕ → unramSimilitudeTorus P s →* ℂ_[P.d]ˣ := fun j t ↦
        { toFun := fun g ↦ unramTauS P s j (g.1.2.1 j).1 ^ P.d ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let wS' : UnramSplitPair P s → ℕ → unramSimilitudeTorus P s →* ℂ_[P.d]ˣ := fun j t ↦
        { toFun := fun g ↦ unramTauS P s j (g.1.2.1 j).2 ^ P.d ^ t
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  have hwt_match (γ : unramSimilitudeTorus P s) (r : W.toNativeCMWord.Mark) :
      embAuxTorusWeight P s (Φ (unramWordMarkEquiv P s (eM r)).val)
          (similitudeToAuxFullTorus P s γ) =
        markData W.bZ' wI wS wS' (W.markEquiv r) γ := by
    rw [hΦ_eq r]
    exact embAuxTorusWeight_similitudeToAuxFullTorus_mark P s γ r
  let T_in : NativeTorusFormalParamInputs P.d (AuxPrimeRamified.three_le_d P) W u₁ :=
    { kI := UnramQuotInert P s
      instFieldI := instFieldUnramQuotInert P s
      instFintypeI := fun _ ↦ inferInstance
      instAlgI := instAlgUnramQuotInert P s
      hcardI := card_unramQuotInert P s
      kS := UnramQuotSplit P s
      instFieldS := instFieldUnramQuotSplit P s
      instFintypeS := fun _ ↦ inferInstance
      instAlgS := instAlgUnramQuotSplit P s
      hcardS := card_unramQuotSplit P s
      τI := unramTauI P s
      τS := unramTauS P s
      τP := teichmullerZMod P.d
      hinjI := unramTauI_injective P s
      hinjS := unramTauS_injective P s
      hinjP := teichmullerZMod_injective P.d
      hcompI := unramTauI_comp P s
      hcompS := unramTauS_comp P s
      Γ := unramSimilitudeTorus P s
      instGroupΓ := inferInstance
      instFintypeΓ := inferInstance
      π := (similitudeTorus P.d (UnramQuotInert P s) (UnramQuotSplit P s) W.m).subtype
      hπ := fun γ hγ ↦ ⟨⟨γ, hγ⟩, rfl⟩
      hcard := card_similitudeTorus_coprime P.d (UnramQuotInert P s) (UnramQuotSplit P s) W.m
        W.hm W.hh (card_unramQuotInert P s) (card_unramQuotSplit P s)
      ϖ := ϖ_u
      N := AuxPrimeMarked.denom P s
      hN := dvd_denom_auxPrime P s
      hϖ_norm := hϖ_norm
      a := fun r ↦ AuxPrimeMarked.numer P s (unramWordMarkEquiv P s (eM r)).val
      ha := unramTorus_numer_eq_denom_mul_markRadius P s
      cc := fun r ↦ cc_u (eM r)
      hcc_unit := fun r ↦ hcc_unit (eM r)
      Fc := rename eM.symm Fc
      hFc1 := by rw [constantCoeff_rename, hFc1]
      Nl := fun r ↦ rename eM.symm (Nl_u (eM r))
      N' := fun r ↦ rename eM.symm (N'_u (eM r))
      hN' := fun r d hd ↦ by
        rw [coeff_rename_equiv, comapDomain_equiv_eq_embDomain_symm, Equiv.symm_symm]
        exact hN'_low (eM r) _ (by rwa [degree_embDomain])
      hNN' := fun r ↦ by
        rw [hNN' (eM r), map_add, map_neg, map_pow, rename_X, map_smul,
          ← unramTorus_predMark_eq P s r, eM.symm_apply_apply, ← unramTorus_predExp_eq P s r]
      hNeq := fun γ r ↦ by
        have h1 := congrArg (rename eM.symm) (hNeq (similitudeToAuxFullTorus P s γ) (eM r))
        rw [ERH.rename_rescale eM.symm, map_smul, rename_seriesToCp] at h1
        simp only [Equiv.symm_symm] at h1
        have hfun : (fun i : W.toNativeCMWord.Mark ↦
            (embAuxTorusWeight P s (Φ (unramWordMarkEquiv P s (eM i)).val)
              (similitudeToAuxFullTorus P s γ) : ℂ_[P.d])) =
            (fun i : W.toNativeCMWord.Mark ↦
              (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[P.d])) := by
          funext i; exact congrArg Units.val (hwt_match γ i)
        rw [hfun] at h1
        have hpt := congrArg Units.val (hwt_match γ r)
        rw [hpt] at h1
        exact h1
      hu_eq := fun Yc₁ hYc₁0 hYc₁lin hYc₁fe ↦ by
        let Yc₂ : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark ℂ_[P.d] :=
          fun y ↦ rename eM (Yc₁ (eM.symm y))
        have hYc₂0 : ∀ y, constantCoeff (Yc₂ y) = 0 := fun y ↦ by
          rw [constantCoeff_rename, hYc₁0]
        have hYc₂lin : ∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
            coeff d (Yc₂ y) = coeff d (X y : MvPowerSeries _ ℂ_[P.d]) := fun y d hd ↦ by
          rw [coeff_rename_equiv, comapDomain_equiv_eq_embDomain_symm,
            hYc₁lin (eM.symm y) _ (by rwa [degree_embDomain]), coeff_X, coeff_X]
          by_cases h : Finsupp.embDomain eM.symm.toEmbedding d = Finsupp.single (eM.symm y) 1
          · have h' : d = Finsupp.single y 1 := Finsupp.embDomain_injective eM.symm.toEmbedding
              (h.trans (Finsupp.embDomain_single eM.symm.toEmbedding y 1).symm)
            rw [ite_eq_left h, ite_eq_left h']
          · have h' : d ≠ Finsupp.single y 1 :=
              fun heq ↦ h (by rw [heq, Finsupp.embDomain_single]; rfl)
            rw [ite_eq_right h, ite_eq_right h']
        have hYc₂fe : ∀ y, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (Yc₂ y) =
            (P.d : ℂ_[P.d]) • (Yc₂ y + (seriesToCp (Nl_u y)).subst Yc₂) := fun y ↦ by
          have hr := congrArg (rename eM) (hYc₁fe (eM.symm y))
          rw [ERH.rename_rescale eM, map_smul, map_add, ← rename_seriesToCp,
            rename_subst_equiv eM _ Yc₁ hYc₁0] at hr
          have hNl_back : rename eM (rename eM.symm (seriesToCp (Nl_u (eM (eM.symm y))))) =
              seriesToCp (Nl_u y) := by
            simp only [eM.apply_symm_apply, rename_rename, Equiv.self_comp_symm, rename_id, AlgHom.id_apply]
          rw [hNl_back] at hr
          exact hr
        have h1 := congrArg (rename eP.symm) (hu_eq Yc₂ hYc₂0 hYc₂lin hYc₂fe)
        rw [ERH.rename_rescale eP.symm] at h1
        have hsc : (fun x : W.toNativeCMWord.Mark × Unit ↦ t (unramWordMarkEquiv P s (eP.symm.symm x).1).val) =
            (fun x : W.toNativeCMWord.Mark × Unit ↦
              ((cc_u (eM x.1) * ϖ_u ^ AuxPrimeMarked.numer P s (unramWordMarkEquiv P s (eM x.1)).val :
                valRingCp P.d) : ℂ_[P.d])) := by
          funext x; exact ht_eq (eM x.1)
        rw [hsc] at h1
        have h_rhs : rename eP.symm (rename (Equiv.prodPUnit (unramWord P s).Mark).symm (Fc.subst Yc₂)) =
            rename ((Equiv.prodPUnit W.toNativeCMWord.Mark).symm) ((rename eM.symm Fc).subst Yc₁) := by
          have hcomp : eP.symm ∘ (Equiv.prodPUnit (unramWord P s).Mark).symm =
              (Equiv.prodPUnit W.toNativeCMWord.Mark).symm ∘ eM.symm := by
            funext y; rfl
          have hYback : (fun r : W.toNativeCMWord.Mark ↦ rename eM.symm (Yc₂ (eM r))) = Yc₁ := by
            funext r
            change rename eM.symm (rename eM (Yc₁ (eM.symm (eM r)))) = Yc₁ r
            simp only [eM.symm_apply_apply, rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply]
          have hsubst := rename_subst_equiv eM.symm Fc Yc₂ hYc₂0
          simp only [Equiv.symm_symm, hYback] at hsubst
          simpa only [rename_rename, hcomp] using
            congrArg (rename (Equiv.prodPUnit W.toNativeCMWord.Mark).symm) hsubst
        rw [h_rhs] at h1
        exact h1
      U := Units.map (rename eM.symm).toMonoidHom U_mul
      D := rename eM.symm D
      H₀ := rename eM.symm H₀
      hu := by
        change constantCoeff (rename eM.symm (U_mul : MvPowerSeries _ (valRingCp P.d))) = 1
        rw [constantCoeff_rename, hu]
      hpow := by
        change rename eM.symm (U_mul : MvPowerSeries _ (valRingCp P.d)) =
          (rename eM.symm D) ^ P.d + (P.d : valRingCp P.d) • rename eM.symm H₀
        rw [hpow, map_add, map_pow, map_smul]
      hFmul := by
        have h0 : ∀ y : (unramWord P s).Mark, constantCoeff (seriesToCp (X y + Nl_u y)) = 0 := fun y ↦ by
          have hq : 2 ≤ P.d ^ (unramWord P s).predExp y :=
            P.d_prime.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) P.d)
          have hNl0 : constantCoeff (Nl_u y) = 0 := by
            rw [← coeff_zero_eq_constantCoeff_apply, hNN', map_add, map_neg, coeff_X_pow,
              coeff_smul, hN'_low y 0 (by simp), ite_eq_right, neg_zero, mul_zero, add_zero]
            intro h0'
            have hdeg := congrArg Finsupp.degree h0'
            simp only [map_zero, Finsupp.degree_single] at hdeg; omega
          change ((constantCoeff (X y + Nl_u y) : valRingCp P.d) : ℂ_[P.d]) = 0
          rw [map_add, constantCoeff_X, hNl0, add_zero, ZeroMemClass.coe_zero]
        have h1 := congrArg (rename eM.symm) hFmul
        rw [rename_subst_equiv eM.symm _ _ h0, ERH.rename_rescale eM.symm, map_mul, map_pow,
          ERH.rename_rescale eM.symm, rename_seriesToCp] at h1
        have harg : (fun r : W.toNativeCMWord.Mark ↦
            rename eM.symm (seriesToCp (X (eM r) + Nl_u (eM r)))) =
            fun r : W.toNativeCMWord.Mark ↦ seriesToCp (X r + rename eM.symm (Nl_u (eM r))) := by
          funext r; rw [rename_seriesToCp, map_add, rename_X, eM.symm_apply_apply]
        have hsc : (fun r : W.toNativeCMWord.Mark ↦ t (unramWordMarkEquiv P s (eM r)).val) =
            (fun r : W.toNativeCMWord.Mark ↦
              ((cc_u (eM r) * ϖ_u ^ AuxPrimeMarked.numer P s (unramWordMarkEquiv P s (eM r)).val :
                valRingCp P.d) : ℂ_[P.d])) := by
          funext r; exact ht_eq (eM r)
        change _ = _ * rescale _
          (seriesToCp (rename eM.symm (U_mul : MvPowerSeries _ (valRingCp P.d))))
        simpa only [Equiv.symm_symm, harg, hsc] using h1
      hFsim := fun γ ↦ by
        obtain ⟨V, hV1, hV⟩ := hFsim (similitudeToAuxFullTorus P s γ) γ.1.2.2 fun j hj ↦
          embAuxTorusWeight_similitude_mul_conj P s γ ⟨Φ j, hj⟩
        refine ⟨rename eM.symm V, by rw [constantCoeff_rename, hV1], ?_⟩
        have h1 := congrArg (rename eM.symm) hV
        rw [ERH.rename_rescale eM.symm, map_add, map_smul, rename_mvLogOf eM.symm Fc hFc1,
          rename_mvLogOf eM.symm (seriesToCp V) (congrArg Subtype.val hV1), rename_seriesToCp] at h1
        simp only [Equiv.symm_symm] at h1
        have hfun : (fun i : W.toNativeCMWord.Mark ↦
            (embAuxTorusWeight P s (Φ (unramWordMarkEquiv P s (eM i)).val)
              (similitudeToAuxFullTorus P s γ) : ℂ_[P.d])) =
            (fun i : W.toNativeCMWord.Mark ↦
              (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[P.d])) := by
          funext i; exact congrArg Units.val (hwt_match γ i)
        rw [hfun] at h1
        exact h1 }
  let F₁ : NativeFormalParamInputs P.d W.toNativeCMWord u₁ := T_in.toFormalParamInputs
  have hF₁t : F₁.t = fun r ↦ T_in.cc r * T_in.ϖ ^ T_in.a r := by
    change T_in.toFormalParamInputs.t = _
    unfold NativeTorusFormalParamInputs.toFormalParamInputs
    exact Classical.choose_spec
      (p := fun F : NativeFormalParamInputs P.d W.toNativeCMWord u₁ ↦
        F.t = fun r ↦ T_in.cc r * T_in.ϖ ^ T_in.a r) _
  let F₂ : NativeFormalParamInputs P.d (unramWord P s) u₂ :=
    nativeFormalParamInputs_ofEquiv W.toNativeCMWord (unramWord P s) e
      (unramTorusEquiv_g P s) (unramTorusEquiv_c P s) (unramTorusEquiv_mark P s) F₁
  refine ⟨F₂, fun y ↦ ?_⟩
  have htransport : F₂.t y = F₁.t (eM.symm y) :=
    nativeFormalParamInputs_ofEquiv_t W.toNativeCMWord (unramWord P s) e
      (unramTorusEquiv_g P s) (unramTorusEquiv_c P s) (unramTorusEquiv_mark P s) F₁ y
  calc
    (F₂.t y : ℂ_[P.d]) = (F₁.t (eM.symm y) : ℂ_[P.d]) := congrArg Subtype.val htransport
    _ = t (unramWordMarkEquiv P s y).val := by
      rw [hF₁t]
      simpa only [T_in, eM.apply_symm_apply] using (ht_eq y).symm

end NativeFormalParamBridge

/-! ## §4. Complete Unconditional Physical Closure of `HasCanonicalAuxBasis` (`aux` / `C/END-17`) -/

section PhysicalAuxClosure

/-- **Complete unconditional unramified `NativeFormalParamInputs` on the physical selected stage:**
combines `erh-20`'s checked `physicalRamifiedCartierUnit`, `physicalCartierMultiplication`,
`physicalAuxiliaryCartierFactors`, and `physicalUnramifiedCommonCartierFrame` with our
`unramTorusWord` and `unramSimilitudeTorus` bridge (`exists_unramified_nativeFormalParamInputs_of_mul_and_sim`)
to supply the exact `NativeFormalParamInputs P.d (unramWord P s)` input for `erh-19`'s
`physicalAuxBasis_of_unramifiedParameters`. -/
theorem physical_unramified_nativeFormalParamInputs :
    let R := (JointStageRealization.exists_physical P s).choose
    let U := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
    let word := unramWord P s
    let eU := unramWordMarkEquiv P s
    let θ := killCompl (ramBlockEmb P s false) U
    Nonempty (NativeFormalParamInputs P.d word
      (rename (Equiv.prodPUnit word.Mark).symm (rename eU.symm θ))) := by
  intro R U word eU θ
  obtain ⟨t, ϖ, cc, Nl, N', Y, Fc, U_mul, D, H, _, hϖ, hcc, hteq, hN', hNN', hNeq,
      _, _, _, _, hFc1, _, hueq, hu, hpow, hmul, hsim⟩ :=
    JointStageRealization.physicalUnramifiedCommonMulSimFrame P s
  obtain ⟨F, _⟩ := exists_unramified_nativeFormalParamInputs_of_mul_and_sim P s
    (rename eU.symm θ) t ϖ cc Nl N' Fc U_mul D H hϖ hcc hteq hN' hNN' hNeq
    hFc1 hueq hu hpow hmul hsim
  exact ⟨F⟩

/-- **Unconditional physical auxiliary-prime canonical basis (`aux` / `C/END-17`):**
discharges `(canonicalCMStage P s).chart.HasCanonicalAuxBasis R.model.s_upper` on the actual
physical selected joint realization `R := (JointStageRealization.exists_physical P s).choose`
for every totally real number field `k`, every `P : Parameters k`, every stage `s : ℕ`,
and every `[PadicPlace P.d]`, with zero remaining hypotheses. -/
theorem physical_hasCanonicalAuxBasis :
    (canonicalCMStage P s).chart.HasCanonicalAuxBasis
      (JointStageRealization.exists_physical P s).choose.model.s_upper :=
  JointStageRealization.physicalAuxBasis_of_unramifiedParameters P s
    (Or.inr (physical_unramified_nativeFormalParamInputs P s))

end PhysicalAuxClosure

end ERH.AuxPrimeUnramifiedTorus
