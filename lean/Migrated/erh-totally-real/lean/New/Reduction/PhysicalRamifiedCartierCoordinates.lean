import New.Derivatives.Divisibility.AuxPrimeBottomStageInterface
import New.Reduction.PhysicalRamifiedUnitCoefficients

/-! # The physical multiplication unit in the separated ramified Cartier coordinates -/

noncomputable section

open New New.MarkedFrame New.Raynaud NumberField MvPowerSeries Finset
open ERH.AuxPrimeMarked ERH.AuxPrimeDieudonne
open scoped Classical
namespace ERH.JointStageRealization

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- The diagonal element with residue −1 acts by −1 in every marked direction. -/
private theorem auxTorus_sign (P : Parameters k) (s : ℕ) [PadicPlace P.d] (σ : P.E s →+* ℂ) :
    (embAuxTorusWeight P s σ (fun _ ↦ -1) : ℂ_[P.d]) = -1 := by
  let η : auxFullTorus P s := fun _ ↦ -1
  let z : ℂ_[P.d] := embAuxTorusWeight P s σ η
  have sqη : η * η = 1 := by funext w; simp [η]
  have sq : z^2 = 1 := by
    have u := congrArg (embAuxTorusWeight P s σ) sqη
    rw [map_mul,map_one] at u
    exact (pow_two z).trans (congrArg Units.val u)
  rcases sq_eq_one_iff.mp sq with eq | eq
  · have close := embAuxTorusWeight_spec P s σ η (-1) (by simp [η])
    change ‖z - _‖ < 1 at close
    simp only [map_neg,map_one,eq,sub_neg_eq_add] at close
    have odd : P.d.Coprime 2 := (Nat.coprime_primes P.d_prime Nat.prime_two).2
      (by have := AuxPrimeRamified.three_le_d P; omega)
    have two := odd.norm_natCast_eq_one ℂ_[P.d]
    norm_num at close two
    linarith
  · exact eq

private theorem face_constant {A I J : Type} [CommRing A] (e : J ↪ I) (f : MvPowerSeries I A) :
    constantCoeff (killCompl e f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl,Finsupp.embDomain_zero,coeff_zero_eq_constantCoeff_apply]

private theorem face_rescale {A I J : Type} [CommRing A] (e : J ↪ I) (a : I → A)
    (f : MvPowerSeries I A) : killCompl e (rescale a f) = rescale (a ∘ e) (killCompl e f) := by
  ext d
  simp only [coeff_killCompl,coeff_rescale,Finsupp.prod_embDomain,Function.comp_apply]

private theorem face_log {p : ℕ} [Fact p.Prime] {I J : Type} (e : J ↪ I) {f : MvPowerSeries I ℂ_[p]}
    (one : constantCoeff f = 1) : killCompl e (mvLogOf f) = mvLogOf (killCompl e f) := by
  rw [mvLogOf,mvLogOf,PowerSeries.subst_def,PowerSeries.subst_def,
    Cubical.killCompl_subst e (fun _ ↦ by simp [one])]
  simp [map_sub]

private theorem face_at_chart (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]} (zero : ∀ j, constantCoeff (T j) = 0)
    (place : ∀ j (d : P.Φ s →₀ ℕ), coeff d (T j) ≠ 0 → ∀ i ∈ d.support,
      placeOfEmb (ιₚ.comp (Φ i)) = placeOfEmb (ιₚ.comp (Φ j))) (H : MvPowerSeries (P.Φ s) ℂ_[P.d]) :
    let e := ramBlockEmb P s true
    killCompl e (H.subst T) = (killCompl e H).subst (fun r ↦ killCompl e (T r.val)) := by
  intro e
  let Y (r : Row (ramBlock P s) true) := killCompl e (T r.val)
  have y₀ (r) : constantCoeff (Y r) = 0 := (face_constant _ _).trans (zero _)
  have sx (j : P.Φ s) : constantCoeff (killCompl e (X j : MvPowerSeries _ ℂ_[P.d])) = 0 :=
    (face_constant _ _).trans (constantCoeff_X j)
  have eqn (j : P.Φ s) : (killCompl e (X j : MvPowerSeries _ ℂ_[P.d])).subst Y = killCompl e (T j) := by
    by_cases hj : ramBlock P s j = true
    · let r : Row (ramBlock P s) true := ⟨j,hj⟩
      change (killCompl e (X (e r) : MvPowerSeries _ ℂ_[P.d])).subst Y = Y r
      rw [killCompl_X,subst_X (hasSubst_of_constantCoeff_zero y₀)]
    · have outside : j ∉ Set.range e := by
        rintro ⟨r,rfl⟩
        exact hj r.property
      rw [killCompl_X_eq_zero outside,← coe_substAlgHom (hasSubst_of_constantCoeff_zero y₀),map_zero]
      ext d
      rw [coeff_killCompl,coeff_zero]
      by_cases hd : d = 0
      · simp [hd,zero]
      · by_contra h
        obtain ⟨r,hr⟩ := Finsupp.ne_iff.1 hd
        have mem : e r ∈ (d.embDomain e).support := Finsupp.mem_support_iff.2 (by simpa using hr)
        have pl := place j _ (Ne.symm h) (e r) mem
        have good : ‖ιₚ (Φ (e r) (P.rE s))‖ < 1 := by
          change ‖ιₚ (Φ r.val (P.rE s))‖ < 1
          simpa [ramBlock] using r.property
        apply hj
        have atj := (rEInt_mem_placeOfEmb_iff P s (Φ (e r))).2 good
        rw [pl] at atj
        simpa [ramBlock] using (rEInt_mem_placeOfEmb_iff P s (Φ j)).1 atj
  have proj := Cubical.killCompl_subst e (fun j : P.Φ s ↦ constantCoeff_X (R := ℂ_[P.d]) j) H
  rw [subst_self,id_eq] at proj
  rw [Cubical.killCompl_subst e zero,proj,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero sx)
    (hasSubst_of_constantCoeff_zero y₀),funext eqn]

private theorem embedded_degree {I J : Type} (e : J ↪ I) (d : J →₀ ℕ) : (d.embDomain e).degree = d.degree := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.embDomain_add,map_add,map_add,ha,hb]
  | single i n => simp only [Finsupp.embDomain_single,Finsupp.degree_single]


/-- The exact ramified multiplication and coefficient estimates in an odd, place-separated
strict chart for the physical normalized frame. The same integral unit works for all scales. -/
theorem physicalRamifiedUnit_inSeparatedChart (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]} (zero : ∀ j, constantCoeff (T j) = 0)
    (strict : ∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d]))
    (place : ∀ j (d : P.Φ s →₀ ℕ), coeff d (T j) ≠ 0 → ∀ i ∈ d.support,
      placeOfEmb (ιₚ.comp (Φ i)) = placeOfEmb (ιₚ.comp (Φ j)))
    (equiv : ∀ (η : auxFullTorus P s) j, rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T j) =
      (embAuxTorusWeight P s (Φ j) η : ℂ_[P.d]) • T j)
    (H : MvPowerSeries (P.Φ s) (valRingCp P.d)) (one : constantCoeff H = 1)
    (der : ∀ i, C (auxPrimePiRam P.d) ∣ pderiv i H) :
    let R := (JointStageRealization.exists_physical P s).choose
    let U := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
    let mask (j : P.Φ s) : ℂ_[P.d] := if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 1 else 0
    let π := AuxPrimeRamified.ramPi P s
    let q := AuxPrimeRamified.ramQ P s
    let F := rescale mask (mvLogOf U)
    let V := q • F - rescale (fun _ ↦ π) F
    let e := ramBlockEmb P s true
    let θ := killCompl e U
    let Hram := killCompl e H
    (seriesToCp H).subst T = expSubst V →
      constantCoeff Hram = 1 ∧
      (∀ d, ¬ P.d ∣ d.degree → ‖((coeff d Hram : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ)^(-(1/2 : ℝ))) ∧
      (∀ i j, j ≠ ramBlockPermM P s i →
        ‖((coeff (Finsupp.single i 1 + Finsupp.single j 1) Hram : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹) ∧
      ∀ (t : Row (ramBlock P s) true → ℂ_[P.d]) (Y : Row (ramBlock P s) true →
          MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d)),
        (∀ j, rescale t (killCompl e (T j.val)) = t j • seriesToCp (Y j)) →
        q • mvLogOf (rescale t θ) - rescale (fun _ ↦ π) (mvLogOf (rescale t θ)) =
          mvLogOf ((seriesToCp Hram).subst (fun j ↦ t j • seriesToCp (Y j))) := by
  intro R U mask π q F V e θ Hram rep
  have ram (r : Row (ramBlock P s) true) : mask (e r) = 1 := by
    change (if ‖ιₚ (Φ r.val (P.rE s))‖ < 1 then (1 : ℂ_[P.d]) else 0) = 1
    exact ite_eq_left (by simpa [ramBlock] using r.property)
  have u₁ : constantCoeff U = 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u,_,_⟩ := physicalAuxiliaryCMComparison P s
    exact u
  have Hmap : killCompl e (seriesToCp H) = seriesToCp Hram := by ext d; rfl
  have odd (j) : rescale (fun _ ↦ (-1 : ℂ_[P.d])) (T j) = -(T j) := by
    simpa only [auxTorus_sign,neg_one_smul] using equiv (fun _ ↦ -1) j
  refine ⟨(face_constant _ _).trans one,?_,?_,?_⟩
  · intro d hd
    have dvd := ramified_coeff_of_derivative_dvd der (d.embDomain e) (by rwa [embedded_degree])
    rw [← norm_auxPrimePiRam P.d]
    exact (valRingCp.dvd_iff_norm_le _ _).1 dvd
  · intro i j ne
    have bound := physicalRamifiedNonpartnerCoefficient P s zero strict odd rep i j ne
    rw [AuxPrimeRamified.norm_ramQ] at bound
    change ‖((coeff _ (killCompl e H) : valRingCp P.d) : ℂ_[P.d])‖ ≤ _
    rw [coeff_killCompl,Finsupp.embDomain_add,Finsupp.embDomain_single,Finsupp.embDomain_single]
    exact bound
  · intro t Y scaled
    have hH₁ : constantCoeff (seriesToCp H) = 1 := congrArg Subtype.val one
    have hz : constantCoeff V = 0 := by simp [V,F,constantCoeff_rescale_mv,constantCoeff_mvLogOf u₁]
    have lv : mvLogOf ((seriesToCp H).subst T) = V := by rw [rep,mvLogOf_expSubst hz]
    have uθ : constantCoeff θ = 1 := (face_constant _ _).trans u₁
    have faceF : killCompl e F = mvLogOf θ := by
      rw [show F = rescale mask (mvLogOf U) from rfl,face_rescale,
        show mask ∘ e = 1 from funext ram,rescale_one,RingHom.id_apply,face_log e u₁]
    have faceV : killCompl e V = q • mvLogOf θ - rescale (fun _ ↦ π) (mvLogOf θ) := by
      rw [show V = q • F - rescale (fun _ ↦ π) F from rfl,map_sub,map_smul,face_rescale e (fun _ ↦ π) F,faceF]
      rfl
    have lt := congrArg (killCompl e) lv
    rw [face_log e (constantCoeff_subst_of_one hH₁ zero),face_at_chart P s zero place,Hmap,faceV] at lt
    have zr (r : Row (ramBlock P s) true) : constantCoeff (killCompl e (T r.val)) = 0 :=
      (face_constant _ _).trans (zero _)
    have Hr₁ : constantCoeff (seriesToCp Hram) = 1 :=
      congrArg Subtype.val ((face_constant e H).trans one)
    have unit : constantCoeff ((seriesToCp Hram).subst (fun r ↦ killCompl e (T r.val))) = 1 :=
      constantCoeff_subst_of_one Hr₁ zr
    have ls := congrArg (rescale t) lt
    rw [← mvLogOf_rescale _ unit,Tate.RescaleSubst.rescale_subst _ (hasSubst_of_constantCoeff_zero zr),
      funext scaled,map_sub] at ls
    have sm : rescale t (q • mvLogOf θ) = q • rescale t (mvLogOf θ) := by
      ext d; simp only [coeff_rescale,coeff_smul]; ring
    have comm : rescale t (rescale (fun _ ↦ π) (mvLogOf θ)) = rescale (fun _ ↦ π) (rescale t (mvLogOf θ)) := by
      rw [rescale_rescale,rescale_rescale,mul_comm]
    rwa [sm,comm,← mvLogOf_rescale _ uθ,eq_comm] at ls

/-- The selected physical model supplies the separated ramified unit, both predecessor-unit
estimates, and all the chart data needed to choose one Cartier scale for both blocks.
Every such scale reads this same unit on the signed frame. -/
theorem physicalRamifiedCartierUnit (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let U := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
    let e := ramBlockEmb P s true
    let θ := killCompl e U
    ∃ (T_dec Z_dec : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
      (Mp M_π : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
      (Hram : MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d)),
      (∀ τ, constantCoeff (Z_dec τ) = 0) ∧
      (∀ τ, (T_dec τ).subst Z_dec = MvPowerSeries.X τ) ∧
      (∀ τ, (Z_dec τ).subst T_dec = MvPowerSeries.X τ) ∧
      (∀ τ, constantCoeff (T_dec τ) = 0) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d])) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), coeff d (T_dec τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) ∧
      (∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_dec τ) =
        (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • T_dec τ) ∧
      (∀ τ, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_dec τ) = (seriesToCp (Mp τ)).subst T_dec) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (Mp τ) = (P.d : valRingCp P.d) * coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d))) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), coeff d (Mp τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) ∧
      (∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (Mp τ) =
        (auxFullTorusWeightVal P s τ η : valRingCp P.d) • Mp τ) ∧
      (∀ τ, rescale (fun σ ↦ ιₚ (Φ σ (P.rE s))) (T_dec τ) = (seriesToCp (M_π τ)).subst T_dec) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (M_π τ) = ⟨ιₚ (Φ τ (P.rE s)), norm_phi_rE_le_one P s (Φ τ)⟩ *
        coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d))) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), coeff d (M_π τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) ∧
      (∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (M_π τ) =
        (auxFullTorusWeightVal P s τ η : valRingCp P.d) • M_π τ) ∧
      (∀ r : Row (ramBlock P s) true,
      ‖((coeff (P.d • Finsupp.single ((ramBlockPermG P s).symm r).val 1) (M_π r.val) : valRingCp P.d) : ℂ_[P.d])‖ = 1) ∧
      (∀ y : (unramWord P s).Mark,
      ‖((coeff (P.d ^ (unramWord P s).predExp y •
          Finsupp.single (unramWordMarkEquiv P s ((unramWord P s).predMark y)).val 1)
        (Mp (unramWordMarkEquiv P s y).val) : valRingCp P.d) : ℂ_[P.d])‖ = 1) ∧
      ((CubicalMultiplication.HasIntegralAddition Z_dec ∧ HasIntegralSignedFrame Z_dec U) ∧
        ∀ j, ((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).subst Z_dec ∈ seriesToCp.range) ∧
      constantCoeff Hram = 1 ∧
      (∀ d, ¬ P.d ∣ d.degree → ‖((coeff d Hram : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ)^(-(1/2 : ℝ))) ∧
      (∀ i j, j ≠ ramBlockPermM P s i →
        ‖((coeff (Finsupp.single i 1 + Finsupp.single j 1) Hram : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹) ∧
      ∀ (t : Row (ramBlock P s) true → ℂ_[P.d]) (Y : Row (ramBlock P s) true →
          MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d)),
        (∀ j, rescale t (killCompl e (T_dec j.val)) = t j • seriesToCp (Y j)) →
        AuxPrimeRamified.ramQ P s • mvLogOf (rescale t θ) -
          rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) (mvLogOf (rescale t θ)) =
          mvLogOf ((seriesToCp Hram).subst (fun j ↦ t j • seriesToCp (Y j))) := by
  intro R U e θ
  obtain ⟨T,Z,Gp,H,t₀,t₁,z₀,tz,zt,cm,pmul,dim,⟨⟨addition,frame⟩,coords⟩,h₁,dH,sc⟩ := physicalRamifiedMultiplicationCoefficients P s
  obtain ⟨φ,ψ,Mp,Mπ,cφ,cψ,_,_,φψ,ψφ,cD,cL,strict,inverse1,inverse2,place,equiv,
    mp,mpl,mps,mpe,piAct,pil,pis,pie,conj⟩ :=
    exists_aux_place_fullTorus_equivariant_chart P s T Z t₀ t₁ z₀ tz zt cm
  let D (j) := (seriesToCp (φ j)).subst T
  let ZD (j) := (Z j).subst (fun l ↦ seriesToCp (ψ l))
  let τ (j) := seriesToCp (ψ j)
  have ht := hasSubst_of_constantCoeff_zero t₀
  have hφ := hasSubst_of_constantCoeff_zero cφ
  have hψ := hasSubst_of_constantCoeff_zero cψ
  have hd := hasSubst_of_constantCoeff_zero cD
  have inv (j) : (τ j).subst D = T j := by
    rw [show (τ j).subst D = ((seriesToCp (ψ j)).subst (fun l ↦ seriesToCp (φ l))).subst T from
      (subst_comp_subst_apply (hφ.map _) ht _).symm, seriesToCp, ← map_subst hφ, ψφ,map_X,subst_X ht]
  have trans (G : MvPowerSeries (P.Φ s) (valRingCp P.d)) :
      (seriesToCp (G.subst ψ)).subst D = (seriesToCp G).subst T := by
    rw [seriesToCp,map_subst hψ,subst_comp_subst_apply (hψ.map _) hd]
    exact congrArg (subst · ((MvPowerSeries.map _ ) G)) (funext inv)
  have cmD (a : 𝓞 (P.E s)) (j) : ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
      rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (D j) = (seriesToCp G).subst D := by
    choose N hN using cm a
    have cN (l) : constantCoeff (N l) = 0 := by
      apply Subtype.ext
      have h := congrArg constantCoeff (hN l)
      rw [constantCoeff_rescale_mv,Cubical.constantCoeff_subst_of_zero t₀,t₀] at h
      exact h.symm
    refine ⟨((φ j).subst N).subst ψ,?_⟩
    rw [trans,Tate.RescaleSubst.rescale_subst _ ht,funext hN,seriesToCp,map_subst (hasSubst_of_constantCoeff_zero cN),
      subst_comp_subst_apply ((hasSubst_of_constantCoeff_zero cN).map _) ht]
  let κ := IsLocalRing.ResidueField (valRingCp P.d)
  let res : valRingCp P.d →+* κ := IsLocalRing.residue _
  obtain ⟨fd,small⟩ := dim
  have gp₀ (j) : constantCoeff (Gp j) = 0 := by
    apply Subtype.ext
    have h := congrArg constantCoeff (pmul j)
    rw [constantCoeff_rescale_mv,Cubical.constantCoeff_subst_of_zero t₀,t₀] at h
    exact h.symm
  let iso : (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Gp j).map res)) ≃ₐ[κ]
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Mp j).map res)) := by
    refine CMDieudonne.algEquiv_quotient_of_strictEquiv
      (fun j ↦ (φ j).map res) (fun j ↦ (ψ j).map res) _ _
      (fun j ↦ by rw [constantCoeff_map,cφ,map_zero]) (fun j ↦ by rw [constantCoeff_map,cψ,map_zero])
      (fun j ↦ by rw [constantCoeff_map,gp₀,map_zero])
      (fun j ↦ by rw [← map_subst hψ,φψ,map_X]) (fun j ↦ by rw [← map_subst hφ,ψφ,map_X]) (fun j ↦ ?_)
    have cg (j) : constantCoeff ((Gp j).subst ψ) = 0 := constantCoeff_subst_eq_zero hψ cψ (gp₀ j)
    rw [conj Gp pmul j,map_subst (hasSubst_of_constantCoeff_zero cg)]
    congr 1; funext l; exact map_subst hψ (Gp l)
  have fd' : FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Mp j).map res)) :=
    iso.toLinearEquiv.finiteDimensional
  have hres (x : valRingCp P.d) : res x = 0 ↔ ‖(x : ℂ_[P.d])‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,isUnit_integer_iff_norm_eq_one]
    exact ⟨fun ne ↦ lt_of_le_of_ne x.property ne, fun lt ↦ lt.ne⟩
  obtain ⟨unitR,unitU⟩ := exists_aux_unit_predCoeff_of_formalGroup_finrank P s D ZD Mp Mπ
    cD strict cL inverse1 inverse2 place cmD mp mpl mps mpe piAct pil pis pie res hres
    (iso.toLinearEquiv.finrank_eq ▸ small)
  let H' := H.subst ψ
  have o : constantCoeff H' = 1 := (Cubical.constantCoeff_subst_of_zero cψ H).trans h₁
  have der (i) : C (auxPrimePiRam P.d) ∣ pderiv i H' := ramified_derivative_dvd_subst dH cψ i
  have normH : constantCoeff (seriesToCp H) = 1 := congrArg Subtype.val h₁
  have law := sc (1 : P.Φ s → ℂ_[P.d])
  simp only [rescale_one,RingHom.id_apply] at law
  have rep := congrArg expSubst law.symm
  rw [expSubst_mvLogOf (constantCoeff_subst_of_one normH t₀),← trans H] at rep
  obtain ⟨o',bounds,quadratic,mul⟩ :=
    physicalRamifiedUnit_inSeparatedChart P s cD strict place equiv H' o der rep
  have addD := hasIntegralAddition_of_integralEquiv Z ZD ψ φ cψ cφ ψφ (fun _ ↦ rfl) addition
  have coordsD (j) : ((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).subst ZD ∈ seriesToCp.range := by
    obtain ⟨J, read⟩ := coords j
    refine ⟨J.subst ψ, ?_⟩
    rw [seriesToCp, map_subst hψ]
    change (seriesToCp J).subst τ = _
    rw [read, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero z₀) (hψ.map _)]
  exact ⟨D,ZD,Mp,Mπ,killCompl e H',cL,inverse1,inverse2,cD,strict,place,equiv,mp,mpl,mps,mpe,piAct,pil,pis,pie,
    unitR,unitU,⟨⟨addD,frame.subst ψ cψ⟩,coordsD⟩,o',bounds,quadratic,mul⟩

/-- The integral quotient of the two physical multiplication readings on the chosen
place-separated chart. Modulo the full ideal `(P.d)` its exponents are multiples of
`P.d` in every coordinate. Both evaluations use the original normalized section. -/
theorem physicalCartierMultiplication (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let U := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
    let Z := (physicalRamifiedCartierUnit P s).choose_spec.choose
    ∃ Q : MvPowerSeries (P.Φ s) (valRingCp P.d), constantCoeff Q = 1 ∧
      seriesToCp Q * (U.subst Z) ^ (P.d ^ 2) =
        (rescale (fun _ ↦ (P.d : ℂ_[P.d])) U).subst Z ∧
      ∀ d : P.Φ s →₀ ℕ, (¬ ∃ e, d = P.d • e) → (P.d : valRingCp P.d) ∣ coeff d Q := by
  intro R U Z
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨⟨add, centered, u, section_eq, cube, double, _⟩, _⟩, _⟩ :=
      (physicalRamifiedCartierUnit P s).choose_spec.choose_spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hU, _⟩ := physicalAuxiliaryCMComparison P s
  change ∀ j, constantCoeff (Z j) = 0 at centered
  change u.val = U at section_eq
  change constantCoeff U = 1 at hU
  have one : constantCoeff u.val = 1 := section_eq ▸ hU
  obtain ⟨Q, reading, support⟩ := CubicalMultiplication.multiplication_of_cube Z centered
    (AuxPrimeRamified.three_le_d P) add u one cube double
  let v := CubicalMultiplication.multipleFrame Z centered u
  have eval (n : ℕ) : (v n).val = (rescale (fun _ ↦ (n : ℂ_[P.d])) U).subst Z := by
    rw [subst_rescale_eq _ (hasSubst_of_constantCoeff_zero centered), CubicalMultiplication.multipleFrame_val,
      section_eq]
    simp only [Nat.cast_smul_eq_nsmul]
  have atOne : (v 1).val = U.subst Z := by
    simpa only [Nat.cast_one, ← Pi.one_def, rescale_one, RingHom.id_apply] using eval 1
  have product : seriesToCp Q * (U.subst Z) ^ (P.d ^ 2) = (rescale (fun _ ↦ (P.d : ℂ_[P.d])) U).subst Z := by
    rw [← atOne, ← eval, reading]
    exact congrArg Units.val (div_mul_cancel (v P.d) (v 1 ^ (P.d ^ 2)))
  refine ⟨Q, ?_, product, support⟩
  apply Subtype.ext
  change constantCoeff (seriesToCp Q) = 1
  simpa only [map_mul, map_pow, Cubical.constantCoeff_subst_of_zero centered, constantCoeff_rescale_mv,
    show constantCoeff U = 1 from hU, one_pow, mul_one] using congrArg constantCoeff product

open New.Space ERH.GeometricSuppliers in
/-- On the chosen Cartier chart, the integral coefficient of the model's signed section
reads the vacuum in its original frame. Its coordinates have a two-sided inverse over
the valuation ring, including at the ramified auxiliary prime. Multiplication by that prime pulls
back this very coefficient by the integral series `Mp` and changes the frame by `Q`. -/
theorem physicalCartierVacuumMultiplication (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let Z := (physicalRamifiedCartierUnit P s).choose_spec.choose
    let Mp := (physicalRamifiedCartierUnit P s).choose_spec.choose_spec.choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let U := R.model.U.map α
    let S := R.integralVacuumSectionSeries.map (ringOfIntegersToValRingCp P.d)
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let y := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
    let sectionCoeff := (R.modelStage.principal.section i _ y).map α
    let W := stdSpace (P.E s) Unit
    let vacuum := (R.model.a • W.jetSeriesPi R.model.s_upper W.vacElem).map ιₚ
    let z (q : P.Φ s × Unit) := Z q.1
    let dz (q : P.Φ s × Unit) := (P.d : ℂ_[P.d]) • Z q.1
    ∃ (J : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)) (Q : MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ j, ((R.model.X j).map α).subst Z = seriesToCp (J j)) ∧
      (∀ j, constantCoeff (J j) = 0) ∧
      (∃ I : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d), (∀ j, constantCoeff (I j) = 0) ∧
        (∀ j, (J j).subst I = X j) ∧ (∀ j, (I j).subst J = X j)) ∧
      constantCoeff Q = 1 ∧ (∀ e, (¬ ∃ n, e = P.d • n) → (P.d : valRingCp P.d) ∣ coeff e Q) ∧
      sectionCoeff.subst z = seriesToCp (S.subst J) ∧
      sectionCoeff.subst dz = seriesToCp ((S.subst J).subst Mp) ∧
      vacuum.subst z = U.subst Z * seriesToCp (S.subst J) ∧
      vacuum.subst dz = seriesToCp Q * (U.subst Z) ^ (P.d ^ 2) * seriesToCp ((S.subst J).subst Mp) := by
  intro R Z Mp α U S i y sectionCoeff W vacuum z dz
  let T := (physicalRamifiedCartierUnit P s).choose
  obtain ⟨_, _, z₀, tz, zt, t₀, strict, _, _, mul, _, _, _, _, _, _, _, _, _, ⟨_, coords⟩, _⟩ :=
    (physicalRamifiedCartierUnit P s).choose_spec.choose_spec.choose_spec
  change ∀ j, ((R.model.X j).map α).subst Z ∈ seriesToCp.range at coords
  change ∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T j) = (seriesToCp (Mp j)).subst T at mul
  change ∀ j, (T j).subst Z = X j at tz
  change ∀ j, (Z j).subst T = X j at zt
  change ∀ j, constantCoeff (Z j) = 0 at z₀
  change ∀ j, constantCoeff (T j) = 0 at t₀
  choose J read using coords
  have hJ (j) : constantCoeff (J j) = 0 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp (J j)) = 0
    rw [read, Cubical.constantCoeff_subst_of_zero z₀, constantCoeff_map, R.model.hX₀, map_zero]
  have jT : jacobianMatrix T = 1 := by
    rw [← jacobianMatrix_X (σ := P.Φ s) (R := ℂ_[P.d])]
    ext i j
    exact strict i (Finsupp.single j 1) (by simp)
  have jZ : jacobianMatrix Z = 1 := by
    have h := jacobianMatrix_subst (h := Z) t₀
    rw [funext zt, jacobianMatrix_X, jT, Matrix.mul_one] at h
    exact h.symm
  have matrix_eq : (valRingCp P.d).subtype.mapMatrix (jacobianMatrix J) = α.mapMatrix (jacobianMatrix R.model.X) := by
    change (jacobianMatrix J).map _ = (jacobianMatrix R.model.X).map _
    rw [← jacobianMatrix_map, ← jacobianMatrix_map]
    change jacobianMatrix (fun j ↦ seriesToCp (J j)) = _
    rw [funext read, jacobianMatrix_subst z₀, jZ, Matrix.mul_one]
  obtain ⟨_, _, _, _, det⟩ := AuxPrimeBottom.physical_aux_primitive_jacobian_and_unit_det_at_d P s
  have unit : IsUnit (jacobianMatrix J).det := by
    apply isUnit_integer_iff_norm_eq_one.2
    change ‖(valRingCp P.d).subtype (jacobianMatrix J).det‖ = 1
    rw [RingHom.map_det, matrix_eq, ← RingHom.map_det]
    exact det
  have inverse := New.StageThetaUpper.exists_formalInverse_of_isUnit_linearPart J hJ unit
  have hM (j) : constantCoeff (Mp j) = 0 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp (Mp j)) = 0
    have eq := congrArg constantCoeff (mul j)
    simpa only [constantCoeff_rescale_mv, t₀, Cubical.constantCoeff_subst_of_zero t₀] using eq.symm
  let M (j) := seriesToCp (Mp j)
  let dZ (j) := (P.d : ℂ_[P.d]) • Z j
  have sd := hasSubst_of_constantCoeff_zero (show ∀ j, constantCoeff (dZ j) = 0 from
    fun j ↦ by simp [dZ, smul_eq_C_mul, z₀])
  have st := hasSubst_of_constantCoeff_zero t₀
  have sz := hasSubst_of_constantCoeff_zero z₀
  have sm := (hasSubst_of_constantCoeff_zero hM).map (valRingCp P.d).subtype
  have mat (j) : M j = (T j).subst dZ := by
    have h := congrArg (fun F : MvPowerSeries (P.Φ s) ℂ_[P.d] ↦ F.subst Z) (mul j)
    simpa only [subst_rescale_eq _ sz, subst_comp_subst_apply st sz, funext tz, subst_self, id_eq] using h.symm
  have acts (j) : (Z j).subst M = dZ j := by
    rw [funext mat, ← subst_comp_subst_apply st sd, zt, subst_X sd]
  have pull (F : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]) : (F.subst z).subst M = F.subst dz := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (fun q : P.Φ s × Unit ↦ z₀ q.1)) sm]
    exact congrArg F.subst (funext fun q ↦ acts q.1)
  have section_read : sectionCoeff.subst z = seriesToCp (S.subst J) :=
    modelStage_signedSection_in_integralChart P s P.d Z J z₀ hJ (fun j ↦ (read j).symm)
  have vacuum_read : U.subst Z * seriesToCp (S.subst J) = vacuum.subst z :=
    physicalVacuum_in_integralChart P s P.d Z J z₀ hJ (fun j ↦ (read j).symm)
  obtain ⟨Q, one, product, support⟩ := physicalCartierMultiplication P s
  change seriesToCp Q * (U.subst Z) ^ (P.d ^ 2) = (rescale (fun _ ↦ (P.d : ℂ_[P.d])) U).subst Z at product
  have coeff_pull : (seriesToCp (S.subst J)).subst M = seriesToCp ((S.subst J).subst Mp) :=
    (map_subst (hasSubst_of_constantCoeff_zero hM) _).symm
  refine ⟨J, Q, fun j ↦ (read j).symm, hJ, inverse, one, support, section_read, ?_, vacuum_read.symm, ?_⟩
  · rw [← pull, section_read, coeff_pull]
  · rw [← pull, ← vacuum_read, subst_mul sm, coeff_pull, subst_comp_subst_apply sz sm,
      funext acts, product, subst_rescale_eq _ sz]

end ERH.JointStageRealization
