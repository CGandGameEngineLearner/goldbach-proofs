import New.Reduction.PhysicalAuxiliaryInvariantDifferential
import New.Reduction.PhysicalAuxiliaryRamifiedDifferential

/-! # Coefficients of the ramified multiplication unit of the normalized physical section -/

noncomputable section

open New New.MarkedFrame NumberField MvPowerSeries Finset
open scoped Classical

namespace ERH.JointStageRealization

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- Integral changes of parameters, including projections to ramified coordinates, preserve
divisibility of the ordinary derivatives of a unit. -/
theorem ramified_derivative_dvd_subst {I J : Type} [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]
    {a : valRingCp p} {H : MvPowerSeries I (valRingCp p)} (dH : ∀ i, C a ∣ pderiv i H)
    {Y : I → MvPowerSeries J (valRingCp p)} (cy : ∀ i, constantCoeff (Y i) = 0) (j : J) :
    C a ∣ pderiv j (H.subst Y) := by
  have sub := hasSubst_of_constantCoeff_zero cy
  rw [New.pderiv_subst sub]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨B,eqn⟩ := dH i
  rw [eqn,subst_mul sub,subst_C,mul_assoc]
  exact dvd_mul_right _ _

/-- A derivative detects every coefficient outside the image of exponent multiplication by p.
In particular it detects every positive degree below p and every monomial of degree p+1. -/
theorem ramified_coeff_of_derivative_dvd {I : Type} {p : ℕ} [hp : Fact p.Prime]
    {a : valRingCp p} {H : MvPowerSeries I (valRingCp p)} (dH : ∀ i, C a ∣ pderiv i H)
    (d : I →₀ ℕ) (hd : ¬ p ∣ d.degree) : a ∣ coeff d H := by
  obtain ⟨i,hi⟩ : ∃ i, ¬p ∣ d i := by
    by_contra! hall
    exact hd (Finset.dvd_sum fun i _ ↦ hall i)
  let b := d - Finsupp.single i 1
  have pos : 1 ≤ d i := Nat.pos_of_ne_zero fun h ↦ hi (h ▸ dvd_zero p)
  have he : b + Finsupp.single i 1 = d := by
    ext j
    by_cases hj : j = i
    · subst j; simp [b, Nat.sub_add_cancel pos]
    · simp [b,hj]
  have bi : b i + 1 = d i := by simpa using DFunLike.congr_fun he i
  obtain ⟨G,hG⟩ := dH i
  have hc := congrArg (coeff b) hG
  rw [coeff_pderiv, he, ← Nat.cast_add_one,bi,coeff_C_mul] at hc
  have u : IsUnit (d i : valRingCp p) :=
    isUnit_integer_iff_norm_eq_one.2 ((hp.out.coprime_iff_not_dvd.2 hi).norm_natCast_eq_one ℂ_[p])
  exact u.dvd_mul_right.1 ⟨_,hc⟩

/-- The ordinary partial derivatives of the physical multiplication unit are all divisible by
the receiving auxiliary uniformizer. The CM chart, the multiplication-by-p series and its
finite height are chosen together with the unit and its identity at all scales. -/
theorem physicalRamifiedMultiplicationCoefficients (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let U := R.model.U.map α
    let F := rescale (fun j ↦ if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 1 else 0) (mvLogOf U)
    let V := AuxPrimeRamified.ramQ P s • F - rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) F
    ∃ (T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
      (Gp : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
      (H : MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ j, constantCoeff (T j) = 0) ∧
      (∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) ∧
      (∀ j, constantCoeff (Z j) = 0) ∧ (∀ j, (T j).subst Z = MvPowerSeries.X j) ∧
      (∀ j, (Z j).subst T = MvPowerSeries.X j) ∧
      (∀ b : 𝓞 (P.E s), ∀ j, ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun l ↦ ιₚ (Φ l (b : P.E s))) (T j) = (seriesToCp G).subst T) ∧
      (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T j) = (seriesToCp (Gp j)).subst T) ∧
      (let κ := IsLocalRing.ResidueField (valRingCp P.d)
       let res := IsLocalRing.residue (valRingCp P.d)
       FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Gp j).map res)) ∧
       Module.finrank κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Gp j).map res)) ≤
         P.d ^ AuxPrimeDieudonne.auxOrbitHeight P s) ∧
      ((CubicalMultiplication.HasIntegralAddition Z ∧ HasIntegralSignedFrame Z U) ∧
        ∀ j, ((R.model.X j).map α).subst Z ∈ seriesToCp.range) ∧
      constantCoeff H = 1 ∧
      (∀ i, C (auxPrimePiRam P.d) ∣ pderiv i H) ∧
      ∀ r : P.Φ s → ℂ_[P.d],
        rescale r V = mvLogOf ((seriesToCp H).subst (fun j ↦ rescale r (T j))) := by
  intro R α U F V
  obtain ⟨T,Z,J,H,⟨Gp,pmul,dim⟩,add,coord,t₀,z₀,t₁,tz,zt,cm,_,h₁,expV,sc⟩ :=
    physicalRamifiedMultiplicationChart P s
  refine ⟨T,Z,Gp,H,t₀,t₁,z₀,tz,zt,cm,pmul,dim,⟨add, fun j ↦ ⟨J j, (coord j).symm⟩⟩,h₁,?_,sc⟩
  intro i
  let π := AuxPrimeRamified.ramPi P s
  have sub := hasSubst_of_constantCoeff_zero z₀
  choose A hA using physicalRamifiedLieDifferential P s t₀ z₀ tz zt cm (fun j ↦ ⟨J j,(coord j).symm⟩)
  choose B hB using fun j ↦ integral_formalLog_derivative z₀ tz (strictInverseJacobian t₀ t₁ zt) add.1 i j
  change (expSubst V).subst Z = seriesToCp H at expV
  change ∀ j, (pderiv j V).subst Z = π • seriesToCp (A j) at hA
  have v₀ : constantCoeff V = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u₁,_,_⟩ := physicalAuxiliaryCMComparison P s
    change constantCoeff U = 1 at u₁
    simp [V,F,New.Raynaud.constantCoeff_rescale_mv,constantCoeff_mvLogOf u₁]
  let G := H * ∑ j, A j * B j
  have total : pderiv i (seriesToCp H) = π • seriesToCp G := by
    rw [← expV,New.pderiv_subst sub]
    simp only [deriv_exp_series v₀,subst_mul sub,expV,hA,← hB]
    simp only [G,map_mul,map_sum,Finset.mul_sum,Finset.smul_sum,mul_assoc,smul_mul_assoc,mul_smul_comm]
  apply C_dvd_iff_forall_dvd_coeff.2
  intro d
  apply (valRingCp.dvd_iff_norm_le _ _).2
  have hc := congrArg (coeff d) total
  change coeff d (pderiv i (MvPowerSeries.map _ H)) = _ at hc
  rw [← New.map_pderiv,coeff_map,coeff_smul] at hc
  change ‖((coeff d (pderiv i H) : valRingCp P.d) : ℂ_[P.d])‖ ≤ _
  rw [show ((coeff d (pderiv i H) : valRingCp P.d) : ℂ_[P.d]) = π * ((coeff d G : valRingCp P.d) : ℂ_[P.d]) from hc,
    norm_mul,norm_auxPrimePiRam,← AuxPrimeRamified.norm_ramPi P s]
  exact mul_le_of_le_one_right (norm_nonneg _) (coeff d G).property

end ERH.JointStageRealization
