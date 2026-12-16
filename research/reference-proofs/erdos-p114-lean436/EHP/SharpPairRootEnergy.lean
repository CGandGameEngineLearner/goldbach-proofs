module

public import EHP.AngularDiskSubstitution
public import EHP.EllipticResolventIdentity
public import EHP.EllipticPairSubstitution
public import EHP.EqualPairRootEnergy

@[expose] public section
noncomputable section

open Complex Real Set Metric MeasureTheory
open scoped ENNReal

namespace EHP

private theorem disk_integral_pair_section (t η σ y : ℝ) (ht : 0<t)
    (hη : ((1+t)/2)*η=(t-1)/2) (hσ : ((1+t)/2)*σ=Real.sqrt t)
    (hun : η^2+σ^2=1) (hy : 0<y) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z /
      (Real.cosh y-(η*z.re+σ*z.im)))) =
      ENNReal.ofReal (Real.pi*((1+t)/(2*t))) *
        ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (pairStripDensity t y θ) := by
  let f (z : ℂ) := (Real.cosh y-(η*z.re+σ*z.im))⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hh := lintegral_weighted_disk_angles f hf
  simp only [f,←div_eq_mul_inv] at hh
  rw [hh,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  have h := elliptic_resolvent_section t η σ y θ ht hη hσ hun hy hθ
  rw [ENNReal.ofReal_mul (p:=Real.pi*((1+t)/(2*t))) (by positivity)] at h
  simpa only [angularDiskPoint,mul_assoc] using h

private theorem pair_section_comparison (t y : ℝ) (ht : 0<t) (hy : 0<y) :
    (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (pairStripDensity 1 y θ)) ≤
      ENNReal.ofReal ((1+t)/(2*t))*(∫⁻ θ in Ioo (0:ℝ) Real.pi,
        ENNReal.ofReal (pairStripDensity t y θ)) := by
  let η := (t-1)/(1+t)
  let σ := 2*Real.sqrt t/(1+t)
  have h₁ : (1+t)/2*η=(t-1)/2 := by dsimp [η]; field_simp
  have h₂ : (1+t)/2*σ=Real.sqrt t := by dsimp [σ]; field_simp
  have hun : η^2+σ^2=1 := by
    dsimp only [η,σ]
    field_simp
    nlinarith only [Real.sq_sqrt ht.le]
  have hl := disk_integral_pair_section 1 0 1 y (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy
  norm_num only [zero_mul,one_mul,zero_add,show (1+(1:ℝ))/(2*1)=1 by norm_num,mul_one] at hl
  have h := disk_directional_resolvent_minimum (Real.cosh y) η σ (Real.one_lt_cosh.mpr hy.ne') hun
  rw [hl,disk_integral_pair_section t η σ y ht h₁ h₂ hun hy,
    ENNReal.ofReal_mul Real.pi_pos.le,mul_assoc] at h
  let πe := ENNReal.ofReal Real.pi
  have hπ : πe⁻¹*πe=1 := ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos))
    ENNReal.ofReal_ne_top
  have he := mul_le_mul_left h πe⁻¹
  rw [mul_comm _ πe⁻¹,mul_comm _ πe⁻¹,←mul_assoc,←mul_assoc,hπ,one_mul,one_mul] at he
  exact he

private theorem scaled_unit_pair_comparison (t : ℝ) (ht : 0<t) :
    weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![1,1] : Fin 2 → ℝ) ≤
      ENNReal.ofReal ((1+t)/(2*t))*weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
  let J (t y : ℝ) := ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (pairStripDensity t y θ)
  let m := ENNReal.ofReal ((1+t)/(2*t))
  have h : (∫⁻ y in Ioi (0:ℝ), J 1 y) ≤ ∫⁻ y in Ioi (0:ℝ), m*J t y := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    exact pair_section_comparison t y ht hy
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have hrep (q : ℝ) : weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![q,1] : Fin 2 → ℝ) =
      (ENNReal.ofReal Real.pi)⁻¹*(2*∫⁻ y in Ioi (0:ℝ), J q y) := by
    unfold weightedRootEnergy
    rw [←elliptic_pair_energy_integral q]
    rfl
  rw [hrep,hrep]
  change _≤m*_
  calc
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹*(2*(m*∫⁻ y in Ioi (0:ℝ), J t y)) := by gcongr
    _ = _ := by ring

theorem sharp_unit_pair_energy (t : ℝ) (ht : 0<t) :
    ENNReal.ofReal (2*equalPairConstant*t/(1+t)) ≤
      weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
  let m := (1+t)/(2*t)
  let a := 2*t/(1+t)
  have ha : 0<a := by dsimp [a]; positivity
  have ham : a*m=1 := by dsimp [a,m]; field_simp
  have he := scaled_unit_pair_comparison t ht
  have hv : (![1,1] : Fin 2 → ℝ)=fun _ => 1 := by funext j; fin_cases j <;> simp
  rw [hv,equal_pair_root_energy] at he
  simp only [zero_sub,norm_neg,norm_one,mul_one] at he
  change ENNReal.ofReal equalPairConstant≤ENNReal.ofReal m*_ at he
  calc
    _ = ENNReal.ofReal a*ENNReal.ofReal equalPairConstant := by
      rw [←ENNReal.ofReal_mul ha.le]; congr 1; dsimp only [a]; ring
    _ ≤ ENNReal.ofReal a*(ENNReal.ofReal m*_) := by gcongr
    _ = _ := by rw [←mul_assoc,←ENNReal.ofReal_mul ha.le,ham,ENNReal.ofReal_one,one_mul]

/-- Sharp two-atom comparison, including coincident support points. -/
theorem sharp_two_atom_root_energy (a b : ℝ) (ha : 0<a) (hb : 0<b) (v w : ℂ) :
    ENNReal.ofReal (2*equalPairConstant*(a*b/(a+b))*‖v-w‖) ≤
      weightedRootEnergy (![v,w] : Fin 2 → ℂ) (![a,b] : Fin 2 → ℝ) := by
  by_cases hw : v=w
  · subst w
    simp
  let t := a/b
  have ht : 0<t := div_pos ha hb
  let d := w-v
  have hd : d≠0 := sub_ne_zero.mpr (Ne.symm hw)
  have hdist : ‖v-w‖=‖d‖ := norm_sub_rev _ _
  have hvec : (![v,w] : Fin 2 → ℂ)=fun j => d*(![0,1] : Fin 2 → ℂ) j+v := by
    funext j; fin_cases j <;> simp [d]
  have hmass : (![a,b] : Fin 2 → ℝ)=fun j => b*(![t,1] : Fin 2 → ℝ) j := by
    funext j; fin_cases j <;> simp [t]; field_simp
  have hscale : b*(2*equalPairConstant*t/(1+t))=2*equalPairConstant*(a*b/(a+b)) := by
    dsimp only [t]
    field_simp [hb.ne',(add_pos ha hb).ne']; ring
  rw [hvec,hmass,weightedRootEnergy_affine _ _ d v hd,weightedRootEnergy_smul _ _ b hb.le,hdist]
  calc
    _ = ENNReal.ofReal ‖d‖*(ENNReal.ofReal b*ENNReal.ofReal (2*equalPairConstant*t/(1+t))) := by
      rw [←ENNReal.ofReal_mul hb.le,←ENNReal.ofReal_mul (norm_nonneg _),hscale,mul_comm]
    _ ≤ _ := by gcongr; exact sharp_unit_pair_energy t ht

end EHP
