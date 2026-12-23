import Mathlib.Analysis.MellinTransform
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletSeriesPerron

/- Uses verified Riesz kernel and Perron formula, @lfalive,
   commit 63694cc026ee238db56b4cfa543456bc7f453380, CI job_76a2ce82200826692c692933.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/63694cc026ee238db56b4cfa543456bc7f453380 -/
noncomputable section
open MeasureTheory Set Complex
open AnalyticNumberTheory.DirichletSeries
open scoped BigOperators

private abbrev phi (u : ℝ) : ℂ := ((max (1-u) 0 : ℝ) : ℂ)
private abbrev psi (u : ℝ) : ℂ := (((max (1-u) 0)^2/(2*u):ℝ):ℂ)
private abbrev zc (σ t : ℝ) : ℂ := (σ:ℂ)+(t:ℂ)*I
@[simp] private theorem zre (σ t : ℝ) : (zc σ t).re = σ := by simp [zc]
@[simp] private theorem zim (σ t : ℝ) : (zc σ t).im = t := by simp [zc]
private theorem denom1 (s : ℂ) : rieszDenom 1 s = s*(s+1) := by simp [rieszDenom,Finset.prod_range_succ]
private theorem denom2 (s : ℂ) : rieszDenom 2 (s-1) = (s-1)*s*(s+1) := by
  norm_num [rieszDenom,Finset.prod_range_succ]
  <;> ring <;> simp
private theorem neσ {s : ℂ} (h : 0 < s.re) : s ≠ 0 := by intro e; simp [e] at h
private theorem neσplus {s : ℂ} (h : 0 < s.re) : s+1 ≠ 0 :=
  neσ (by simp; linarith)
private theorem neσminus {s : ℂ} (h : 1 < s.re) : s-1 ≠ 0 :=
  neσ (by simp; linarith)

private theorem mellinCongr {f g : ℝ → ℂ} {s m : ℂ}
    (h : ∀ t : ℝ, 0 < t → f t = g t) (hf : HasMellin f s m) : HasMellin g s m := by
  refine ⟨?_,?_⟩
  · exact hf.1.congr_fun (fun t ht => by change (t:ℂ)^(s-1) • f t = (t:ℂ)^(s-1) • g t; rw [h t ht]) measurableSet_Ioi
  · calc
      mellin g s = mellin f s := setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [h t ht])
      _ = _ := hf.2

private theorem phiMellin (s : ℂ) (hs : 0 < s.re) :
    HasMellin phi s (s*(s+1))⁻¹ := by
  have h0 := hasMellin_one_Ioc hs
  have h1 := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have h := hasMellin_sub h0.1 h1.1
  rw [h0.2,h1.2] at h
  have he : 1/s-1/(s+1) = (s*(s+1))⁻¹ := by
    field_simp [neσ hs,neσplus hs]; ring
  rw [he] at h
  refine mellinCongr ?_ h
  intro t ht
  by_cases ht' : t ≤ 1
  · simp [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,ht'⟩),phi,
      max_eq_left (sub_nonneg.mpr ht')]
  · simp [indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun h => ht' h.2),phi,
      max_eq_right (by linarith : 1-t≤0)]

private theorem psiMellin (s : ℂ) (hs : 1 < s.re) :
    HasMellin psi s ((s-1)*s*(s+1))⁻¹ := by
  have hneg := hasMellin_cpow_Ioc (-1) (by simp; linarith : 0<s.re+(-1:ℂ).re)
  have h0 := hasMellin_one_Ioc (by linarith : 0<s.re)
  have h1 := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have ha := hasMellin_sub hneg.1 h0.1
  have hb := hasMellin_sub ha.1 h0.1
  have hc := hasMellin_add hb.1 h1.1
  have h := hasMellin_const_smul hc.1 (1/2:ℂ)
  rw [hc.2,hb.2,ha.2,hneg.2,h0.2,h1.2,smul_eq_mul] at h
  have he : (1/2:ℂ)*(1/(s+(-1))-1/s-1/s+1/(s+1)) = ((s-1)*s*(s+1))⁻¹ := by
    rw [←sub_eq_add_neg]
    field_simp [neσ (by linarith : 0<s.re),neσplus (by linarith : 0<s.re),neσminus hs]
    ring
  rw [he] at h
  refine mellinCongr ?_ h
  intro t ht
  by_cases ht' : t ≤ 1
  · simp only [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,ht'⟩),cpow_neg_one,cpow_one,smul_eq_mul,psi,max_eq_left (sub_nonneg.mpr ht')]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    ring
  · simp [indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun h => ht' h.2),psi,
      max_eq_right (by linarith : 1-t≤0)]

private theorem invInt (x : ℝ) (hx : 0 < x) (σ : ℝ) (F : ℂ → ℂ) :
    mellinInv σ F x⁻¹ = (1/(2*(Real.pi:ℂ))) *
      ∫ t : ℝ, (x:ℂ) ^ zc σ t * F (zc σ t) := by
  rw [mellinInv,Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (x:ℂ)⁻¹^(-zc σ t) • F (zc σ t) = (x:ℂ)^zc σ t * F (zc σ t)
  rw [smul_eq_mul,Complex.inv_cpow_ofReal_nonneg hx.le,Complex.cpow_neg,inv_inv]

private theorem phiInverse (σ : ℝ) (hσ : 0 < σ) :
    Complex.VerticalIntegrable (fun s : ℂ => (s*(s+1))⁻¹) σ ∧
    ∀ u : ℝ, 0 < u → mellinInv σ (fun s : ℂ => (s*(s+1))⁻¹) u = phi u := by
  constructor
  · simpa [Complex.VerticalIntegrable,denom1,one_div] using
      (integrable_cpow_div_rieszDenom (k := 1) (by decide) (y := 1) (by norm_num) hσ)
  · intro u hu
    have hi := invInt u⁻¹ (inv_pos.mpr hu) σ (fun s=> (s*(s+1))⁻¹)
    rw [inv_inv] at hi
    rw [hi]
    have eq : (1/(2*(Real.pi:ℂ))) * ∫ t : ℝ,
         ((u⁻¹:ℝ):ℂ)^zc σ t * ((zc σ t)*(zc σ t+1))⁻¹ =
         rieszKernel 1 u⁻¹ σ := by
      simp only [rieszKernel,denom1,div_eq_mul_inv,zc]
    rw [eq,rieszKernel_eq (by decide : 1 ≤ (1:ℕ)) (inv_pos.mpr hu) hσ]
    by_cases h : u ≤ 1
    · have h' : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr h
      simp [h',phi,max_eq_left (sub_nonneg.mpr h)]
    · have h' : ¬ 1 ≤ u⁻¹ := fun he => h ((one_le_inv₀ hu).mp he)
      simp [h',phi,max_eq_right (by linarith : 1-u ≤ 0)]

private theorem psiInverse (σ : ℝ) (hσ : 1 < σ) :
    Complex.VerticalIntegrable (fun s : ℂ => ((s-1)*s*(s+1))⁻¹) σ ∧
    ∀ u : ℝ, 0 < u → mellinInv σ (fun s : ℂ => ((s-1)*s*(s+1))⁻¹) u = psi u := by
  have hd : 0 < σ-1 := by linarith
  have eq (t : ℝ) : zc (σ-1) t = zc σ t-1 := by apply Complex.ext <;> simp
  constructor
  · have h := integrable_cpow_div_rieszDenom (k := 2) (by decide) (y := 1) (by norm_num) hd
    unfold Complex.VerticalIntegrable
    convert h using 1
    funext t
    change ((zc σ t-1)*zc σ t*(zc σ t+1))⁻¹ = (1:ℂ)^zc (σ-1) t / rieszDenom 2 (zc (σ-1) t)
    rw [eq,denom2,one_cpow,one_div]
  · intro u hu
    have hi := invInt u⁻¹ (inv_pos.mpr hu) σ (fun s=> ((s-1)*s*(s+1))⁻¹)
    rw [inv_inv] at hi
    rw [hi]
    have hsplit (t : ℝ) :
        ((u⁻¹:ℝ):ℂ)^zc σ t * ((zc σ t-1)*zc σ t*(zc σ t+1))⁻¹ =
          (u:ℂ)⁻¹ * (((u⁻¹:ℝ):ℂ)^zc (σ-1) t / rieszDenom 2 (zc (σ-1) t)) := by
      have hpow : ((u⁻¹:ℝ):ℂ)^zc σ t = ((u⁻¹:ℝ):ℂ) * ((u⁻¹:ℝ):ℂ)^(zc σ t-1) := by
        conv_lhs => rw [show zc σ t = 1+(zc σ t-1) by ring]
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hu.ne')),Complex.cpow_one]
      rw [eq,denom2,←Complex.ofReal_inv,hpow,div_eq_mul_inv]
      ring
    simp_rw [hsplit]
    rw [integral_const_mul,←mul_assoc,mul_comm (1/(2*(Real.pi:ℂ))) _,mul_assoc]
    change (u:ℂ)⁻¹ * rieszKernel 2 u⁻¹ (σ-1) = psi u
    rw [rieszKernel_eq (by decide : 1 ≤ (2:ℕ)) (inv_pos.mpr hu) hd]
    by_cases h : u ≤ 1
    · have h' : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr h
      simp [h',psi,max_eq_left (sub_nonneg.mpr h)]
      field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
    · have h' : ¬ 1 ≤ u⁻¹ := fun he => h ((one_le_inv₀ hu).mp he)
      simp [h',psi,max_eq_right (by linarith : 1-u ≤ 0)]

private theorem logSqBound (y : ℝ) (hy : 1 ≤ y) :
    Real.log y^2 ≤ 16*Real.sqrt y := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  let q := y^(1/4:ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hp _
  have hlog := Real.log_le_sub_one_of_pos hq
  rw [show q = y^(1/4:ℝ) from rfl,Real.log_rpow hp] at hlog
  have hle : Real.log y ≤ 4*q := by dsimp [q]; linarith
  have hsq := pow_le_pow_left₀ (Real.log_nonneg hy) hle 2
  have he : q^2 = Real.sqrt y := by
    dsimp [q]
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le,Real.sqrt_eq_rpow]
    norm_num
  calc
    _ ≤ (4*q)^2 := hsq
    _ = 16*q^2 := by ring
    _ = _ := by rw [he]

private theorem logTail (t : ℝ) (ht : 3 ≤ |t|) :
    (Real.log (3+|t|))^2 ≤ 32*Real.sqrt |t| := by
  have h := logSqBound (3+|t|) (by linarith)
  have hsq : Real.sqrt (3+|t|) ≤ 2*Real.sqrt |t| := calc
    _ ≤ Real.sqrt (4*|t|) := Real.sqrt_le_sqrt (by linarith)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4 = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  linarith

private theorem tailPower (t : ℝ) (ht : 0 < t) :
    Real.sqrt t / t^2 = t^(-3/2:ℝ) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub ht]
  norm_num

private theorem tailIntegral {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (F : ℝ → ℂ) (hcont : Continuous F)
    (hbound : ∀ t : ℝ, T < |t| → ‖F t‖ ≤ C * |t|^(-3/2:ℝ)) :
    Integrable F ∧
      ‖(∫ t : ℝ, F t) - (∫ t in (-T)..T, F t)‖ ≤ 4*C/Real.sqrt T := by
  have hp (t) (ht : t ∈ Ioi T) : ‖F t‖ ≤ C*t^(-3/2:ℝ) := by
    have ht' : 0 < t := hT.trans ht
    simpa [abs_of_pos ht'] using hbound t (by rwa [abs_of_pos ht'])
  have hm (t) (ht : t ∈ Ioi T) : ‖F (-t)‖ ≤ C*t^(-3/2:ℝ) := by
    have ht' : 0 < t := hT.trans ht
    simpa [abs_of_pos ht'] using hbound (-t) (by rwa [abs_neg,abs_of_pos ht'])
  have hI : IntegrableOn (fun t : ℝ => C*t^(-3/2:ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) hT).const_mul C
  have hintP : IntegrableOn F (Ioi T) := hI.mono' hcont.aestronglyMeasurable.restrict
    (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht using hp t ht)
  have hintM : IntegrableOn (fun t => F (-t)) (Ioi T) := hI.mono'
    (hcont.comp continuous_neg).aestronglyMeasurable.restrict
    (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht using hm t ht)
  have hpre : (fun t : ℝ => -t) ⁻¹' Iic (-T) = Ici T := by ext t; simp
  have hneg : IntegrableOn F (Iic (-T)) := by
    apply ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mp
    rw [hpre]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hintM
  have hmid : IntegrableOn F (Ioc (-T) T) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsets : (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T := by
    ext t
    simp only [mem_compl_iff,mem_Ioc,mem_union,mem_Iic,mem_Ioi]
    by_cases ht : t ≤ -T
    · simp [ht,not_lt.mpr ht]
    · simp [ht,lt_of_not_ge ht,not_le]
  have hcx : IntegrableOn F (Ioc (-T) T)ᶜ := by rw [hsets]; exact hneg.union hintP
  have hi : Integrable F := by
    rw [←integrableOn_univ,←union_compl_self (Ioc (-T) T)]
    exact hmid.union hcx
  have hval : ∫ t : ℝ in Ioi T, C*t^(-3/2:ℝ) = 2*C/Real.sqrt T := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) hT]
    rw [show (-3/2:ℝ)+1 = -(1/2) by norm_num,Real.rpow_neg hT.le,←Real.sqrt_eq_rpow]
    ring
  have hP : ‖∫ t : ℝ in Ioi T, F t‖ ≤ 2*C/Real.sqrt T := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [←hval]
    exact integral_mono_ae hintP.norm hI
      (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht using hp t ht)
  have hM : ‖∫ t : ℝ in Iic (-T), F t‖ ≤ 2*C/Real.sqrt T := by
    rw [←integral_comp_neg_Ioi T F]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [←hval]
    exact integral_mono_ae hintM.norm hI
      (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht using hm t ht)
  have hsplit := integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc hi
  rw [hsets,setIntegral_union (by
    rw [Set.disjoint_left]; intro t ht1 ht2
    have ha : t ≤ -T := ht1
    have hb : T < t := ht2
    linarith) measurableSet_Ioi hneg hintP,
    ←intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at hsplit
  have heq : (∫ t : ℝ, F t) - (∫ t in (-T)..T,F t) =
      (∫ t : ℝ in Iic (-T),F t)+(∫ t : ℝ in Ioi T,F t) := by
    rw [←hsplit]; ring
  refine ⟨hi,?_⟩
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add hM hP).trans_eq ?_)
  ring

private abbrev region (η : ℝ) : Set ℂ :=
  {s | 1-η/Real.log (3+|s.im|) ≤ s.re ∧ s.re ≤ 5/4}
private abbrev lsize (t : ℝ) := Real.log (3+|t|)
private theorem lsizePos (t : ℝ) : 0 < lsize t :=
  Real.log_pos (by change 1 < 3+|t|; linarith [abs_nonneg t])

private theorem contourEstimate (G : ℂ → ℂ) (η B : ℝ) (hη : 0 < η) (_hη1 : η ≤ 1/16)
    (hB : 0 < B) (hd : ∀ s ∈ region η, DifferentiableAt ℂ G s)
    (hb : ∀ s ∈ region η, ‖G s‖ ≤ B * (lsize s.im)^2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x T σ₀ σ₁ : ℝ),
      1 ≤ x → 3 ≤ T → 1 ≤ σ₀ → σ₀ ≤ 5/4 → 3/4 ≤ σ₁ → σ₁ ≤ σ₀ →
      1-η/Real.log (3+T) ≤ σ₁ →
      ‖mellinInv σ₀ (fun s : ℂ => G s/(s*(s+1))) x⁻¹‖ ≤
        K*((Real.log (3+T))^2*x^σ₁ + x^σ₀/Real.sqrt T) := by
  classical
  let iv (t : ℝ) : ℝ := (1+t^2)⁻¹
  have hiv : Integrable iv := by simpa [iv] using integrable_inv_sq_add (by norm_num : (0:ℝ)<1)
  let J := ∫ t : ℝ, iv t
  have hJ : 0 ≤ J := integral_nonneg fun t => by dsimp [iv]; positivity
  let K := (2*Real.pi)⁻¹*(2*B*J+192*B+1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,fun x T σ₀ σ₁ hx hT hσ₀ hσ₀' hσ₁ hσ₁' hband => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hT0 : 0 < T := by linarith
  have hs₁ : 0 < σ₁ := by linarith
  let H (s : ℂ) := (x:ℂ)^s * G s / (s*(s+1))
  let C := 32*B*x^σ₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hright (t : ℝ) : zc σ₀ t ∈ region η := by
    change 1-η/lsize (zc σ₀ t).im ≤ (zc σ₀ t).re ∧ (zc σ₀ t).re ≤ 5/4
    rw [zre,zim]
    exact ⟨(sub_le_self _ (div_nonneg hη.le (lsizePos t).le)).trans hσ₀,hσ₀'⟩
  have hIn (σ t : ℝ) (hσ : σ ∈ Icc σ₁ σ₀) (ht : t ∈ Icc (-T) T) : zc σ t ∈ region η := by
    have habs : |t| ≤ T := abs_le.mpr ht
    have hlog := Real.log_le_log (by linarith [abs_nonneg t] : 0<3+|t|) (by linarith : 3+|t|≤3+T)
    have hdiv := div_le_div_of_nonneg_left hη.le (lsizePos t) hlog
    change 1-η/lsize (zc σ t).im ≤ (zc σ t).re ∧ (zc σ t).re ≤ 5/4
    rw [zre,zim]
    exact ⟨(by linarith [hσ.1] : 1-η/lsize t ≤ σ),hσ.2.trans hσ₀'⟩
  have hDiff (s : ℂ) (hs : s ∈ region η) (hp : 0<s.re) : DifferentiableAt ℂ H s := by
    exact ((differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).mul
      (hd s hs)).div (differentiableAt_id.mul (differentiableAt_id.add_const (1:ℂ)))
        (mul_ne_zero (neσ hp) (neσplus hp))
  have hrCont : Continuous (fun t : ℝ => H (zc σ₀ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hDiff _ (hright t) (by simpa using zero_lt_one.trans_le hσ₀)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun t : ℝ => zc σ₀ t) t)
  have hbase (σ t : ℝ) (hσ : 0<σ) (hs : zc σ t ∈ region η) :
      ‖H (zc σ t)‖ ≤ B*(lsize t)^2*x^σ/(σ^2+t^2) := by
    have hG := hb (zc σ t) hs
    rw [zim] at hG
    have hden := norm_rieszDenom_ge (k := 1) (by decide) hσ t
    rw [denom1] at hden
    have hp : 0 < σ^2+t^2 := by positivity
    change ‖(x:ℂ)^zc σ t * G (zc σ t) / (zc σ t*(zc σ t+1))‖ ≤ _
    rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0,zre]
    calc
      _ ≤ (x^σ*(B*(lsize t)^2))/‖zc σ t*(zc σ t+1)‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity)) (norm_nonneg _)
      _ ≤ (x^σ*(B*(lsize t)^2))/(σ^2+t^2) := div_le_div_of_nonneg_left (by positivity) hp hden
      _ = _ := by ring
  have outer (σ t : ℝ) (hσ : 0<σ) (hle : σ≤σ₀) (hs : zc σ t ∈ region η) (ht : 3≤|t|) :
      ‖H (zc σ t)‖ ≤ C*|t|^(-3/2:ℝ) := by
    have htp : 0 < |t| := by linarith
    have hlog := logTail t ht
    change lsize t ^ 2 ≤ 32*Real.sqrt |t| at hlog
    have hxp := Real.rpow_le_rpow_of_exponent_le hx hle
    have hxB : B*(lsize t)^2*x^σ ≤ B*(32*Real.sqrt |t|)*x^σ₀ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hB.le) hxp (by positivity) (by positivity)
    calc
      _ ≤ B*(lsize t)^2*x^σ/(σ^2+t^2) := hbase σ t hσ hs
      _ ≤ B*(32*Real.sqrt |t|)*x^σ₀/(σ^2+t^2) :=
        div_le_div_of_nonneg_right hxB (by positivity)
      _ ≤ B*(32*Real.sqrt |t|)*x^σ₀/|t|^2 := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (by rw [sq_abs]; linarith [sq_nonneg σ])
      _ = C*(Real.sqrt |t| / |t|^2) := by dsimp [C]; ring
      _ = _ := by rw [tailPower _ htp]
  obtain ⟨hint,htail⟩ := tailIntegral hT0 hC (fun t => H (zc σ₀ t)) hrCont
    (fun t ht => outer σ₀ t (by linarith) le_rfl (hright t) (hT.trans ht.le))
  have hrect : DifferentiableOn ℂ H (Icc σ₁ σ₀ ×ℂ Icc (-T) T) := by
    intro s hs
    have he : zc s.re s.im = s := by apply Complex.ext <;> simp
    apply (hDiff s (by simpa only [he] using hIn s.re s.im hs.1 hs.2)
      (hs₁.trans_le hs.1.1)).differentiableWithinAt
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
    (zc σ₁ (-T)) (zc σ₀ T) (by
      simpa only [zre,zim,uIcc_of_le hσ₁',uIcc_of_le (by linarith : -T≤T)] using hrect)
  simp only [zre,zim,smul_eq_mul] at hr
  let V := ∫ t in (-T)..T, H (zc σ₁ t)
  let R := ∫ t in (-T)..T, H (zc σ₀ t)
  let U := ∫ σ in σ₁..σ₀, H (zc σ T)
  let D := ∫ σ in σ₁..σ₀, H (zc σ (-T))
  have hEq : I*R = I*V+U-D := by
    change (∫ σ in σ₁..σ₀,H (zc σ (-T))) -
      (∫ σ in σ₁..σ₀,H (zc σ T)) + I*R - I*V = 0 at hr
    linear_combination hr
  have hR : ‖R‖ ≤ ‖V‖+‖U‖+‖D‖ := by
    have e := norm_add_le (I*V) U
    rw [norm_mul,Complex.norm_I,one_mul] at e
    calc
      _ = ‖I*R‖ := by rw [norm_mul,Complex.norm_I,one_mul]
      _ ≤ _ := by rw [hEq]; linarith [norm_sub_le (I*V+U) D]
  have hcont := hrect.continuousOn
  have hvCont : ContinuousOn (fun t : ℝ => H (zc σ₁ t)) (Icc (-T) T) :=
    hcont.comp (by fun_prop) (fun t ht => by exact ⟨by simp [hσ₁'],by simpa using ht⟩)
  have huCont : ContinuousOn (fun σ : ℝ => H (zc σ T)) (Icc σ₁ σ₀) :=
    hcont.comp (by fun_prop) (fun σ hσ => by exact ⟨by simpa using hσ,by simp; linarith⟩)
  have hdCont : ContinuousOn (fun σ : ℝ => H (zc σ (-T))) (Icc σ₁ σ₀) :=
    hcont.comp (by fun_prop) (fun σ hσ => by exact ⟨by simpa using hσ,by simp; linarith⟩)
  let Cv := 2*B*(Real.log (3+T))^2*x^σ₁
  have hCv : 0 ≤ Cv := by dsimp [Cv]; positivity
  have hv (t) (ht : t ∈ Icc (-T) T) : ‖H (zc σ₁ t)‖ ≤ Cv*iv t := by
    have hlog := Real.log_le_log (by linarith [abs_nonneg t] : 0<3+|t|)
      (by linarith [abs_le.mpr ht] : 3+|t|≤3+T)
    have hsq := pow_le_pow_left₀ (lsizePos t).le hlog 2
    have hnum : B*(lsize t)^2*x^σ₁ ≤ B*(Real.log (3+T))^2*x^σ₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hB.le) (by positivity)
    have hden : (1+t^2)/2 ≤ σ₁^2+t^2 := by
      nlinarith [sq_nonneg t,mul_nonneg (sub_nonneg.mpr hσ₁) (by linarith : 0≤σ₁+3/4)]
    calc
      _ ≤ B*(lsize t)^2*x^σ₁/(σ₁^2+t^2) := hbase _ _ hs₁ (hIn _ _ ⟨le_rfl,hσ₁'⟩ ht)
      _ ≤ B*(Real.log (3+T))^2*x^σ₁/(σ₁^2+t^2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ B*(Real.log (3+T))^2*x^σ₁/((1+t^2)/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by dsimp [Cv,iv]; field_simp [show (1+t^2:ℝ) ≠ 0 by positivity]
  have hV : ‖V‖ ≤ Cv*J := by
    have hIv : IntervalIntegrable (fun t : ℝ => Cv*iv t) volume (-T) T :=
      (hiv.const_mul Cv).intervalIntegrable
    have hNv : IntervalIntegrable (fun t => ‖H (zc σ₁ t)‖) volume (-T) T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith : -T ≤ T)]; exact hvCont.norm
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t => H (zc σ₁ t)) (by linarith : -T≤T)
    have h2 := intervalIntegral.integral_mono_on (by linarith : -T≤T) hNv hIv hv
    rw [intervalIntegral.integral_const_mul] at h2
    have hJ' : ∫ t in (-T)..T, iv t ≤ J := by
      rw [intervalIntegral.integral_of_le (by linarith : -T≤T)]
      exact integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => by dsimp [iv]; positivity) hiv
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hJ' hCv))
  have hTp : T^(-3/2:ℝ) ≤ (Real.sqrt T)⁻¹ := calc
    _ ≤ T^(-(1/2):ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = _ := by rw [Real.rpow_neg hT0.le,Real.sqrt_eq_rpow]
  have hu (σ) (hσ : σ∈Icc σ₁ σ₀) : ‖H (zc σ T)‖ ≤ C/Real.sqrt T := by
    have h := outer σ T (hs₁.trans_le hσ.1) hσ.2
      (hIn σ T hσ ⟨by linarith,le_rfl⟩) (by rwa [abs_of_pos hT0])
    rw [abs_of_pos hT0] at h
    simpa [div_eq_mul_inv] using h.trans (mul_le_mul_of_nonneg_left hTp hC)
  have hbot (σ) (hσ : σ∈Icc σ₁ σ₀) : ‖H (zc σ (-T))‖ ≤ C/Real.sqrt T := by
    have h := outer σ (-T) (hs₁.trans_le hσ.1) hσ.2
      (hIn σ (-T) hσ ⟨le_rfl,by linarith⟩) (by rwa [abs_neg,abs_of_pos hT0])
    rw [abs_neg,abs_of_pos hT0] at h
    simpa [div_eq_mul_inv] using h.trans (mul_le_mul_of_nonneg_left hTp hC)
  have hwidth : σ₀-σ₁ ≤ 1 := by linarith
  have hU : ‖U‖ ≤ C/Real.sqrt T := by
    have hc : IntervalIntegrable (fun σ => ‖H (zc σ T)‖) volume σ₁ σ₀ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hσ₁']; exact huCont.norm
    refine (intervalIntegral.norm_integral_le_integral_norm hσ₁').trans ?_
    refine (intervalIntegral.integral_mono_on hσ₁' hc (by simp) hu).trans ?_
    simp only [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) hwidth
  have hD : ‖D‖ ≤ C/Real.sqrt T := by
    have hc : IntervalIntegrable (fun σ => ‖H (zc σ (-T))‖) volume σ₁ σ₀ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hσ₁']; exact hdCont.norm
    refine (intervalIntegral.norm_integral_le_integral_norm hσ₁').trans ?_
    refine (intervalIntegral.integral_mono_on hσ₁' hc (by simp) hbot).trans ?_
    simp only [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) hwidth
  have hTotal : ‖∫ t : ℝ,H (zc σ₀ t)‖ ≤ Cv*J+6*C/Real.sqrt T := by
    have h := norm_add_le ((∫ t : ℝ,H (zc σ₀ t))-R) R
    rw [sub_add_cancel] at h
    refine h.trans ((add_le_add htail (hR.trans (add_le_add (add_le_add hV hU) hD))).trans_eq ?_)
    ring
  rw [invInt x hx0 σ₀]
  have hIeq : (∫ t : ℝ, (x:ℂ)^zc σ₀ t * (G (zc σ₀ t)/(zc σ₀ t*(zc σ₀ t+1)))) =
      ∫ t : ℝ,H (zc σ₀ t) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp [H]
    ring
  rw [hIeq,norm_mul]
  have hcoef : ‖(1/(2*(Real.pi:ℂ)):ℂ)‖ = (2*Real.pi)⁻¹ := by
    simp [one_div,norm_mul,abs_of_pos Real.pi_pos]
  rw [hcoef]
  have h1 : 0 ≤ Real.log (3+T)^2*x^σ₁ := by positivity
  have h2 : 0 ≤ x^σ₀/Real.sqrt T := by positivity
  have hfinal : Cv*J+6*C/Real.sqrt T ≤
      (2*B*J+192*B+1)*(Real.log (3+T)^2*x^σ₁ + x^σ₀/Real.sqrt T) := by
    change 2*B*Real.log (3+T)^2*x^σ₁*J + 6*(32*B*x^σ₀)/Real.sqrt T ≤ _
    calc
      _ = (2*B*J)*(Real.log (3+T)^2*x^σ₁) + (192*B)*(x^σ₀/Real.sqrt T) := by ring
      _ ≤ (2*B*J+192*B+1)*(Real.log (3+T)^2*x^σ₁) +
          (2*B*J+192*B+1)*(x^σ₀/Real.sqrt T) := by
        have ha : 2*B*J ≤ 2*B*J+192*B+1 := by linarith
        have hb : 192*B ≤ 2*B*J+192*B+1 := by nlinarith [mul_nonneg hB.le hJ]
        have h1' := mul_le_mul_of_nonneg_right ha h1
        have h2' := mul_le_mul_of_nonneg_right hb h2
        linarith only [h1',h2']
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left (hTotal.trans hfinal) (by positivity)).trans_eq (by dsimp [K]; ring)

private abbrev coeff (a : ℕ → ℝ) (n : ℕ) : ℂ := (a n : ℂ)
private abbrev Aof (a : ℕ → ℝ) (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n
private abbrev Jof (a : ℕ → ℝ) (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n*(x-(n:ℝ))

private theorem jFormula (a : ℕ → ℝ) (hsum : ∀ s : ℂ, 1<s.re → LSeriesSummable (coeff a) s)
    (x σ : ℝ) (hx : 0<x) (hσ : 1<σ) :
    (Jof a x : ℂ) = (x:ℂ) * mellinInv σ (fun s => LSeries (coeff a) s / (s*(s+1))) x⁻¹ := by
  have h := riesz_perron_formula (a := coeff a) (k := 1) (by decide) hx (by linarith)
    (hsum (σ:ℂ) (by simpa))
  have hs (t : ℝ) :
      LSeries (coeff a) (zc σ t) * (x:ℂ)^(zc σ t+(1:ℕ)) / rieszDenom 1 (zc σ t) =
      (x:ℂ) * ((x:ℂ)^zc σ t * (LSeries (coeff a) (zc σ t)/(zc σ t*(zc σ t+1)))) := by
    rw [denom1,Nat.cast_one,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.cpow_one]
    ring
  have h' : (1/(2*(Real.pi:ℂ))) *
      (∫ t : ℝ, LSeries (coeff a) (zc σ t) * (x:ℂ)^(zc σ t+(1:ℕ)) / rieszDenom 1 (zc σ t)) =
      (Jof a x : ℂ) := by
    rw [h]
    push_cast
    simp [Jof,coeff]
  rw [←h',invInt x hx σ]
  simp_rw [hs]
  rw [integral_const_mul]
  ring

private theorem aMono (a : ℕ → ℝ) (ha : ∀ n, 0≤a n) {x y : ℝ} (h : x≤y) :
    Aof a x ≤ Aof a y :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun n hn => by
      rw [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1,hn.2.trans (Nat.floor_mono h)⟩) (fun n _ _ => ha n)

private theorem jDiff (a : ℕ → ℝ) (ha : ∀ n, 0≤a n) (x h : ℝ) (hh : 0<h) (hhx : h<x) :
    (Jof a x - Jof a (x-h))/h ≤ Aof a x ∧ Aof a x ≤ (Jof a (x+h)-Jof a x)/h := by
  have hx : 0≤x := by linarith
  have hxm : 0≤x-h := by linarith
  have hxp : 0≤x+h := by linarith
  let S := Finset.Icc 1 ⌊x⌋₊
  let Sm := Finset.Icc 1 ⌊x-h⌋₊
  let Sp := Finset.Icc 1 ⌊x+h⌋₊
  have hm : Sm ⊆ S := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1,hn.2.trans (Nat.floor_mono (by linarith))⟩
  have hp : S ⊆ Sp := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1,hn.2.trans (Nat.floor_mono (by linarith))⟩
  have hminus : ∑ n ∈ S, a n*(x-h-(n:ℝ)) ≤ ∑ n ∈ Sm, a n*(x-h-(n:ℝ)) := by
    have hle : ∑ n ∈ Sm, -(a n*(x-h-(n:ℝ))) ≤ ∑ n ∈ S, -(a n*(x-h-(n:ℝ))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hm
      intro n hn hnm
      have hs := Finset.mem_Icc.mp hn
      have hn' : ¬ n ≤ ⌊x-h⌋₊ := fun h => hnm (Finset.mem_Icc.mpr ⟨hs.1,h⟩)
      have hlt : x-h < (n:ℝ) := lt_of_not_ge fun h => hn' ((Nat.le_floor_iff hxm).mpr h)
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (ha n) (by linarith))
    simpa only [Finset.sum_neg_distrib,neg_le_neg_iff] using hle
  have hplus : ∑ n ∈ S, a n*(x+h-(n:ℝ)) ≤ ∑ n ∈ Sp, a n*(x+h-(n:ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hp
    intro n hn _
    have hn' : (n:ℝ) ≤ x+h := (Nat.le_floor_iff hxp).mp (Finset.mem_Icc.mp hn).2
    exact mul_nonneg (ha n) (by linarith)
  have heM : (∑ n ∈ S, a n*(x-h-(n:ℝ))) = Jof a x - h*Aof a x := by
    dsimp [Jof,Aof,S]
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have heP : (∑ n ∈ S, a n*(x+h-(n:ℝ))) = Jof a x + h*Aof a x := by
    dsimp [Jof,Aof,S]
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [heM] at hminus
  rw [heP] at hplus
  refine ⟨(div_le_iff₀ hh).mpr ?_,(le_div_iff₀ hh).mpr ?_⟩
  · change Jof a x-h*Aof a x ≤ Jof a (x-h) at hminus
    linarith
  · change Jof a x+h*Aof a x ≤ Jof a (x+h) at hplus
    linarith

private theorem jDecompose (a : ℕ → ℝ) (hsum : ∀ s : ℂ, 1<s.re → LSeriesSummable (coeff a) s)
    (G : ℂ → ℂ) (r : ℝ)
    (hG : ∀ s : ℂ, 1<s.re → s.re≤5/4 → LSeries (coeff a) s = G s + (r:ℂ)/(s-1))
    (x σ : ℝ) (hx : 1≤x) (hσ : 1<σ) (hσ' : σ≤5/4) :
    ((Jof a x-r*(x-1)^2/2 : ℝ):ℂ) =
      (x:ℂ)*mellinInv σ (fun s => G s/(s*(s+1))) x⁻¹ := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  let Q (s : ℂ) := ((s-1)*s*(s+1))⁻¹
  let L (t : ℝ) := (x:ℂ)^zc σ t * (LSeries (coeff a) (zc σ t)/(zc σ t*(zc σ t+1)))
  let P (t : ℝ) := (x:ℂ)^zc σ t * Q (zc σ t)
  let F (t : ℝ) := (x:ℂ)^zc σ t * (G (zc σ t)/(zc σ t*(zc σ t+1)))
  have hL : Integrable L := by
    have h := (integrable_LSeries_riesz (a := coeff a) (k := 1) (by decide) hx0
      (by linarith) (hsum (σ:ℂ) (by simpa))).const_mul ((x:ℂ)⁻¹)
    refine h.congr (ae_of_all _ fun t => ?_)
    change (x:ℂ)⁻¹ * (LSeries (coeff a) (zc σ t)*(x:ℂ)^(zc σ t+(1:ℕ)) /
      rieszDenom 1 (zc σ t)) = L t
    rw [denom1,Nat.cast_one,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),Complex.cpow_one]
    dsimp [L]
    rw [div_eq_mul_inv,div_eq_mul_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hx0.ne']
  have hP : Integrable P := by
    have h := (integrable_cpow_div_rieszDenom (k := 2) (by decide) hx0 (c := σ-1)
      (by linarith)).const_mul (x:ℂ)
    refine h.congr (ae_of_all _ fun t => ?_)
    change (x:ℂ) * ((x:ℂ)^zc (σ-1) t / rieszDenom 2 (zc (σ-1) t)) = P t
    have e : zc (σ-1) t = zc σ t-1 := by apply Complex.ext <;> simp
    rw [e,denom2]
    have hp : (x:ℂ)^zc σ t = (x:ℂ)*(x:ℂ)^(zc σ t-1) := by
      conv_lhs => rw [show zc σ t = 1+(zc σ t-1) by ring]
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),Complex.cpow_one]
    dsimp [P,Q]
    rw [hp,div_eq_mul_inv]
    ring
  have heq (t) : L t = F t + (r:ℂ)*P t := by
    dsimp [L,F,P,Q]
    rw [hG (zc σ t) (by simpa using hσ) (by simpa using hσ')]
    have hs1 : zc σ t - 1 ≠ 0 := neσminus (by simpa using hσ)
    have hs0 : zc σ t ≠ 0 := neσ (by simp; linarith)
    have hs2 : zc σ t+1 ≠ 0 := neσplus (by simp; linarith)
    field_simp [hs0,hs1,hs2]
  have hF : Integrable F := by
    refine (hL.sub (hP.const_mul (r:ℂ))).congr (ae_of_all _ fun t => ?_)
    change L t-(r:ℂ)*P t=F t
    rw [heq]; ring
  have hsplit : mellinInv σ (fun s => LSeries (coeff a) s/(s*(s+1))) x⁻¹ =
      mellinInv σ (fun s => G s/(s*(s+1))) x⁻¹ + (r:ℂ)*mellinInv σ Q x⁻¹ := by
    rw [invInt x hx0 σ,invInt x hx0 σ,invInt x hx0 σ]
    change 1/(2*(Real.pi:ℂ)) * (∫ t : ℝ,L t) =
      1/(2*(Real.pi:ℂ)) * (∫ t : ℝ,F t) + (r:ℂ)*(1/(2*(Real.pi:ℂ))*(∫ t : ℝ,P t))
    simp_rw [heq]
    rw [integral_add hF (hP.const_mul (r:ℂ)),integral_const_mul]
    ring
  have hpsi := (psiInverse σ hσ).2 x⁻¹ (inv_pos.mpr hx0)
  have hψ : psi x⁻¹ = (((x-1)^2/(2*x):ℝ):ℂ) := by
    unfold psi
    rw [max_eq_left (sub_nonneg.mpr ((inv_le_one₀ hx0).mpr hx))]
    congr 1
    field_simp [hx0.ne']
  rw [hψ] at hpsi
  rw [Complex.ofReal_sub,jFormula a hsum x σ hx0 hσ,hsplit]
  change _ * (_ + (r:ℂ)*mellinInv σ Q x⁻¹) - _ = _
  change mellinInv σ Q x⁻¹ = _ at hpsi
  rw [hpsi]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hx0.ne']
  ring

private theorem log3Lower : (2/3:ℝ) ≤ Real.log 3 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)
  norm_num at h
  linarith

private theorem wHalf {x : ℝ} (hx : 3≤x) : 1/2 ≤ Real.sqrt (Real.log x) := by
  have h := log3Lower.trans (Real.log_le_log (by norm_num) hx)
  calc
    _ = Real.sqrt ((1/2:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

private theorem squareExpAbsorb {k w : ℝ} (hk : 0<k) (hw : 0≤w) :
    w^2 * Real.exp (-4*k*w) ≤ k⁻¹^2*Real.exp (-2*k*w) := by
  have hh := Real.add_one_le_exp (k*w)
  have hw' : w ≤ k⁻¹*Real.exp (k*w) := by
    rw [mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ hk).mpr (by nlinarith only [hh])
  have hsq := pow_le_pow_left₀ hw hw' 2
  calc
    _ ≤ (k⁻¹*Real.exp (k*w))^2*Real.exp (-4*k*w) :=
      mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
    _ = k⁻¹^2*Real.exp (-2*k*w) := by
      rw [mul_pow,←Real.exp_nat_mul, mul_assoc,←Real.exp_add]
      norm_num
      ring_nf <;> simp

private theorem jExp (a : ℕ → ℝ) (hsum : ∀ s : ℂ, 1<s.re → LSeriesSummable (coeff a) s)
    (G : ℂ → ℂ) (r η B : ℝ) (hr : 0≤r) (hη : 0<η) (hη1 : η≤1/16) (hB : 0<B)
    (hd : ∀ s ∈ region η, DifferentiableAt ℂ G s)
    (hb : ∀ s ∈ region η, ‖G s‖ ≤ B * lsize s.im ^ 2)
    (hG : ∀ s : ℂ, 1<s.re → s.re≤5/4 → LSeries (coeff a) s = G s + (r:ℂ)/(s-1)) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧ ∀ x : ℝ, 3≤x →
      |Jof a x-r*x^2/2| ≤ K*x^2*Real.exp (-2*k*Real.sqrt (Real.log x)) := by
  obtain ⟨K,hK,hEst⟩ := contourEstimate G η B hη hη1 hB hd hb
  let k := η/44
  let C := 121*k⁻¹^2 + Real.exp (1/8)
  have hk : 0<k := by dsimp [k]; positivity
  have hk1 : k ≤ 1/32 := by dsimp [k]; linarith
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨k,K*C+r,hk,by positivity,fun x hx => ?_⟩
  let l := Real.log x
  let w := Real.sqrt l
  have hx0 : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hl : 2/3≤l := log3Lower.trans (Real.log_le_log (by norm_num) hx)
  have hl0 : 0<l := by linarith
  have hw : 1/2≤w := wHalf hx
  have hw0 : 0<w := by linarith
  have hw2 : w^2=l := Real.sq_sqrt hl0.le
  let T := 3*Real.exp w
  let σ₀ := 1+1/(8*l)
  let σ₁ := 1-η/(11*w)
  have hexp : 1≤Real.exp w := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr hw0.le
  have hT : 3≤T := by dsimp [T]; linarith
  have hT0 : 0<T := by linarith
  have hσ₀ : 1<σ₀ := by
    change 1<1+1/(8*l)
    linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : 0<8*l)]
  have hσ₀' : σ₀≤5/4 := by
    have h : (1:ℝ)/(8*l)≤1/4 := (div_le_iff₀ (by positivity : 0<8*l)).mpr (by linarith)
    dsimp [σ₀]; linarith
  have hσ₁b : η/(11*w)≤1/4 := (div_le_iff₀ (by positivity : 0<11*w)).mpr (by linarith)
  have hσ₁ : 3/4≤σ₁ := by dsimp [σ₁]; linarith
  have hσ₁' : σ₁≤σ₀ := by dsimp [σ₁]; linarith [div_pos hη (by positivity : 0<11*w)]
  have hlogT0 : 0<Real.log (3+T) := Real.log_pos (by linarith)
  have hlogT : Real.log (3+T) ≤ 11*w := calc
    _ ≤ Real.log (6*Real.exp w) := Real.log_le_log (by linarith)
      (by dsimp [T]; linarith)
    _ = Real.log 6+w := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have hband : 1-η/Real.log (3+T) ≤ σ₁ := by
    have h := div_le_div_of_nonneg_left hη.le hlogT0 hlogT
    dsimp [σ₁]; linarith
  have hp₀ : x^σ₀ = x*Real.exp (1/8) := calc
    _ = Real.exp (l*σ₀) := Real.rpow_def_of_pos hx0 _
    _ = Real.exp (l+1/8) := by congr 1; dsimp [σ₀]; field_simp [hl0.ne']
    _ = _ := by rw [Real.exp_add]; congr 1; exact Real.exp_log hx0
  have hp₁ : x^σ₁ = x*Real.exp (-4*k*w) := calc
    _ = Real.exp (l*σ₁) := Real.rpow_def_of_pos hx0 _
    _ = Real.exp (l+(-4*k*w)) := by
      congr 1
      dsimp [σ₁,k]
      rw [←hw2]
      field_simp [hw0.ne']
      ring
    _ = _ := by rw [Real.exp_add]; congr 1; exact Real.exp_log hx0
  have hSQ := pow_le_pow_left₀ hlogT0.le hlogT 2
  have hmain : (Real.log (3+T))^2*x^σ₁ ≤ 121*k⁻¹^2*x*Real.exp (-2*k*w) := calc
    _ ≤ (11*w)^2*x^σ₁ := mul_le_mul_of_nonneg_right hSQ (by positivity)
    _ = 121*x*(w^2*Real.exp (-4*k*w)) := by rw [hp₁]; ring
    _ ≤ 121*x*(k⁻¹^2*Real.exp (-2*k*w)) :=
      mul_le_mul_of_nonneg_left (squareExpAbsorb hk hw0.le) (by positivity)
    _ = _ := by ring
  have hroot : Real.exp (w/2) ≤ Real.sqrt T := calc
    _ = Real.sqrt (Real.exp w) := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]; ring_nf
    _ ≤ _ := Real.sqrt_le_sqrt (by dsimp [T]; linarith)
  have htail : x^σ₀/Real.sqrt T ≤ Real.exp (1/8)*x*Real.exp (-2*k*w) := calc
    _ ≤ x^σ₀/Real.exp (w/2) := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hroot
    _ = Real.exp (1/8)*x*Real.exp (-w/2) := by rw [hp₀,show -w/2 = -(w/2) by ring,Real.exp_neg]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hw0.le (by linarith : 0≤1/2-2*k)])) (by positivity)
  have hsumB : (Real.log (3+T))^2*x^σ₁ + x^σ₀/Real.sqrt T ≤ C*x*Real.exp (-2*k*w) := by
    refine (add_le_add hmain htail).trans_eq ?_
    dsimp [C]; ring
  have hEst' := hEst x T σ₀ σ₁ hx1 hT hσ₀.le hσ₀' hσ₁ hσ₁' hband
  have hDecomp := jDecompose a hsum G r hG x σ₀ hx1 hσ₀ hσ₀'
  have hJ : |Jof a x-r*(x-1)^2/2| ≤ (K*C)*x^2*Real.exp (-2*k*w) := calc
    _ = ‖((Jof a x-r*(x-1)^2/2 : ℝ):ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ = x*‖mellinInv σ₀ (fun s => G s/(s*(s+1))) x⁻¹‖ := by
      rw [hDecomp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
    _ ≤ x*(K*((Real.log (3+T))^2*x^σ₁ + x^σ₀/Real.sqrt T)) :=
       mul_le_mul_of_nonneg_left hEst' hx0.le
    _ ≤ x*(K*(C*x*Real.exp (-2*k*w))) :=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumB hK.le) hx0.le
    _ = _ := by ring
  have hLin : x ≤ x^2*Real.exp (-2*k*w) := by
    have hE : 1 ≤ x*Real.exp (-2*k*w) := calc
      _ = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (l+(-2*k*w)) := Real.exp_le_exp.mpr (by
        rw [←hw2]
        nlinarith [mul_nonneg hw0.le (by linarith : 0≤w-2*k)])
      _ = _ := by rw [Real.exp_add]; congr 1; exact Real.exp_log hx0
    have h := mul_le_mul_of_nonneg_left hE hx0.le
    simpa [pow_two,mul_assoc] using h
  have hMain : |r*(x-1)^2/2-r*x^2/2| ≤ r*x := by
    rw [show r*(x-1)^2/2-r*x^2/2 = -(r*(x-1/2)) by ring,abs_neg,
      abs_of_nonneg (mul_nonneg hr (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hr
  calc
    _ = |(Jof a x-r*(x-1)^2/2)+(r*(x-1)^2/2-r*x^2/2)| := by ring_nf
    _ ≤ |Jof a x-r*(x-1)^2/2|+|r*(x-1)^2/2-r*x^2/2| := abs_add_le ..
    _ ≤ (K*C)*x^2*Real.exp (-2*k*w)+r*x := add_le_add hJ hMain
    _ ≤ (K*C)*x^2*Real.exp (-2*k*w)+r*(x^2*Real.exp (-2*k*w)) := by
      have h := mul_le_mul_of_nonneg_left hLin hr
      linarith only [h]
    _ = _ := by ring

private theorem aExp (a : ℕ → ℝ) (ha : ∀ n, 0≤a n) (r : ℝ) (hr : 0≤r)
    (k K : ℝ) (hk : 0<k) (hK : 0<K)
    (hj : ∀ x : ℝ, 3≤x → |Jof a x-r*x^2/2| ≤ K*x^2*Real.exp (-2*k*Real.sqrt (Real.log x))) :
    ∃ c K' : ℝ, 0<c ∧ 0<K' ∧ ∀ x : ℝ, 3≤x →
      |Jof a x-r*x^2/2| ≤ K'*x^2*Real.exp (-2*c*Real.sqrt (Real.log x)) ∧
      |Aof a x-r*x| ≤ K'*x*Real.exp (-c*Real.sqrt (Real.log x)) := by
  let c := k/4
  have hc : 0<c := by dsimp [c]; positivity
  let small := (Aof a 6+6*r)/(3*Real.exp (-c*Real.sqrt (Real.log 6)))
  have hApos (x) : 0≤Aof a x := Finset.sum_nonneg (fun _ _ => ha _)
  have hsmall : 0≤small := div_nonneg (add_nonneg (hApos 6) (by positivity)) (by positivity)
  let K' := K+r/4+16*K+small+1
  have hK' : 0<K' := by dsimp [K']; positivity
  have hKle : K≤K' := by dsimp [K']; linarith
  have hKle' : r/4+16*K≤K' := by dsimp [K']; linarith
  have hsmallle : small≤K' := by dsimp [K']; linarith
  refine ⟨c,K',hc,hK',fun x hx => ?_⟩
  let w := Real.sqrt (Real.log x)
  have hw : 0≤w := Real.sqrt_nonneg _
  have hx0 : 0<x := by linarith
  constructor
  · refine (hj x hx).trans ?_
    have hExp : Real.exp (-2*k*w) ≤ Real.exp (-2*c*w) :=
      Real.exp_le_exp.mpr (by dsimp [c]; nlinarith only [mul_nonneg hk.le hw])
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKle (sq_nonneg x)) hExp
      (Real.exp_nonneg _) (by positivity)
  · by_cases hx6 : 6≤x
    · let h := x/2*Real.exp (-c*w)
      have hh : 0<h := by dsimp [h]; positivity
      have hh' : h≤x/2 := by
        dsimp [h]
        exact mul_le_of_le_one_right (by positivity)
          (by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hw))
      have hhx : h<x := hh'.trans_lt (by linarith)
      have hxm : 3≤x-h := by linarith
      have hxp : 3≤x+h := by linarith
      have h0 := jDiff a ha x h hh hhx
      have hl : 0≤Real.log x := Real.log_nonneg (by linarith)
      have hw2 : w^2=Real.log x := Real.sq_sqrt hl
      have hlog2 : 2*Real.log 2 ≤ Real.log x := by
        have h12 := Real.log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : 2*2≤x)
        rw [Real.log_mul (by norm_num) (by norm_num)] at h12
        linarith
      have hlogm : Real.log x /2 ≤ Real.log (x-h) := by
        have h1 := Real.log_le_log (by positivity : 0<x/2) (by linarith : x/2≤x-h)
        rw [Real.log_div hx0.ne' (by norm_num : (2:ℝ)≠0)] at h1
        linarith
      have hmW : w/2 ≤ Real.sqrt (Real.log (x-h)) := by
        calc
          _ = Real.sqrt ((w/2)^2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ _ := Real.sqrt_le_sqrt (by rw [div_pow,hw2]; linarith)
      have hpW : w ≤ Real.sqrt (Real.log (x+h)) :=
        Real.sqrt_le_sqrt (Real.log_le_log hx0 (by linarith))
      let Q := 4*K*x^2*Real.exp (-k*w)
      have hQ : 0≤Q := by dsimp [Q]; positivity
      have hBound (y : ℝ) (hy : 3≤y) (hyx : y≤2*x) (hyw : w/2≤Real.sqrt (Real.log y)) :
          |Jof a y-r*y^2/2| ≤ Q := by
        have hy0 : 0≤y := by linarith
        have hSq := pow_le_pow_left₀ hy0 hyx 2
        have hEx : Real.exp (-2*k*Real.sqrt (Real.log y)) ≤ Real.exp (-k*w) :=
          Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hk.le (sub_nonneg.mpr hyw)])
        calc
          _ ≤ K*y^2*Real.exp (-2*k*Real.sqrt (Real.log y)) := hj y hy
          _ ≤ K*(2*x)^2*Real.exp (-k*w) := mul_le_mul
            (mul_le_mul_of_nonneg_left hSq hK.le) hEx (Real.exp_nonneg _) (by positivity)
          _ = _ := by dsimp [Q]; ring
      have hxErr := abs_le.mp (hBound x hx (by linarith) (by linarith))
      have hmErr := abs_le.mp (hBound (x-h) hxm (by linarith) hmW)
      have hpErr := abs_le.mp (hBound (x+h) hxp (by linarith) (by linarith))
      have hL := (div_le_iff₀ hh).mp h0.1
      have hU := (le_div_iff₀ hh).mp h0.2
      have hlow : r*x-r*h/2-2*Q/h≤Aof a x := by
        apply le_of_mul_le_mul_right _ hh
        have e : (r*x-r*h/2-2*Q/h)*h = r*x^2/2-r*(x-h)^2/2-2*Q := by
          field_simp [hh.ne']; ring
        rw [e]
        linarith only [hL,hxErr.1,hmErr.2]
      have hupp : Aof a x ≤ r*x+r*h/2+2*Q/h := by
        apply le_of_mul_le_mul_right _ hh
        have e : (r*x+r*h/2+2*Q/h)*h = r*(x+h)^2/2-r*x^2/2+2*Q := by
          field_simp [hh.ne']; ring
        rw [e]
        linarith only [hU,hpErr.2,hxErr.1]
      have herr : |Aof a x-r*x| ≤ r*h/2+2*Q/h := by
        apply abs_le.mpr
        constructor <;> linarith
      have e₁ : r*h/2 = (r/4)*x*Real.exp (-c*w) := by dsimp [h]; ring
      have e₂ : 2*Q/h ≤ (16*K)*x*Real.exp (-c*w) := calc
        _ = (16*K)*x*(Real.exp (-k*w)/Real.exp (-c*w)) := by
          dsimp [Q,h]
          field_simp [hx0.ne',Real.exp_ne_zero _]
          ring
        _ = (16*K)*x*Real.exp (-k*w+c*w) := by rw [←Real.exp_sub]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp [c]; nlinarith only [mul_nonneg hk.le hw]))
          (by positivity)
      refine herr.trans ?_
      rw [e₁]
      calc
        _ ≤ (r/4)*x*Real.exp (-c*w)+(16*K)*x*Real.exp (-c*w) := add_le_add le_rfl e₂
        _ = (r/4+16*K)*x*Real.exp (-c*w) := by ring
        _ ≤ K'*x*Real.exp (-c*w) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKle' hx0.le) (Real.exp_nonneg _)
    · have hA := aMono a ha (le_of_not_ge hx6)
      have hBound : |Aof a x-r*x| ≤ Aof a 6+6*r := by
        calc
          _ ≤ |Aof a x|+|r*x| := abs_sub _ _
          _ = Aof a x+r*x := by rw [abs_of_nonneg (hApos _),abs_of_nonneg (mul_nonneg hr hx0.le)]
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left (le_of_not_ge hx6) hr
            nlinarith
      have hW : w ≤ Real.sqrt (Real.log 6) :=
        Real.sqrt_le_sqrt (Real.log_le_log hx0 (le_of_not_ge hx6))
      have hE : Real.exp (-c*Real.sqrt (Real.log 6)) ≤ Real.exp (-c*w) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hW)])
      have hX : 3*Real.exp (-c*Real.sqrt (Real.log 6)) ≤ x*Real.exp (-c*w) :=
        mul_le_mul hx hE (Real.exp_nonneg _) hx0.le
      calc
        _ ≤ Aof a 6+6*r := hBound
        _ = small*(3*Real.exp (-c*Real.sqrt (Real.log 6))) := by dsimp [small]; field_simp
        _ ≤ small*(x*Real.exp (-c*w)) := mul_le_mul_of_nonneg_left hX hsmall
        _ ≤ K'*(x*Real.exp (-c*w)) := mul_le_mul_of_nonneg_right hsmallle (by positivity)
        _ = _ := by ring

theorem Conjectures.Bsd.ClosureHwPositiveRieszTauberianStage : (let phi : ℝ → ℂ := fun u => ((max (1-u) 0 : ℝ) : ℂ);
    let psi : ℝ → ℂ := fun u => (((max (1-u) 0)^2 / (2*u) : ℝ) : ℂ);
    (∀ s : ℂ, 0 < s.re → HasMellin phi s (s*(s+1))⁻¹) ∧
    (∀ s : ℂ, 1 < s.re → HasMellin psi s ((s-1)*s*(s+1))⁻¹) ∧
    (∀ σ : ℝ, 0 < σ →
      Complex.VerticalIntegrable (fun s : ℂ => (s*(s+1))⁻¹) σ ∧
      ∀ u : ℝ, 0 < u →
        mellinInv σ (fun s : ℂ => (s*(s+1))⁻¹) u = phi u) ∧
    (∀ σ : ℝ, 1 < σ →
      Complex.VerticalIntegrable (fun s : ℂ => ((s-1)*s*(s+1))⁻¹) σ ∧
      ∀ u : ℝ, 0 < u →
        mellinInv σ (fun s : ℂ => ((s-1)*s*(s+1))⁻¹) u = psi u)) ∧
  (∀ (G : ℂ → ℂ) (η B : ℝ),
    0 < η → η ≤ 1/16 → 0 < B →
    let U : Set ℂ := {s | 1 - η / Real.log (3+|s.im|) ≤ s.re ∧ s.re ≤ 5/4};
    (∀ s ∈ U, DifferentiableAt ℂ G s) →
    (∀ s ∈ U, ‖G s‖ ≤ B * (Real.log (3+|s.im|))^2) →
    ∃ K : ℝ, 0 < K ∧ ∀ (x T σ₀ σ₁ : ℝ),
      1 ≤ x → 3 ≤ T → 1 ≤ σ₀ → σ₀ ≤ 5/4 → 3/4 ≤ σ₁ →
      σ₁ ≤ σ₀ → 1 - η / Real.log (3+T) ≤ σ₁ →
      ‖mellinInv σ₀ (fun s : ℂ => G s / (s*(s+1))) x⁻¹‖ ≤
        K * ((Real.log (3+T))^2 * x^σ₁ + x^σ₀ / Real.sqrt T)) ∧
  (∀ a : ℕ → ℝ, a 0 = 0 → (∀ n : ℕ, 0 ≤ a n) →
    let f : ℕ → ℂ := fun n => (a n : ℂ);
    (∀ s : ℂ, 1 < s.re → LSeriesSummable f s) →
    let A : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n;
    let J : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x-(n : ℝ));
    (∀ x σ : ℝ, 0 < x → 1 < σ →
      (J x : ℂ) = (x : ℂ) *
        mellinInv σ (fun s : ℂ => LSeries f s / (s*(s+1))) x⁻¹) ∧
    (∀ x h : ℝ, 0 < h → h < x →
      (J x-J (x-h))/h ≤ A x ∧ A x ≤ (J (x+h)-J x)/h) ∧
    (∀ (G : ℂ → ℂ) (r η B : ℝ),
      0 ≤ r → 0 < η → η ≤ 1/16 → 0 < B →
      let U : Set ℂ := {s | 1 - η / Real.log (3+|s.im|) ≤ s.re ∧ s.re ≤ 5/4};
      (∀ s ∈ U, DifferentiableAt ℂ G s) →
      (∀ s ∈ U, ‖G s‖ ≤ B * (Real.log (3+|s.im|))^2) →
      (∀ s : ℂ, 1 < s.re → s.re ≤ 5/4 →
        LSeries f s = G s + (r : ℂ)/(s-1)) →
      ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ x : ℝ, 3 ≤ x →
        |J x-r*x^2/2| ≤ K*x^2*Real.exp (-2*c*Real.sqrt (Real.log x)) ∧
        |A x-r*x| ≤ K*x*Real.exp (-c*Real.sqrt (Real.log x)))) := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨phiMellin,psiMellin,phiInverse,psiInverse⟩
  · intro G η B hη hη1 hB U hd hb
    exact contourEstimate G η B hη hη1 hB hd hb
  · intro a _ ha f hsum A J
    refine ⟨jFormula a hsum,jDiff a ha,?_⟩
    intro G r η B hr hη hη1 hB U hd hb hG
    obtain ⟨k,K,hk,hK,hj⟩ := jExp a hsum G r η B hr hη hη1 hB hd hb hG
    exact aExp a ha r hr k K hk hK hj
