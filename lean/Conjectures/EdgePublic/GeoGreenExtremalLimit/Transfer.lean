import Conjectures.EdgePublic.GeoGreenExtremalLimit.Score

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

variable {K R β M ε η δ b : ℝ}

lemma phase_trial (hp : 0 ≤ p) (hn : 1 ≤ n) {g : Y → ℂ} (hg : Chart n g)
    (hm : BddM g) (hb : 0 < b) {r : ℝ} {f L : Y → ℝ}
    (hi : Integrable (fun y => pay p r (f y)) μ) (hl : Integrable L μ) (hL : Measurable L)
    (hlow : ∀ y, L y ≤ tlog b ‖g y‖)
    (hu : ∀ y, ‖g y‖ + Z*b ≤ f y) (hr : ∀ y, f y ≤ r) :
    val p n + coeff p n * (∫ y, L y ∂μ) ≤ ∫ y, pay p r (f y) ∂μ := by
  obtain ⟨S,hS,hbS,hz,hlog,hs⟩ := peak_net hn (fun _ => b) (fun _ => hb)
    (fun y z => le_mul_of_one_le_left hb.le (Real.one_le_exp (by linarith [scaled_nn n y z])))
    g hg hm L hl hL (.of_forall fun y => by
      apply (Real.exp_le_exp.mpr (hlow y)).trans_eq
      exact Real.exp_log (lt_max_of_lt_right hb))
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (coeff_nn hp n))).trans
    (trial hp hS hbS hz hi (fun y => (hs y).trans (hu y)) hr)

lemma phase_cost (hp : 0 ≤ p) (hn : 1 ≤ n) (D : Mosaic n K R β)
    (hM : 1 ≤ M) (hc : coeff p n ≤ M) (x : Fin m → Y) (hx : ∀ y, F x y ≤ M)
    {v : Y → Y} (hv : Measurable v) {g : Y → ℂ} (hg : Chart n g) (hm : BddM g)
    (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < η) (hd : 2*δ ≤ b*η)
    (hβ : (M-Real.log b)*β ≤ η)
    (ha : ∀ y, ‖g y‖ ≤ F x (v y) + δ ∧ (D.w y = 1 → F x (v y) ≤ ‖g y‖ + 2*δ)) :
    val p n ≤ (∫ y, score p n (topF x + (δ+Z*b)) (δ+Z*b) b x (v y) ∂μ) + M*(2*η) := by
  classical
  let A := {y | D.w y ≠ 1}
  let C := M - Real.log b
  let loss := fun y => η + A.indicator (fun _ => C) y
  let l := δ + Z*b
  let r := topF x + l
  let f := fun y => F x (v y) + l
  let L := fun y => tlog b (F x (v y))
  have hA : MeasurableSet A := (measurableSet_eq_fun D.wc.measurable measurable_const).compl
  have hC : 0 ≤ C := sub_nonneg.mpr ((Real.log_nonpos hb.le hb').trans (by linarith))
  have hi : Integrable loss μ := (integrable_const _).add ((integrable_const _).indicator hA)
  have hcost : (∫ y, loss y ∂μ) ≤ 2*η := by
    unfold loss
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_const,
      probReal_univ,one_smul,integral_indicator hA,setIntegral_const,smul_eq_mul]
    have hh : μ.real A ≤ β := D.bad
    linarith only [mul_le_mul_of_nonneg_left hh hC,show C*β ≤ η from hβ]
  have hli : Integrable L μ := comp_i ((tlog_c hb).comp (Fc x)) hv
  have hpi : Integrable (fun y => pay p r (f y)) μ :=
    comp_i ((pay_c hp r).comp ((Fc x).add continuous_const)) hv
  have hmeas : Measurable (fun y => L y - loss y) :=
    (((tlog_c hb).comp (Fc x)).measurable.comp hv).sub
      (measurable_const.add (measurable_const.indicator hA))
  have hlo (y) : L y - loss y ≤ tlog b ‖g y‖ := by
    have ht := log_guard hb he hd (hx (v y)) (hb'.trans hM) (D.w y = 1) (ha y).2
    by_cases hy : D.w y = 1 <;> simpa [L,loss,A,hy,C] using ht
  have ht := phase_trial hp hn hg hm hb hpi (hli.sub hi) hmeas hlo
    (fun y => by unfold f l; linarith only [(ha y).1])
    (fun y => add_le_add (le_top x (v y)) le_rfl)
  change val p n + coeff p n * (∫ y, L y - loss y ∂μ) ≤ _ at ht
  rw [integral_sub hli hi] at ht
  change val p n ≤ (∫ y, pay p r (f y) - coeff p n * L y ∂μ) + M*(2*η)
  rw [integral_sub hpi (hli.const_mul _),integral_const_mul]
  linarith only [ht,mul_le_mul hc hcost (integral_nonneg (f := loss)
    (fun y => add_nonneg he.le (indicator_nonneg (fun _ _ => hC) y))) (by linarith : 0 ≤ M)]


theorem compare_degrees (hp : 0 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, m ≤ n → val p n ≤ val p m + ε := by
  obtain ⟨M,hM,hsrc⟩ := source hp
  have hM' : 0 < M := by linarith
  obtain ⟨d,hd,hpay⟩ := margin hp hM (show 0 < ε/4 by positivity)
  let η := ε / (4*M)
  have hη : 0 < η := by unfold η; positivity
  have hη' : M * (2*η) = ε/2 := by unfold η; field_simp; norm_num
  let b := min 1 (min d (ε/4) / (2*Z))
  have hz := Zp
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := min_le_left _ _
  have hb'' : Z*b ≤ min d (ε/4)/2 := by
    have h : b ≤ min d (ε/4)/(2*Z) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  let δ := min (min d (ε/4)/2) (b*η/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 2*δ ≤ b*η := by linarith [show δ ≤ b*η/2 from min_le_right _ _]
  have hl : δ + Z*b ≤ min d (ε/4) := by
    linarith [show δ ≤ min d (ε/4)/2 from min_le_left _ _]
  let β := η / (M - Real.log b)
  have hC : 0 < M - Real.log b := by linarith [Real.log_nonpos hb.le hb']
  have hβ : 0 < β := div_pos hη hC
  have hβ' : (M - Real.log b)*β ≤ η := (mul_div_cancel₀ _ hC.ne').le
  let K := max 1 (H * (2*M)/δ)
  have hK : 1 ≤ K := le_max_left _ _
  have hk : H/K * (2*M) ≤ δ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < K),mul_comm δ]
    exact (div_le_iff₀ hδ).mp (le_max_right _ _)
  obtain ⟨R,hR,hD⟩ := tile hK hβ
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (max (2*R) (4*R^2/(δ/M))))
  refine ⟨N,fun m hm n hn => ?_⟩
  have hs := hN.trans_le (Nat.cast_le.mpr hm)
  rw [max_lt_iff,max_lt_iff] at hs
  have hm' : 1 ≤ m := by exact_mod_cast hs.1.le
  have hn' := hm'.trans hn
  obtain ⟨D⟩ := hD n ((show R ≤ (m:ℝ) by linarith [hs.2.1]).trans (Nat.cast_le.mpr hn))
  obtain ⟨x,heq,hx⟩ := (hsrc m hm').2
  have h₁ : 4*R^2 ≤ δ/M*m := by
    rw [mul_comm (δ/M)]
    exact (div_le_iff₀ (by positivity : 0 < δ/M)).mp hs.2.2.le
  obtain ⟨u,hu,hg⟩ := approximate D hK hM hm' hn x hx hδ hk hs.2.1.le h₁
  let l := δ + Z*b
  let r := topF x + l
  obtain ⟨T,hT⟩ := rotate_choice (score_c hp n r l hb x) hu (show 0 < ε/4 by positivity)
  obtain ⟨g,hg',hgb,ha⟩ := hg T
  have hcost := phase_cost hp hn' D hM (hsrc n hn').1 x hx
    (v := fun y => sphereIsoEquiv T (u y)) ((sphereIsoEquiv T).measurable.comp hu)
    hg' hgb hb hb' hη hδ' hβ' ha
  have hi := score_int hp n hb (le_min_iff.mp hl).2 (fun y =>
    hpay _ _ (Fnn x y) (hx y) (by positivity) (le_min_iff.mp hl).1)
  rw [heq] at hi
  refine hcost.trans ((add_le_add (hT.trans (add_le_add hi le_rfl)) le_rfl).trans ?_)
  linarith only [hη']

end GLim
end
