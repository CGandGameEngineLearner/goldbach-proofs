import Conjectures.EdgePublic.GeoGreenExtremalLimit.UpperBound

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

def topF (x : Fin n → Y) := sSup (F x '' univ)
def fee (p : ℝ) (x : Fin n → Y) := if p = 0 then topF x else B p x
def val (p : ℝ) (n : ℕ) := sInf (range (fee (n := n) p))
def coeff (p : ℝ) (n : ℕ) := (if p = 0 then 1 else p) * val p n

lemma top_le {r : ℝ} (h : ∀ y, F x y ≤ r) : topF x ≤ r :=
  csSup_le ⟨_,north,mem_univ _,rfl⟩ (by rintro _ ⟨y,_,rfl⟩; exact h y)
lemma le_top (x : Fin n → Y) (y : Y) : F x y ≤ topF x :=
  le_csSup (isCompact_univ.image (Fc x)).bddAbove ⟨y,mem_univ _,rfl⟩

lemma fc₂ (n : ℕ) : Continuous (Function.uncurry (F (n := n))) := by
  unfold Function.uncurry F amp
  fun_prop

lemma attained (hp : 0 ≤ p) (n : ℕ) :
    ∃ x : Fin n → Y, fee p x = val p n ∧ ∀ v : Fin n → Y, fee p x ≤ fee p v := by
  have hc : Continuous (fee (n := n) p) := by
    change Continuous (fun x : Fin n → Y => fee p x)
    by_cases h : p = 0
    · simp only [fee,h,↓reduceIte,topF]
      exact isCompact_univ.continuous_sSup (f := F (n := n)) (fc₂ n)
    simp only [fee,h,↓reduceIte,B]
    have hc' : Continuous (Function.uncurry (fun (x : Fin n → Y) y => F x y ^ p)) :=
      (fc₂ n).rpow_const fun _ => Or.inr hp
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ) hc' isCompact_univ)
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn
    ⟨fun _ => north,mem_univ _⟩ hc.continuousOn
  have h : IsLeast (range (fee p)) (fee p v) :=
    ⟨⟨v,rfl⟩,by rintro _ ⟨u,rfl⟩; exact hv (mem_univ u)⟩
  exact ⟨v,h.csInf_eq.symm,fun u => hv (mem_univ u)⟩

lemma val_le (hp : 0 ≤ p) (x : Fin n → Y) : val p n ≤ fee p x := by
  obtain ⟨_,e,h⟩ := attained hp n
  rw [← e]
  exact h x

lemma val_nn (hp : 0 ≤ p) (n : ℕ) : 0 ≤ val p n := by
  obtain ⟨x,e,_⟩ := attained hp n
  rw [← e,fee]
  split
  · exact (Fnn x north).trans (le_top _ _)
  · exact integral_nonneg fun y => Real.rpow_nonneg (Fnn _ _) _

lemma coeff_nn (hp : 0 ≤ p) (n : ℕ) : 0 ≤ coeff p n :=
  mul_nonneg (by split <;> positivity) (val_nn hp n)

lemma cont_le_ae {f : Y → ℝ} (hf : Continuous f) {b : ℝ}
    (h : ∀ᵐ y ∂μ, f y ≤ b) (y : Y) : f y ≤ b := by
  by_contra! hh
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.continuousAt.preimage_mem_nhds (lt_mem_nhds hh))
  have he : μ (closedBall y (min r 1)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h)
    intro z hz
    exact not_le.mpr (hs (closedBall_subset_closedBall (min_le_left r 1) hz))
  have hv := ball_measure y (le_min hr.le zero_le_one) (by linarith [min_le_right r 1])
  rw [measureReal_def,he,ENNReal.toReal_zero] at hv
  exact (ne_of_gt (by positivity : 0 < min r 1 ^ 2 / 4)) hv.symm

lemma variation_zero {S : Y → ℂ} (hs : Chart n S) (hnz : ∀ᵐ y ∂μ, 0 < ‖S y‖)
    {r : ℝ} (hu : ∀ y, ‖S y‖ ≤ r) :
    val 0 n + coeff 0 n * (∫ y, Real.log ‖S y‖ ∂μ) ≤ r := by
  obtain ⟨c,v,hv⟩ := hs.factor
  obtain ⟨z,hz,he⟩ := (hnz.and hv).exists
  have hc : 0 < c := pos_of_mul_pos_left (he ▸ hz : 0 < c * amp v z) (amp_nn v z)
  let d := c / A n
  have hd : 0 < d := div_pos hc (Ap _)
  have e : ∀ᵐ y ∂μ, ‖S y‖ = d * F v y := hv.mono fun y hy => by
    rw [hy, F, ← mul_assoc, div_mul_cancel₀ _ (Ap _).ne']
  have l : (∫ y, Real.log ‖S y‖ ∂μ) = Real.log d := by
    rw [integral_congr_ae (show (fun y => Real.log ‖S y‖) =ᵐ[μ]
      fun y => Real.log d + Real.log (F v y) from (e.and (Fae v)).mono fun y ⟨a,b⟩ => by
        dsimp only
        rw [a, Real.log_mul hd.ne' b.ne']),
      integral_add (integrable_const _) (log_F_int v), log_F_mean]
    simp
  have ht : val 0 n ≤ r / d := by
    refine (val_le le_rfl v).trans ?_
    rw [fee,ite_eq_left rfl]
    apply top_le
    apply cont_le_ae (Fc v)
    filter_upwards [e] with y hy
    rw [le_div_iff₀ hd,mul_comm,← hy]
    exact hu y
  rw [le_div_iff₀ hd] at ht
  rw [l,coeff,ite_eq_left rfl,one_mul]
  nlinarith only [ht,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hd)
    (val_nn le_rfl n)]

lemma val_zero (hn : 1 ≤ n) : val 0 n ≤ Z := by
  obtain ⟨S,hS,_,hz,hl,hu⟩ := peak_net hn (fun _ => 1) (fun _ => zero_lt_one)
    (fun y z => by rw [mul_one]; exact Real.one_le_exp (by linarith [scaled_nn n y z]))
    _ Chart.zero ⟨measurable_const,0,by simp⟩ (fun _ => 0) (integrable_const _) measurable_const
    (.of_forall fun y => by simp)
  rw [integral_zero] at hl
  exact (le_add_of_nonneg_right (mul_nonneg (coeff_nn le_rfl _) hl)).trans
    (variation_zero hS hz (fun y => by simpa using hu y))

lemma source (hp : 0 ≤ p) : ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
    coeff p n ≤ M ∧ ∃ x : Fin n → Y, fee p x = val p n ∧ ∀ y, F x y ≤ M := by
  rcases hp.eq_or_lt with h|h
  · subst p
    refine ⟨max 1 Z,le_max_left _ _,fun n hn => ?_⟩
    obtain ⟨x,e,_⟩ := attained (le_refl (0:ℝ)) n
    have h := (val_zero hn).trans (le_max_right 1 Z)
    refine ⟨by simpa [coeff] using h,x,e,fun y => (le_top _ _).trans ?_⟩
    simpa [← e,fee] using h
  obtain ⟨M,hM,hu⟩ := uniform h
  refine ⟨max M (p*Z^p),hM.trans (le_max_left _ _),fun n hn => ?_⟩
  obtain ⟨x,e,hx⟩ := attained hp n
  have hm : Min p x := by simpa [Min,fee,h.ne'] using hx
  refine ⟨?_,x,e,fun y => (hu x ⟨hn,hm⟩ y).trans (le_max_left _ _)⟩
  rw [coeff,← e,fee,ite_eq_right h.ne',ite_eq_right h.ne']
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left (B_bound h hn hm) hp)

end GLim
end
