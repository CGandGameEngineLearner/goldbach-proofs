import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Invert

noncomputable section
namespace Quarter
open MeasureTheory Complex Finset
open scoped Classical FourierTransform

variable {ι : Type*} (T : Finset ι) (x a : ι → ℝ) (δ : ℝ)

def spec (w : ℝ) : ℂ := ∑ i ∈ T, (a i:ℂ) * osc w (x i)

def corr : ℝ := ∑ i ∈ T, ∑ j ∈ T, a i * a j * win (1/4 + (x i-x j)/(4*δ))

lemma corr_eq :
    (corr T x a δ : ℂ) = ∫ t, response t *
      spec T x a (dilate δ t) * spec T x a (-(dilate δ t)) := by
  let F (i j : ι) (t : ℝ) :=
    response t * ((a i:ℂ) * osc (dilate δ t) (x i)) * ((a j:ℂ) * osc (-(dilate δ t)) (x j))
  have hf (i j : ι) : Integrable (F i j) := by
    let g (t : ℝ) := ((a i:ℂ) * osc (dilate δ t) (x i)) * ((a j:ℂ) * osc (-(dilate δ t)) (x j))
    have hg : Continuous g := by unfold g osc dilate; fun_prop
    have hh : Integrable (fun t => g t * response t) := by
      refine response_int.bdd_mul (c:=‖(a i:ℂ)‖ * ‖(a j:ℂ)‖) hg.aestronglyMeasurable ?_
      filter_upwards with t; simp [g]
    exact hh.congr (Filter.Eventually.of_forall fun t => by unfold F g; ring)
  have he (t : ℝ) : response t * spec T x a (dilate δ t) * spec T x a (-(dilate δ t)) =
      ∑ i ∈ T, ∑ j ∈ T, F i j t := by
    unfold spec F
    rw [mul_sum _ _ (response t),sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j),corr,ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j),ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ofReal_mul,ofReal_mul,overlap_inversion,←integral_const_mul]
  congr 1; ext t : 1; unfold F; ring

def envelope (t : ℝ) := 1200 * (1+|t|)^(-(3/2:ℝ))
def envMass : ℝ := ∫ t, envelope t

lemma envelope_int : Integrable envelope := by
  have h : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(3/2:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  unfold envelope; simpa only [Real.norm_eq_abs] using h.const_mul 1200

lemma env_nonneg : 0 ≤ envMass :=
  integral_nonneg fun t => by unfold envelope; positivity

def FreqBound (B : ℝ) : Prop :=
  ∀ t : ℝ, ‖spec T x a (dilate δ t)‖ ≤ B * (1+|t|)^((1:ℝ)/4)

lemma corr_le {B : ℝ} (hb : 0 ≤ B) (h : FreqBound T x a δ B) :
    corr T x a δ ≤ B^2 * envMass := by
  have hg := envelope_int.const_mul (B^2)
  rw [envMass,← integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs,←Complex.norm_real,corr_eq]
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards with t
  have hn := h (-t)
  rw [show dilate δ (-t) = -(dilate δ t) by unfold dilate; ring,abs_neg] at hn
  rw [norm_mul,norm_mul,response,norm_mul,osc_norm,one_mul]
  refine (mul_le_mul (mul_le_mul (fourier_decay t) (h t) (norm_nonneg _) (by positivity))
    hn (norm_nonneg _) (by positivity)).trans ?_
  have ht : 0 < 1+|t| := by positivity
  have he : (1+|t|)^((1:ℝ)/4) * (1+|t|)^((1:ℝ)/4) =
      (1+|t|)^2 * (1+|t|)^(-(3/2:ℝ)) := by
    rw [←Real.rpow_add ht,← Real.rpow_natCast _ 2,← Real.rpow_add ht]
    norm_num
  unfold envelope
  field_simp
  nlinarith only [he]
end Quarter
