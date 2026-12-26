import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Spectrum

noncomputable section
namespace Quarter
open MeasureTheory Set
open scoped Classical

def stripe (x δ : ℝ) := (Ioc x (x+δ)).indicator (fun _ => (1:ℝ))

lemma stripe_nn (x δ u : ℝ) : 0 ≤ stripe x δ u :=
  indicator_nonneg (fun _ _ => zero_le_one) _

lemma stripe_int (x δ : ℝ) : Integrable (stripe x δ) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))

lemma stripe_mass (x : ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    (∫ u, stripe x δ u) = δ := by
  rw [stripe,integral_indicator measurableSet_Ioc,setIntegral_const, Real.volume_real_Ioc]
  simp [max_eq_left hd]

lemma stripe_mul (x y δ : ℝ) :
    (fun u => stripe x δ u * stripe y δ u) =
      (Ioc (max x y) (min (x+δ) (y+δ))).indicator (fun _ => (1:ℝ)) := by
  ext u
  have h : u ∈ Ioc (max x y) (min (x+δ) (y+δ)) ↔
      u ∈ Ioc x (x+δ) ∧ u ∈ Ioc y (y+δ) := by
    simp only [mem_Ioc,max_lt_iff,le_min_iff]; tauto
  by_cases hx : u ∈ Ioc x (x+δ) <;> by_cases hy : u ∈ Ioc y (y+δ) <;>
    simp [stripe,indicator,h,hx,hy]

lemma stripe_pair (x y a b : ℝ) {δ : ℝ} (hd : 0 < δ) :
    (∫ u, (a * stripe x δ u) * (b * stripe y δ u)) =
      4*normal*δ * (a*b*win (1/4 + (x-y)/(4*δ))) := by
  simp_rw [mul_mul_mul_comm a _ b]
  rw [integral_const_mul,stripe_mul,integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc,smul_eq_mul,mul_one]
  have he : min (x+δ) (y+δ) - max x y = δ - |x-y| := by
    rcases le_total x y with h|h
    · rw [min_eq_left (by linarith),max_eq_right h,abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right (by linarith),max_eq_left h,abs_of_nonneg (by linarith)]; ring
  rw [he,win,tent,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : 0 < 4*δ)]
  have ht : 1/4 - |x-y|/(4*δ) = (δ-|x-y|)/(4*δ) := by field_simp
  rw [ht]
  have hn := normal_pos
  rcases le_total 0 (δ-|x-y|) with h|h
  · rw [max_eq_left h,max_eq_right (div_nonneg h (by positivity))]
    field_simp
  · rw [max_eq_right h,max_eq_left (div_nonpos_of_nonpos_of_nonneg h (by positivity))]
    simp

variable {ι : Type*} (T : Finset ι) (x a : ι → ℝ) {δ : ℝ}

def stripes (δ u : ℝ) : ℝ := ∑ i ∈ T, a i * stripe (x i) δ u

lemma stripes_int (δ : ℝ) : Integrable (stripes T x a δ) :=
  integrable_finsetSum _ fun _i _ => (stripe_int _ _).const_mul _

lemma cross_int (x y a b δ : ℝ) :
    Integrable (fun u => (a*stripe x δ u) * (b*stripe y δ u)) := by
  simp_rw [mul_mul_mul_comm a _ b]
  have h : Integrable (fun u => stripe x δ u * stripe y δ u) := by
    rw [stripe_mul]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  exact h.const_mul _

lemma stripes_square (δ : ℝ) :
    (fun u => (stripes T x a δ u)^2) =
    fun u => ∑ i ∈ T, ∑ j ∈ T,
       (a i * stripe (x i) δ u) * (a j * stripe (x j) δ u) := by
  ext u; unfold stripes; rw [sq,Finset.sum_mul]; simp_rw [Finset.mul_sum]

lemma stripes_sq_int (δ : ℝ) : Integrable (fun u => (stripes T x a δ u)^2) := by
  rw [stripes_square]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => cross_int .. 

lemma stripes_energy (hd : 0 < δ) :
    (∫ u, (stripes T x a δ u)^2) = 4*normal*δ*corr T x a δ := by
  rw [stripes_square,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => cross_int ..),
    corr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => cross_int ..),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => stripe_pair _ _ _ _ hd

def energyConst := 4 * normal * envMass
lemma energyConst_nonneg : 0 ≤ energyConst :=
  mul_nonneg (mul_nonneg (by norm_num) normal_pos.le) env_nonneg

lemma stripes_l1 {B l u : ℝ} (hb : 0 < B) (hd : 0 < δ) (hlu : l ≤ u)
    (hx : ∀ i ∈ T, l ≤ x i ∧ x i+δ ≤ u) (hf : FreqBound T x a δ B) :
    (∫ v, |stripes T x a δ v|) ≤ (u-l+energyConst) * B * Real.sqrt δ := by
  let A := B * Real.sqrt δ
  have hA : 0 < A := by unfold A; positivity
  have hg : (∫ v, (stripes T x a δ v)^2) ≤ energyConst * A^2 := by
    rw [stripes_energy T x a hd]
    refine (mul_le_mul_of_nonneg_left (corr_le T x a δ hb.le hf)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) normal_pos.le) hd.le)).trans ?_
    unfold A energyConst
    rw [mul_pow,Real.sq_sqrt hd.le]
    exact le_of_eq (by ring)
  let H := (Ioc l u).indicator (fun _ => A^2)
  have hi : Integrable H := (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have hint : (∫ v, H v) = (u-l) * A^2 := by
    rw [show H = _ from rfl,integral_indicator measurableSet_Ioc,setIntegral_const,
      Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hlu),smul_eq_mul]
  have hh (v : ℝ) : A * |stripes T x a δ v| ≤ H v + (stripes T x a δ v)^2 := by
    by_cases hv : v ∈ Ioc l u
    · unfold H
      rw [indicator_of_mem hv]
      nlinarith [sq_nonneg (A-|stripes T x a δ v|),sq_abs (stripes T x a δ v)]
    · have hz : stripes T x a δ v = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hn : v ∉ Ioc (x i) (x i+δ) :=
          fun h => hv ⟨(hx i hi).1.trans_lt h.1,h.2.trans (hx i hi).2⟩
        rw [stripe,indicator_of_notMem hn,mul_zero]
      simp [hz,H,hv]
  have h := integral_mono ((stripes_int T x a δ).abs.const_mul A) (hi.add (stripes_sq_int T x a δ)) hh
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hi (stripes_sq_int T x a δ),hint] at h
  refine le_of_mul_le_mul_left (h.trans ((add_le_add le_rfl hg).trans ?_)) hA
  unfold A; exact le_of_eq (by ring)

lemma stripes_mass (hd : 0 ≤ δ) :
    (∫ v, stripes T x a δ v) = δ * ∑ i ∈ T, a i := by
  unfold stripes
  rw [integral_finsetSum _ (fun i _ => (stripe_int _ _).const_mul _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,stripe_mass _ hd,mul_comm]
end Quarter
