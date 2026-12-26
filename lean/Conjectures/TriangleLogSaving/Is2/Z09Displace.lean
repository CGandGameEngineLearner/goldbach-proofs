import Conjectures.TriangleLogSaving.Is2.Z08Fluid

section PartDisplace
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Finset
open scoped Classical
variable {K n : ℕ} {δ y x u F : ℝ} {b : Bool}

lemma read_move (b : Bool) (hd : 0 ≤ δ) (hx : 0 ≤ x) :
    |readout b x - readout b (x*Real.exp (-δ))| ≤ 6*jumps δ x := by
  have hu := mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  rcases (Nat.floor_mono hu).eq_or_lt with hh|hh
  · rw [readout_floor b x,readout_floor b (x*Real.exp (-δ)),hh,jumps,hh,sub_self,abs_zero,
      sub_self,mul_zero]
  have h1 : (⌊x*Real.exp (-δ)⌋₊:ℝ) + 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast hh
  apply (abs_sub ..).trans
  rw [jumps]
  linarith [readout_bound b hx,readout_bound b (mul_nonneg hx (Real.exp_pos (-δ)).le)]

lemma response_move (b : Bool) (hd : 0 ≤ δ) (y u : ℝ) :
    |response b y u - response b (y-δ) u| ≤ 6*jumps δ (Real.exp (y-u)) := by
  rw [response,response,show y-δ-u = y-u + -δ by ring,Real.exp_add]
  exact read_move _ hd (Real.exp_pos _).le

lemma grid_move (h : Fit K) (n : ℕ) (b : Bool) (hd : 0 ≤ δ) (hy : y ≤ ledge K n + F) :
    |onGrid K n b y - onGrid K n b (y-δ)| ≤
      6*dryBound K n*(Real.exp F*(1+δ*Real.exp (ceilL K n))) := by
  have hm (i : ℕ) (hi : i ∈ zone K n) :
      (0:ℝ) < i ∧ (i:ℝ) ≤ Real.exp (ceilL K n) ∧ Real.exp y / i ≤ Real.exp F := by
    have hp : (0:ℝ) < i := by exact_mod_cast zone_pos hi
    refine ⟨hp,(in_zone.mp hi).2,?_⟩
    rw [←Real.exp_log hp,←Real.exp_sub,Real.exp_le_exp];linarith [(zone_log hi).1]
  have hj := jumps_total (T:=zone K n) (m:=id) (Set.injOn_id _) hd (Real.exp_pos y).le
    (Real.exp_pos _).le (Real.exp_pos F).le hm
  rw [onGrid,onGrid,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hp := dry_pos K n
  apply le_trans _ (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 6*dryBound K n))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [←mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_right (dry_bound h.toStrong n i) (abs_nonneg _)).trans
  have he := response_move b hd y (Real.log i)
  rw [Real.exp_sub,Real.exp_log (hm i hi).1] at he
  exact (mul_le_mul_of_nonneg_left he hp.le).trans_eq (by simp only [id_eq];ring)

lemma jump_stripe (hd : 0 ≤ δ) (hy : y ≤ u + F) :
    jumps δ (Real.exp (y-u)) =
    ∑ j ∈ Ioc 0 ⌊Real.exp F⌋₊, stripe (y-δ-Real.log j) δ u := by
  rw [jumps_sum hd (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith : y-u ≤ F))]
  refine sum_congr rfl fun j hj => ?_
  have hp : (0:ℝ) < j := by exact_mod_cast (mem_Ioc.mp hj).1
  have he : Real.exp (y-u) * Real.exp (-δ) < j ∧ (j:ℝ) ≤ Real.exp (y-u) ↔
      u ∈ Set.Ioc (y-δ-Real.log j) (y-δ-Real.log j+δ) := by
    rw [←Real.exp_add,←Real.lt_log_iff_exp_lt hp,←Real.log_le_iff_le_exp hp,Set.mem_Ioc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [stripe]
  split
  · exact (Set.indicator_of_mem (he.mp ‹_›) (fun _ => (1:ℝ))).symm
  · exact (Set.indicator_of_notMem (mt he.mpr ‹_›) (fun _ => (1:ℝ))).symm

lemma air_move (h : Fit K) (n : ℕ) (b : Bool) (hd : 0 ≤ δ) (hy : y ≤ ledge K n + F) :
    |onAir K n b y - onAir K n b (y-δ)| ≤ 6*thin K n*(Real.exp F * δ) := by
  let S := Ioc 0 ⌊Real.exp F⌋₊
  let w (j : ℕ) := stripe (y-δ-Real.log j) δ
  have hw (j : ℕ) (_ : j ∈ S) : Integrable (w j) := stripe_int ..
  have ht := thin_pos K n
  rw [onAir,onAir,←integral_sub (air_int h n b y) (air_int h n b (y-δ))]
  apply (abs_integral_le_integral_abs ..).trans
  apply (integral_mono ((air_int h n b y).sub (air_int h n b (y-δ))).abs
    ((integrable_finsetSum S hw).const_mul (6*thin K n)) ?_).trans
  · rw [integral_const_mul,integral_finsetSum S hw]
    simp only [w,stripe_mass _ hd,sum_const,nsmul_eq_mul,S,Nat.card_Ioc,Nat.sub_zero]
    gcongr;exact Nat.floor_le (Real.exp_pos _).le
  intro u
  dsimp only [Pi.sub_apply]
  rw [←mul_sub,abs_mul]
  by_cases hu : wet K n u = 0
  · rw [hu,abs_zero,zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => stripe_nn ..)
  have hh := response_move b hd y u
  rw [jump_stripe hd (by linarith [(wet_out h n u hu).1] : y ≤ u+F)] at hh
  apply (mul_le_mul (wet_bound h n u) hh (abs_nonneg _) ht.le).trans_eq
  dsimp only [S,w];ring
end Extend
end
end PartDisplace

section PartEnergy
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Filter Set Complex
open scoped Classical
variable {f : Wave} {l h M A : ℝ}

lemma reflect_act (f : Wave) (x : ℝ) :
    act (atom x) (fun t => f (-t)) = act f (atom (-x)) := by
  rw [act,act,←integral_neg_eq_self (fun t => atom x t * f (-t)) volume]
  congr 1;ext t : 1
  rw [neg_neg,mul_comm]
  simp [atom,osc]

lemma energy_formula (hf : Supp l h f) (hi : Integrable f) :
    (↑(∫ x, (density f x)^2):ℂ) = (↑(tau⁻¹):ℂ) * act f (fun t => f (-t)) := by
  have hg : Integrable (fun t => f (-t)) := hi.comp_neg
  have hh := average_swap (hf.density_int hi) continuous_id hg
  rw [hf.inverse hi] at hh
  rw [hh,←integral_const_mul,←integral_complex_ofReal]
  congr 1;ext x : 1
  rw [id_eq,reflect_act,ofReal_pow,sq,mul_left_comm,←hf.density_formula]

lemma energy_bound (hf : Supp l h f) (hi : Integrable f) :
    (∫ x, (density f x)^2) ≤ (∫ t, ‖f t‖^2) := by
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs,←Complex.norm_real,energy_formula hf hi,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tau_pos)]
  apply (mul_le_of_le_one_left (norm_nonneg _) tau_inv_small).trans
  apply (norm_integral_le_integral_norm ..).trans_eq
  congr 1;ext t : 1
  simp only [norm_mul,hf.herm,norm_star,sq]

lemma enclosure_energy (hf : Supp l h f) (hi : Integrable f) (hh : l ≤ h)
    (ha : 0 < A) (he : (∫ t, ‖f t‖^2) ≤ A^2) : Encl l h ((h-l+1)*A) f := by
  apply from_density hf hi
  have hu := hf.density_int hi
  have hu2 : Integrable (fun x => (density f x)^2) :=
    ((density_cont hi).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (K:=Icc l h) isCompact_Icc (by
        intro x hx;by_contra hn
        exact hx (by simp [hf.density_out hi hn])))
  let G := (Icc l h).indicator fun _ => A^2
  have hg : Integrable G := (integrable_indicator_iff measurableSet_Icc).mpr (by simp)
  have hm : (∫ x, G x) = (h-l)*A^2 := by
    rw [show G = _ from rfl,integral_indicator measurableSet_Icc,setIntegral_const,
      Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hh),smul_eq_mul]
  have hx (x : ℝ) : A * |density f x| ≤ G x + (density f x)^2 := by
    by_cases hx : x ∈ Icc l h
    · rw [show G x = A^2 from indicator_of_mem hx _]
      nlinarith [sq_nonneg (A-|density f x|),sq_abs (density f x)]
    simp [G,hx,hf.density_out hi hx]
  have hv := integral_mono (hu.abs.const_mul A) (hg.add hu2) hx
  simp only [Pi.add_apply] at hv
  rw [integral_const_mul,integral_add hg hu2,hm] at hv
  apply le_of_mul_le_mul_left _ ha
  linarith [(energy_bound hf hi).trans he]
end Extend
end
end PartEnergy

section PartEdge
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Filter
open scoped Classical
variable {K n : ℕ} {r R : ℝ}

def smoothed (K n : ℕ) (r : ℝ) := frame K n * kernel (Real.exp r) 1
def smCost (K n : ℕ) (r : ℝ) := 243*Real.exp (5*chip*ledge K n + dust*r)
lemma smoothed_loc (h : Fit K) (n : ℕ) (hr : 0 ≤ r) :
    Supp (ledge K n) (ceilL K n + 1) (smoothed K n r) := by
  have he := Real.one_le_exp_iff.mpr hr
  exact ((frame_encl h n).mul (kernel_encl he 1)).supp.mono (by simp)
    (by rw [pow_one];gcongr;exact div_le_self zero_le_one he)

lemma kernel_alt (hr : 0 < R) (t : ℝ) :
    (1+|t/R|)^2 * ‖kernel R 1 t‖ ≤ 81 := by
  have hs := box_decay (step R 1) t (by unfold step;positivity)
  have hh : ‖box (step R 1) t‖ * (|t|/R) ≤ 8 := by
    unfold step at hs ⊢
    rw [pow_one] at hs ⊢
    field_simp at hs ⊢
    linarith
  have hv : (1+|t/R|) * ‖box (step R 1) t‖ ≤ 9 := by
    rw [abs_div,abs_of_pos hr];linarith [box_bound (step R 1) t]
  rw [kernel,Pi.pow_apply,norm_pow]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) (box_bound ..) (by decide : 2 ≤ 4))
    (by positivity)).trans
  rw [←mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hv 2).trans_eq (by norm_num)

lemma smoothed_decay (h : Fit K) (n : ℕ) (hr : 0 ≤ r) (t : ℝ) :
    ‖smoothed K n r t‖ ≤ smCost K n r * weightT (t/Real.exp r) := by
  let R := Real.exp r
  let u := 1+|t/R|
  have hp : 0 < R := Real.exp_pos _
  have hu : 1 ≤ u := le_add_of_nonneg_right (abs_nonneg _)
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hx : 1+|t| ≤ R*u := by
    unfold u
    rw [abs_div,abs_of_pos hp,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
    exact add_le_add_left (Real.one_le_exp_iff.mpr hr) _
  have hb : u^dust * ‖kernel R 1 t‖ ≤ 81 * u^(-(1+dust)) := by
    rw [Real.rpow_neg hu0.le,←div_eq_mul_inv,le_div_iff₀ (by positivity),
      mul_right_comm,←Real.rpow_add hu0]
    apply le_trans _ (kernel_alt hp t)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num [dust])
  rw [smoothed,Pi.mul_apply,norm_mul]
  apply (mul_le_mul_of_nonneg_right (frame_bound h.rh h.toStrong n t) (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hx dust_pos.le) (by positivity)) (norm_nonneg _)).trans
  rw [Real.mul_rpow hp.le hu0.le,show R^dust = Real.exp (dust*r) by
    rw [Real.rpow_def_of_pos hp];unfold R;rw [Real.log_exp,mul_comm]]
  apply le_trans (le_of_eq (show _ = (3*Real.exp (5*chip*ledge K n)*Real.exp (dust*r)) *
    (u^dust*‖kernel R 1 t‖) by unfold R;ring))
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq
  rw [smCost,Real.exp_add,weightT]
  unfold u R;ring
lemma smoothed_int (h : Fit K) (n : ℕ) (hr : 0 ≤ r) : Integrable (smoothed K n r) :=
  ((weightT_int.comp_div (Real.exp_pos r).ne').const_mul (smCost K n r)).mono'
    (smoothed_loc h n hr).cont.aestronglyMeasurable (Eventually.of_forall (smoothed_decay h n hr))
lemma smoothed_sq (h : Fit K) (n : ℕ) (hr : 0 ≤ r) :
    (∫ t, ‖smoothed K n r t‖^2) ≤ smCost K n r ^ 2 * (Real.exp r * (∫ t, weightT t)) := by
  have hh (t : ℝ) : ‖smoothed K n r t‖^2 ≤ smCost K n r ^ 2 * weightT (t/Real.exp r) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (smoothed_decay h n hr t) 2).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact pow_le_of_le_one (weightT_pos ..).le (Real.rpow_le_one_of_one_le_of_nonpos
      (by simp) (by linarith [dust_pos])) (by decide)
  have hi := (weightT_int.comp_div (Real.exp_pos r).ne').const_mul (smCost K n r ^ 2)
  have hu : Integrable (fun t => ‖smoothed K n r t‖^2) := hi.mono'
    ((smoothed_loc h n hr).cont.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hh t)
  apply (integral_mono hu hi hh).trans_eq
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos (Real.exp_pos _),smul_eq_mul]
end Extend
end
end PartEdge

section PartNet
noncomputable section
namespace Extend
open Shape MeasureTheory Filter
open scoped Classical
variable {K n : ℕ} {t r y F A : ℝ} {b : Bool} {ψ : Wave}

def weightR (K n : ℕ) (r : ℝ) := Real.exp (10*chip*ledge K n + (1/2+dust)*r)
def net (K n : ℕ) (r : ℝ) := Real.exp (11*chip*ledge K n + (1/2+dust)*r)

lemma smoothed_price (h : Fit K) (hn : 1 ≤ n) (hr : 0 ≤ r) :
    (∫ t, ‖smoothed K n r t‖^2) ≤ weightR K n r ^ 2 := by
  have he : 243^2 * (∫ t, weightT t) ≤ Real.exp (10*chip*ledge K n) := by
    have hh : 243^2*(∫ t, weightT t) ≤ quiet K := by
      apply le_trans _ h.affords
      unfold costT;linarith [show 0 ≤ ∫ t, weightT t from integral_nonneg fun _ => (weightT_pos _).le]
    apply (h.toScale.qabsorbs hn hh).trans
    rw [Real.exp_le_exp,dust,chip];linarith [h.toStrong.large n]
  apply (smoothed_sq h n hr).trans
  apply le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right he (by
    positivity : 0 ≤ Real.exp (5*chip*ledge K n + dust*r)^2 * Real.exp r)) ?_)
  · rw [smCost];ring
  rw [weightR,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
  apply le_of_eq;push_cast;congr 1;ring

lemma smooth_encl (h : Fit K) (hn : 1 ≤ n) (hr : 0 ≤ r) :
    Encl (ledge K n) (ceilL K n + 1) (net K n r) (smoothed K n r) := by
  have ha : 0 < weightR K n r := Real.exp_pos _
  apply (enclosure_energy (smoothed_loc h n hr) (smoothed_int h n hr)
    (by linarith [ceil_gt K n]) ha (smoothed_price h hn hr)).mono le_rfl le_rfl
  have hh : ceilL K n + 1 - ledge K n + 1 ≤ Real.exp (chip*ledge K n) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hh := h.toStrong.narrow n
    unfold dust at hh;rw [ceil_decomp];unfold chip;linarith [h.toStrong.long hn]
  apply (mul_le_mul_of_nonneg_right hh ha.le).trans_eq
  rw [weightR,net,←Real.exp_add];congr 1;ring

lemma smooth_act (h : Fit K) (hn : 1 ≤ n) (hr : 0 ≤ r)
    {ε : ℝ} (hp : Reads b ε y (ledge K n) ψ) :
    ‖act (smoothed K n r) ψ‖ ≤ net K n r*3 := by
  apply (smooth_encl h hn hr).test _ hp.int _ (by norm_num)
  intro u hu _
  rw [hp.match_at u hu,Complex.norm_real,Real.norm_eq_abs]
  exact soft_bound ..

lemma smooth_approx (h : Fit K) (n : ℕ) (hr : 0 ≤ r)
    (hp : Reads b (1/Real.exp r) y (ledge K n) ψ)
    (hm : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 2/Real.exp r → |observe K n b y - observe K n b (y-δ)| ≤ A) :
    ‖(observe K n b y:ℂ) - act (smoothed K n r) ψ‖ ≤ A := by
  rw [smoothed,mul_comm,act_assoc]
  apply (kernel_avg (Real.one_le_exp_iff.mpr hr) 1).test _ ((frame_encl h n).integrable hp.int)
  intro d hd hd'
  rw [pow_one] at hd'
  rw [←act_assoc,mul_comm,act_assoc,observe_act h (hp.displace (u:=ledge K n) (by linarith)) le_rfl,
    ←Complex.ofReal_sub,Complex.norm_real]
  have hh := observe_int h n b (y-d) (1/Real.exp r)
  have hc : IntegrableOn (fun _ => observe K n b y) (Set.Ioc (0:ℝ) 1) := by simp
  have he : observe K n b y - (∫ s in Set.Ioc (0:ℝ) 1, observe K n b (y-d-1/Real.exp r*s)) =
      ∫ s in Set.Ioc (0:ℝ) 1, observe K n b y - observe K n b (y-d-1/Real.exp r*s) := by
    rw [integral_sub hc hh];simp
  rw [he]
  apply le_trans (norm_integral_le_of_norm_le (g:=fun _ => A) (by simp) ?_) (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs,sub_sub]
  exact hm _ (add_nonneg hd (mul_nonneg (by positivity) hs.1.le))
    (by linarith [show 2/Real.exp r = 1/Real.exp r + 1/Real.exp r by ring,
      mul_le_of_le_one_right (by positivity : 0 ≤ 1/Real.exp r) hs.2])

lemma smooth_raw (h : Fit K) (hn : 1 ≤ n) (hr : 0 ≤ r) (hy : y ≤ ledge K n + F)
    (hm : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 2/Real.exp r → |observe K n b y - observe K n b (y-δ)| ≤ A) :
    |observe K n b y| ≤ A + net K n r*3 := by
  have hp := sample_reads b (by positivity : 0 < 1/Real.exp r)
    (div_le_self zero_le_one (Real.one_le_exp_iff.mpr hr)) hy
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (smooth_approx h n hr hp hm) (smooth_act h hn hr hp))
end Extend
end
end PartNet

section PartModerate
noncomputable section
namespace Extend
open Shape
open scoped Classical
variable {K n : ℕ} {y F r : ℝ}

def priceD (K n : ℕ) (F : ℝ) := Real.exp (0.249997*(ledge K n + F))
def baseD (K n : ℕ) (F : ℝ) := Real.exp (0.249996*(ledge K n + F))
lemma priceD_pos (K n : ℕ) (F : ℝ) : 0 < priceD K n F := Real.exp_pos _
lemma baseD_pos (K n : ℕ) (F : ℝ) : 0 < baseD K n F := Real.exp_pos _
lemma absorbD (h : Strong K) (hn : 1 ≤ n) (hf : 0 ≤ F) :
    1000000*baseD K n F ≤ priceD K n F := by
  have hh : 1000000 ≤ Real.exp (0.000001*(ledge K n+F)) :=
    (by linarith [h.long hn] : 1000000 ≤ 0.000001*(ledge K n+F)+1).trans (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_right hh (baseD_pos ..).le).trans_eq
  rw [baseD,priceD,←Real.exp_add];congr 1;ring
lemma age_comp (h : Strong K) (hn : 1 ≤ n) :
    blockL K ≤ ledge K n := le_mul_of_one_le_left h.toScale.Lpos.le (by exact_mod_cast hn)
lemma thin_le (h : Strong K) (hn : 1 ≤ n) :
    thin K n ≤ Real.exp ((1/2+11*chip)*ledge K n) := by
  rw [thin,Real.exp_le_exp,alpha]
  unfold chip
  linarith [age_comp h hn]
lemma budget_med (h : Strong K) (hn : 1 ≤ n) (hf : 0 ≤ F) (hu : F ≤ 0.9999*ledge K n)
    (hr : r = (ledge K n+2*F)/3) :
    net K n r ≤ baseD K n F ∧
    dryBound K n * Real.exp F ≤ baseD K n F ∧
    dryBound K n * Real.exp F * Real.exp (ceilL K n) / Real.exp r ≤ baseD K n F ∧
    thin K n * Real.exp F / Real.exp r ≤ baseD K n F := by
  have hh := h.ceil_small n
  have ht := age_comp h hn
  simp only [net,baseD,dryBound,thin,←Real.exp_add,←Real.exp_sub,Real.exp_le_exp,alpha,chip,dust]
  unfold dust at hh
  obtain h0 := h.long hn
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma observe_med (h : Fit K) (hn : 1 ≤ n) (hf : 0 ≤ F) (hu : F ≤ 0.9999*ledge K n)
    (b : Bool) (hy : y ≤ ledge K n + F) : |observe K n b y| ≤ priceD K n F := by
  let r := (ledge K n + 2*F)/3
  have hr : 0 ≤ r := by unfold r;linarith [h.toStrong.long hn]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := budget_med h.toStrong hn hf hu (r:=r) rfl
  have hp := baseD_pos K n F
  refine (smooth_raw (A:=30*baseD K n F) h hn hr hy ?_).trans
    (le_trans (by linarith) (absorbD h.toStrong hn hf))
  intro δ hd he
  have hg := grid_move h n b hd hy
  have ha := air_move h n b hd hy
  have hw := thin_pos K n
  have hh := dry_pos K n
  have hg' : |onGrid K n b y - onGrid K n b (y-δ)| ≤
      6*dryBound K n*(Real.exp F*(1+(2/Real.exp r)*Real.exp (ceilL K n))) :=
    hg.trans (by gcongr)
  have ha' : |onAir K n b y - onAir K n b (y-δ)| ≤
      6*thin K n*(Real.exp F*(2/Real.exp r)) := ha.trans (by gcongr)
  rw [observe,observe,add_sub_add_comm]
  apply (abs_add_le ..).trans
  simp only [div_eq_mul_inv] at h₃ h₄ hg' ha'
  linarith only [hg',ha',h₂,h₃,h₄]

lemma observe_far (h : Fit K) (hn : 1 ≤ n) (hl : 1.0001*ledge K n ≤ F) (b : Bool) (y : ℝ) :
    |observe K n b y| ≤ priceD K n F := by
  apply (observe_le h n b y).trans
  have hn' := h.toStrong.long hn
  apply le_trans _ (absorbD h.toStrong hn (by linarith : 0 ≤ F))
  apply mul_le_mul (by norm_num) _ (bounty_pos ..).le (by norm_num)
  rw [bounty,baseD,Real.exp_le_exp,chip];linarith
end Extend
end
end PartModerate

section PartAlternating
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory
open scoped Classical
variable {x y a : ℝ}

def alt (x : ℝ) := digit x - 1/2
lemma alt_floor (x : ℝ) : alt x = (↑(⌊x⌋₊ % 2):ℝ) - 1/2 := by
  have hh := congrArg (Nat.cast (R:=ℝ)) (Nat.mod_add_div ⌊x⌋₊ 2)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [alt,digit,Nat.floor_div_ofNat];linarith
lemma alt_step (hx : 0 ≤ x) : alt (x+1) = -alt x := by
  have he : (⌊x⌋₊ + 1) % 2 + ⌊x⌋₊ % 2 = 1 := by omega
  have hu := congrArg (Nat.cast (R:=ℝ)) he
  rw [Nat.cast_add,Nat.cast_one] at hu
  rw [alt_floor,alt_floor,Nat.floor_add_one hx];linarith
lemma alt_bound (x : ℝ) : |alt x| ≤ 1 := by
  have hu : (↑(⌊x⌋₊ % 2):ℝ) ≤ 1 := by exact_mod_cast (show ⌊x⌋₊ % 2 ≤ 1 by omega)
  rw [alt_floor,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (⌊x⌋₊ % 2)]
lemma alt_meas : Measurable alt :=
  (readout_meas false).sub measurable_const

lemma tent_lip (x y : ℝ) : |win x-win y| ≤ 16*|x-y| := by
  have he := abs_abs_sub_abs_le_abs_sub (x-1/4) (y-1/4)
  rw [sub_sub_sub_cancel_right] at he
  have hv : |tent x-tent y| ≤ |x-y| := by
    unfold tent
    rw [abs_le] at he ⊢
    simp only [max_def]
    split_ifs <;> constructor <;> linarith [abs_nonneg (x-y)]
  rw [win,win,←sub_div,abs_div,abs_of_pos normal_pos,div_le_iff₀ normal_pos]
  linarith [mul_le_mul_of_nonneg_left normal_lb (abs_nonneg (x-y))]
lemma ln_step (hx : 0 < x) : |Real.log (x+1)-Real.log x| ≤ 1/x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx (by linarith))),
    ←Real.log_div (by positivity) hx.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp;ring)

def carrier (a x : ℝ) := if 0 < x then win (a-Real.log x) / x else 0
lemma carrier_supp (hh : carrier a x ≠ 0) :
    Real.exp a / 3 ≤ x ∧ x ≤ Real.exp a := by
  have hx : 0 < x := by by_contra hn;exact hh (ite_eq_right hn)
  have hs : win (a-Real.log x) ≠ 0 := by intro he;exact hh (by simp [carrier,hx,he])
  obtain ⟨h1,h2⟩ := win_in hs
  constructor
  · have he : Real.exp a ≤ Real.exp (Real.log x+1) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add,Real.exp_log hx] at he
    linarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le hx.le]
  exact (Real.log_le_iff_le_exp hx).mp (by linarith)
lemma carrier_size (a x : ℝ) : |carrier a x| ≤ 12/Real.exp a := by
  by_cases h : carrier a x = 0
  · rw [h,abs_zero];positivity
  have hl := (carrier_supp h).1
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  rw [carrier,ite_eq_left hx,abs_div,abs_of_pos hx,abs_of_nonneg (win_bound _).1]
  exact (div_le_div_of_nonneg_right (win_bound _).2 hx.le).trans
    ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity) hl).trans_eq (by ring))
lemma carrier_lip (a : ℝ) (hx : 0 < x) : |carrier a x - carrier a (x+1)| ≤ 20/x^2 := by
  let f := fun r => win (a-Real.log r)
  have he : f x/x - f (x+1)/(x+1) =
      (f x-f (x+1))/x + f (x+1)/(x*(x+1)) := by field_simp;ring
  have hu : |f x - f (x+1)| ≤ 16*(1/x) := by
    apply (tent_lip ..).trans
    rw [sub_sub_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (ln_step hx) (by norm_num)
  rw [carrier,carrier,ite_eq_left hx,ite_eq_left (by positivity : 0 < x+1),he]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_div,abs_of_pos hx,abs_of_pos (by positivity : 0 < x*(x+1)),
    abs_of_nonneg (win_bound _).1]
  apply (add_le_add (div_le_div_of_nonneg_right hu hx.le)
    ((div_le_div_of_nonneg_right (win_bound _).2 (by positivity : 0 ≤ x*(x+1))).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < x^2) (by nlinarith)))).trans_eq
  ring
end Extend
end
end PartAlternating
