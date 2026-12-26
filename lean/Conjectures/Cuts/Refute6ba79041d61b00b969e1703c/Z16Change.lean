import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z15Analog
import Mathlib

section PartChange
noncomputable section
namespace Shape
open Finset Quarter BH04
open scoped Classical
variable {K k m l r : ℕ} {V R x δ : ℝ} {ω : Pick K}

def rate (k : ℕ) (ω : Pick K) (l : ℕ) :=
  ∑ J ∈ layers K l, coeff k ω J / raw K J
def incline (K l : ℕ) (V : ℝ) := (V^2 * Real.sqrt K)^l
def rough (K l : ℕ) (V R : ℝ) := (V^2 * Real.sqrt (K/R))^l

lemma dev_le (hK : minK ≤ (K:ℝ)) (hl : 1 ≤ l) : dev K l ≤ Real.sqrt K := by
  apply Real.sqrt_le_sqrt
  exact max_le (div_le_self (by positivity) (by exact_mod_cast hl))
    (by linarith [(aBox_bounds hK).hK_ge])

lemma price_zero (hK : minK ≤ (K:ℝ)) (hv : 0 < V) (hl : 1 ≤ l) :
    (base K^l)^ds * price K l 0 V ≤ incline K l V := by
  have hp := (aBox_bounds hK).hN_pos
  have hd := dev_pos K l
  have h1 : 0 < (base K^l)^ds := by positivity
  rw [price,loss,pow_zero,Real.sqrt_one,div_one,add_zero,
    Real.div_rpow zero_le_one (by positivity),Real.one_rpow,
    ←mul_assoc,←mul_assoc,mul_one_div_cancel h1.ne',one_mul,←mul_pow,incline]
  exact pow_le_pow_left₀ (by positivity) (by
    rw [show V*dev K l*V=V^2*dev K l by ring]
    exact mul_le_mul_of_nonneg_left (dev_le hK hl) (sq_nonneg _)) _

lemma small_center (k : ℕ) (ω : Pick K) (l : ℕ) (hx : x < base K ^ l) :
    applyL k ω l saw x = -(x * rate k ω l) := by
  rw [applyL,rate,mul_sum,←sum_neg_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have h1 := hx.trans_le (layer_bounds hJ).1
  by_cases h : (raw K J:ℝ) = 0
  · simp [h,saw]
  have hh := Nat.floor_eq_zero.mpr ((div_lt_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))).mpr h1)
  rw [saw,hh,Nat.cast_zero];ring

lemma rate_bound (hK : minK ≤ (K:ℝ)) (hv : 0 < V) (hl : 1 ≤ l)
    (hh : Mixed k l 0 V ω) : |rate k ω l| ≤ 4 * incline K l V / base K^l := by
  have hp := pow_pos (aBox_bounds hK).hN_pos l
  have hu := hh (base K^l/2) (by positivity)
  rw [no_center,small_center _ _ _ (by linarith),abs_neg,abs_mul,abs_of_pos (by positivity : 0 < base K^l/2)] at hu
  have hx := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (by positivity : 0 ≤ base K^l/2) (by linarith : base K^l/2 ≤ base K^l) ds_pos.le)
      (price_pos hK hv l 0).le).trans (price_zero hK hv hl)
  rw [le_div_iff₀ hp];linarith

lemma rough_scale (hR : 1 ≤ R) (K l : ℕ) (V : ℝ) :
    1/R^l * incline K l V ≤ rough K l V R := by
  have hp : 0 < R := by linarith
  rw [incline,rough,Real.sqrt_div (by positivity),←mul_div_assoc,
    one_div,←div_eq_inv_mul,←div_pow]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩)) _

lemma jump_tilt (hK : minK ≤ (K:ℝ)) (hx : 0 ≤ x)
    (hd : 0 ≤ δ) (he : δ ≤ 1/R^l) (hh : HasSpikes k l V R ω) :
    |∑ J ∈ layers K l, coeff k ω J * jumps δ (x / raw K J)| ≤
      x/base K^l * rough K l V R := by
  let U := x/base K^l
  have hp := pow_pos (aBox_bounds hK).hN_pos l
  have hu : 0 ≤ U := by unfold U;positivity
  have h1 : (∑ J ∈ layers K l, coeff k ω J * jumps δ (x / raw K J)) =
      ∑ j ∈ Ioc 0 ⌊U⌋₊, ∑ J ∈ layers K l,
        if (x/j)*Real.exp (-δ) < raw K J ∧ (raw K J:ℝ) ≤ x/j then coeff k ω J else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun J hJ => ?_
    have hn := raw_pos hK J
    have hm : x/(raw K J:ℝ) ≤ U := div_le_div_of_nonneg_left hx hp (layer_bounds hJ).1
    rw [jumps_sum hd (by positivity) hm,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : (0:ℝ) < j := by exact_mod_cast (mem_Ioc.mp hj).1
    simp only [mul_ite,mul_one,mul_zero,div_mul_eq_mul_div,
      div_lt_iff₀ hn,div_lt_iff₀ hj',le_div_iff₀ hn,le_div_iff₀ hj',mul_comm (j:ℝ)]
  rw [h1]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ Ioc 0 ⌊U⌋₊, rough K l V R := by
      refine sum_le_sum fun j hj => hh _ _ (by positivity) ?_ ?_
      · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hu) (by unfold rough; positivity)

end Shape
end
end PartChange

section PartShift
noncomputable section
namespace Shape
open Finset Quarter BH04
open scoped Classical
variable {K k l r : ℕ} {V R x δ : ℝ} {ω : Pick K}

lemma apply_shift (k : ℕ) (ω : Pick K) (l : ℕ) (x δ : ℝ) :
    applyL k ω l saw x - applyL k ω l saw (x*Real.exp (-δ)) =
      (∑ J ∈ layers K l, coeff k ω J * jumps δ (x/raw K J)) -
        x * (1-Real.exp (-δ)) * rate k ω l := by
  rw [applyL,applyL,rate,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [saw,saw,jumps,div_mul_eq_mul_div];ring

lemma center_shift (hK : minK ≤ (K:ℝ)) (hv : 0 < V) (hl : 1 ≤ l) (hR : 1 ≤ R)
    (h1 : HasSpikes k l V R ω) (h2 : Mixed k l 0 V ω) (hx : 0 ≤ x)
    (hd : 0 ≤ δ) (he : δ ≤ 1/R^l) :
    |applyL k ω l saw x - applyL k ω l saw (x*Real.exp (-δ))| ≤
      5 * x / base K^l * rough K l V R := by
  have hB := pow_pos (aBox_bounds hK).hN_pos l
  have hp : 0 < R := by linarith
  have hN : 0 ≤ 1-Real.exp (-δ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  have hQ : 1-Real.exp (-δ) ≤ 1/R^l := by linarith [Real.add_one_le_exp (-δ)]
  rw [apply_shift]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg hx hN)]
  refine (add_le_add (jump_tilt hK hx hd he h1) (mul_le_mul (mul_le_mul_of_nonneg_left hQ hx)
    (rate_bound hK hv hl h2) (abs_nonneg _) (by positivity))).trans ?_
  have ht := mul_le_mul_of_nonneg_left (rough_scale hR K l V)
    (by positivity : 0 ≤ 4*x/base K^l)
  linarith only [show x / base K^l * rough K l V R +
      x*(1/R^l)*(4*incline K l V/base K^l) =
      x / base K^l * rough K l V R + 4*x/base K^l * (1/R^l*incline K l V) by ring,
    ht,show 5*x/base K^l * rough K l V R =
        x / base K^l * rough K l V R + 4*x/base K^l * rough K l V R by ring]

theorem mixed_shift (h : Raw K k) (hv : 0 < V) (hl : 1 ≤ l) (hR : 1 ≤ R)
    (h1 : HasSpikes k l V R ω) (h2 : Mixed k l 0 V ω) (hx : 0 ≤ x)
    (hd : 0 ≤ δ) (he : δ ≤ 1/R^l) (r : ℕ) :
    |comb k ω l r x - comb k ω l r (x*Real.exp (-δ))| ≤
      5*x/base K^(l+r) * rough K l V R * (3*(K:ℝ))^r := by
  have hp := (aBox_bounds h.hK).hN_pos
  have hc : 0 ≤ rough K l V R := by
    have : 0 < R := by linarith
    unfold rough; positivity
  have h3 := (pw_mass h.hK h.hq r).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h.hM (by norm_num : (0:ℝ) ≤ 3)) r)
  rw [comb_swap,comb_swap,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h3 (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hm := (ps_bounds hn).1
  have h' := div_le_div_of_nonneg_left hx (pow_pos hp _) hm
  rw [←mul_sub,abs_mul,←div_mul_eq_mul_div, mul_comm |pw K k r n|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  apply (center_shift h.hK hv hl hR h1 h2 (by positivity) hd he).trans
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 5)) (pow_nonneg hp.le l)) hc).trans_eq ?_
  rw [pow_add];ring

end Shape
end
end PartShift

section PartChosen
noncomputable section
namespace Shape
open Finset Quarter BH04 Filter
open scoped Classical Topology
variable {K k l r : ℕ} {V R x δ : ℝ} {ω : Pick K}

structure Chosen (k : ℕ) (V R : ℝ) (ω : Pick K) : Prop extends Raw K k, Counts k ω where
  hv : 2 ≤ V
  hr : 1 ≤ R
  hr' : R ≤ K
  mixed : ∀ l r : ℕ, 1 ≤ l → Mixed k l r V ω
  spikes : ∀ l : ℕ, 1 ≤ l → HasSpikes k l V R ω
  freq : ∀ b t, ‖cpick K k (freqW K b t) ω‖ ≤ 11*Real.sqrt K*Real.sqrt (freqL K t)

lemma Chosen.tilt (h : Chosen k V R ω) (hl : 1 ≤ l) (r : ℕ)
    (hx : 0 ≤ x) (hd : 0 ≤ δ) (he : δ ≤ 1/R^l) :
    |comb k ω l r x - comb k ω l r (x*Real.exp (-δ))| ≤
      5*x/base K^(l+r) * rough K l V R * (3*(K:ℝ))^r :=
  mixed_shift h.toRaw (by linarith [h.hv]) hl h.hr (h.spikes _ hl)
    (h.mixed l 0 hl) hx hd he r

lemma Chosen.center (h : Chosen k V R ω) (t : ℝ) :
    ‖∑ e, ((sgnBlk K e * etaE (qBlk K k) e ω:ℝ):ℂ) * osc t (Real.log (mBlk K e))‖ ≤
      22 * Real.sqrt K * Real.sqrt (freqL K t) := by
  have he : (∑ e, ((sgnBlk K e * etaE (qBlk K k) e ω:ℝ):ℂ) * osc t (Real.log (mBlk K e))) =
      cpick K k (freqW K true t) ω - cpick K k (freqW K false t) ω := by
    rw [cpick,cpick,←sum_sub_distrib]
    exact sum_congr rfl fun e _ => by cases e <;> simp [freqW,sgnBlk,flag,mul_comm]
  rw [he]
  exact (norm_sub_le ..).trans ((add_le_add (h.freq true t) (h.freq false t)).trans_eq (by ring))

lemma noise_event : ∀ᶠ K : ℕ in atTop, 2*noiseCost K ≤ 1/10 := by
  have hN : Tendsto base atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht : Tendsto (fun K => base K ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hN
  have hf : Tendsto (fun K => 2*noiseCost K) atTop (𝓝 0) := by
    simpa only [noiseCost,zero_mul,mul_zero] using
      (((tendsto_const_nhds (x:=(4:ℝ))).div_atTop ht).mul_const (∑' n, summand n)).const_mul 2
  exact hf.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10))

theorem eventually_chosen (hRH : RiemannHypothesis) (k : ℕ) {η ρ : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (hr : ρ ≤ 1/2) :
    ∀ᶠ K : ℕ in atTop, ∃ ω : Pick K, Chosen k ((base K)^η) ((base K)^ρ) ω := by
  obtain ⟨m,hm⟩ := sample_budget hRH k hη
  filter_upwards [hm,noise_event] with K h hN
  have hb := (aBox_bounds h.hK).hN_ge1
  have hR := Real.one_le_rpow hb hρ.le
  have hu := (Real.rpow_le_rpow_of_exponent_le hb hr).trans_eq (N_half K)
  have hh := ((goodGrid_high h.toRaw).both (h.every_spike hR hu)).both (h.every_mixed hRH)
  obtain ⟨ω,⟨hg,hs⟩,ht⟩ := hh.exists (by linarith)
  exact ⟨ω,h.toRaw,good_counts h.toRaw hg,h.hv,hR,hu,ht,hs,cpick_uniform h.toRaw hg⟩

end Shape
end
end PartChosen

section PartFormal
noncomputable section
namespace Shape
open PowerSeries Finset
open scoped Classical PowerSeries

variable {A : Type} [CommRing A] [Algebra ℚ A] {f g : PowerSeries A}

def ex (f : PowerSeries A) : PowerSeries A := (PowerSeries.exp A).subst f
def lg (f : PowerSeries A) : PowerSeries A := (PowerSeries.log A).subst f

lemma ex_const (h : constantCoeff f = 0) : constantCoeff (ex f) = 1 := by
  rw [ex,constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero h,constantCoeff_exp,map_one]
lemma lg_const (h : constantCoeff f = 0) : constantCoeff (lg f) = 0 := by
  rw [lg,constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero h,constantCoeff_log,map_zero]
lemma ex_der (h : constantCoeff f = 0) : derivative (ex f) = ex f * derivative f := by
  rw [ex,derivative_subst (HasSubst.of_constantCoeff_zero' h),derivative_exp]
@[simp] lemma ex_zero : ex (0 : PowerSeries A) = 1 := by
  have : HasUniqueDiv A := .of_module_rat A
  refine derivative.ext ?_ ?_
  · rw [ex_der (map_zero _), map_zero, mul_zero,derivative_one]
  · rw [ex_const (map_zero _),map_one]

lemma ex_log (h : constantCoeff f = 0) : ex (lg f) = 1 + f := by
  have hf := HasSubst.of_constantCoeff_zero' h
  rw [ex,lg,←subst_comp_subst_apply HasSubst.log hf,subst_exp_log,
    subst_add hf,subst_X hf,←coe_substAlgHom hf,map_one]

lemma ex_cancel (h : constantCoeff f = 0) : ex f * ex (-f) = 1 := by
  have hh : constantCoeff (-f) = 0 := by simp [h]
  have : HasUniqueDiv A := .of_module_rat A
  refine derivative.ext ?_ ?_
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,ex_der h,ex_der hh,map_neg,derivative_one]
    ring
  · rw [map_mul,ex_const h,ex_const hh,map_one,one_mul]

lemma ex_add (h : constantCoeff f = 0) (k : constantCoeff g = 0) : ex (f+g) = ex f * ex g := by
  have hh : constantCoeff (-(f+g)) = 0 := by simp [h,k]
  have hp : constantCoeff (f+g) = 0 := by simp [h,k]
  have : HasUniqueDiv A := .of_module_rat A
  have h3 : ex f * ex g * ex (-(f+g)) = 1 := by
    refine derivative.ext ?_ ?_
    · simp only [Derivation.leibniz,smul_eq_mul,ex_der h,ex_der k,ex_der hh,map_neg,
        map_add,derivative_one];ring
    · rw [map_mul,map_mul,ex_const h,ex_const k,ex_const hh,map_one,one_mul,one_mul]
  calc _ = ex f * ex g * ex (-(f+g)) * ex (f+g) := by rw [h3,one_mul]
    _ = _ := by rw [mul_assoc, mul_comm (ex (-(f+g))), ex_cancel hp,mul_one]

lemma ex_sum {ι : Type} (s : Finset ι) (a : ι → PowerSeries A)
    (h : ∀ i ∈ s, constantCoeff (a i) = 0) :
    ex (∑ i ∈ s, a i) = ∏ i ∈ s, ex (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh (j) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    rw [sum_insert hi,prod_insert hi,ex_add (h i (mem_insert_self ..)) (by rw [map_sum];exact sum_eq_zero hh)]
    rw [ih hh]

lemma log_ex (h : constantCoeff f = 0) : lg (ex f - 1) = f := by
  have hf := HasSubst.of_constantCoeff_zero' h
  have he : ex f - 1 = (PowerSeries.exp A - 1).subst f := by
    rw [subst_sub hf,ex,←coe_substAlgHom hf,map_one]
  rw [lg,he,←subst_comp_subst_apply HasSubst.exp_sub_one hf,subst_log_exp_sub_one,subst_X hf]

lemma ex_inj (h : constantCoeff f = 0) (k : constantCoeff g = 0) (he : ex f = ex g) : f = g :=
  (log_ex h).symm.trans ((congrArg (fun y => lg (y-1)) he).trans (log_ex k))

lemma zero_pow_coeff (h : constantCoeff f = 0) {n d : ℕ} (hd : n < d) :
    PowerSeries.coeff n (f ^ d) = 0 := by
  apply coeff_of_lt_order
  have hh := order_ne_zero_iff_constCoeff_eq_zero.mpr h
  exact lt_of_lt_of_le (by exact_mod_cast hd : (n:ℕ∞) < (d:ℕ∞))
    ((by simpa using nsmul_le_nsmul_right (Order.one_le_iff_ne_zero.mpr hh) d :
      (d:ℕ∞) ≤ d • f.order).trans (le_order_pow f d))

lemma subst_short (h : constantCoeff f = 0) (g : PowerSeries A) {n M : ℕ} (hn : n ≤ M) :
    PowerSeries.coeff n (g.subst f) = ∑ d ∈ range (M+1), PowerSeries.coeff d g * PowerSeries.coeff n (f^d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h)]
  simp only [smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro d hd
  refine mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun h' => hd ?_))
  simp [zero_pow_coeff h (hn.trans_lt h')]

end Shape
end
end PartFormal

section PartSeriesBound
noncomputable section
namespace Shape
open PowerSeries Finset
open scoped Classical
open Finset.HasAntidiagonal

lemma sum_conv {a b c : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (M : ℕ) (hc : ∀ n ≤ M, c n ≤ ∑ p ∈ antidiagonal n, a p.1*b p.2) :
    (∑ n ∈ range (M+1), c n) ≤ (∑ i ∈ range (M+1), a i) * (∑ j ∈ range (M+1), b j) := by
  let s := range (M+1)
  have hd : (↑s : Set ℕ).PairwiseDisjoint (antidiagonal : ℕ → Finset (ℕ × ℕ)) := by
    intro i _ j _ h
    rw [Function.onFun,disjoint_left]
    intro p h1 h2
    exact h ((HasAntidiagonal.mem_antidiagonal.mp h1).symm.trans (HasAntidiagonal.mem_antidiagonal.mp h2))
  have hs : (s.biUnion antidiagonal) ⊆ s ×ˢ s := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [s,mem_product,mem_range] at hn ⊢
    omega
  have he : (∑ p ∈ s ×ˢ s, a p.1*b p.2) = (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := by
    rw [sum_product,sum_mul];simp only [mul_sum]
  refine le_trans ?_ he.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (ha _) (hb _)))
  rw [sum_biUnion hd]
  exact sum_le_sum fun n hn => hc n (by exact Nat.le_of_lt_succ (mem_range.mp hn))

abbrev Wave := ℝ → ℂ
abbrev PS := PowerSeries Wave

lemma wave_sum {ι : Type} (s : Finset ι) (f : ι → Wave) (t : ℝ) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := Finset.sum_apply .. 

def pn (M : ℕ) (r t : ℝ) (f : PS) :=
  ∑ n ∈ range (M+1), r^n * ‖PowerSeries.coeff n f t‖

variable {f g : PS} {r : ℝ} {M : ℕ} {t : ℝ}

lemma pn_nn (hr : 0 ≤ r) (M : ℕ) (t : ℝ) (f : PS) : 0 ≤ pn M r t f :=
  sum_nonneg fun n _ => by positivity

lemma pn_coeff (hr : 0 ≤ r) (f : PS) (t : ℝ) {n : ℕ} (hn : n ≤ M) :
    r^n * ‖PowerSeries.coeff n f t‖ ≤ pn M r t f :=
  single_le_sum (f:=fun j => r^j*‖PowerSeries.coeff j f t‖) (fun _ _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_of_le hn))

@[simp] lemma pn_neg (M : ℕ) (r t : ℝ) (f : PS) : pn M r t (-f) = pn M r t f := by simp [pn]
@[simp] lemma pn_zero (M : ℕ) (r t : ℝ) : pn M r t 0 = 0 := by simp [pn]
@[simp] lemma pn_one (M : ℕ) (r t : ℝ) : pn M r t 1 = 1 := by
  rw [pn,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp
  · intro n hn h
    simp [coeff_one,h]

lemma pn_add (hr : 0 ≤ r) (M : ℕ) (t : ℝ) (f g : PS) :
    pn M r t (f+g) ≤ pn M r t f + pn M r t g := by
  rw [pn,pn,pn,←sum_add_distrib]
  exact sum_le_sum fun n _ => by
    rw [map_add,Pi.add_apply,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)

lemma pn_mul (hr : 0 ≤ r) (M : ℕ) (t : ℝ) (f g : PS) :
    pn M r t (f*g) ≤ pn M r t f * pn M r t g := by
  unfold pn
  apply sum_conv (fun _ => by positivity) (fun _ => by positivity)
  intro n hn
  rw [coeff_mul,wave_sum]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg hr n)).trans
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun p hp => by
    rw [Pi.mul_apply,norm_mul,←HasAntidiagonal.mem_antidiagonal.mp hp,pow_add];ring)

lemma pn_pow (hr : 0 ≤ r) (M : ℕ) (t : ℝ) (f : PS) (d : ℕ) :
    pn M r t (f^d) ≤ (pn M r t f)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ]
    exact (pn_mul hr ..).trans (mul_le_mul_of_nonneg_right ih (pn_nn hr ..))

lemma pn_subst (hr : 0 ≤ r) (M : ℕ) (t : ℝ) (h : constantCoeff f = 0) (g : PS) :
    pn M r t (g.subst f) ≤ ∑ d ∈ range (M+1), ‖PowerSeries.coeff d g t‖ * (pn M r t f)^d := by
  calc
    _ ≤ ∑ n ∈ range (M+1), ∑ d ∈ range (M+1),
        ‖PowerSeries.coeff d g t‖ * (r^n * ‖PowerSeries.coeff n (f^d) t‖) := by
      refine sum_le_sum fun n hn => ?_
      rw [subst_short h g (Nat.le_of_lt_succ (mem_range.mp hn)),wave_sum]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg hr n)).trans
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun d _ => by rw [Pi.mul_apply,norm_mul];ring)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (pn_pow hr ..) (norm_nonneg _)

lemma pn_ex (hr : 0 ≤ r) (M : ℕ) (t : ℝ) (h : constantCoeff f = 0) :
    pn M r t (ex f) ≤ Real.exp (pn M r t f) := by
  apply (pn_subst hr M t h (PowerSeries.exp Wave)).trans
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (pn_nn hr M t f) (M+1))
  refine sum_congr rfl fun d _ => ?_
  rw [coeff_exp]
  simp [Pi.algebraMap_apply,norm_div,div_eq_inv_mul]

lemma lgcoef (n : ℕ) (t : ℝ) : ‖PowerSeries.coeff n (PowerSeries.log Wave) t‖ ≤ 1 := by
  rw [coeff_log]
  split
  · simp
  · rename_i h
    have hp : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    simpa [Pi.algebraMap_apply,norm_div] using (one_div_le_one_div_of_le zero_lt_one hp)

lemma geom2 {u : ℝ} (hu : 0 ≤ u) (h2 : u ≤ 1/2) (M : ℕ) :
    (∑ n ∈ range M, u^n) ≤ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ',←mul_sum,pow_zero]
    nlinarith

lemma pn_lg (hr : 0 ≤ r) (h : constantCoeff f = 0) (hu : pn M r t f ≤ 1/2) :
    pn M r t (lg f) ≤ 2 * pn M r t f := by
  apply (pn_subst hr M t h (PowerSeries.log Wave)).trans
  have hp := pn_nn hr M t f
  rw [sum_range_succ']
  simp only [coeff_zero_eq_constantCoeff,constantCoeff_log,Pi.zero_apply,norm_zero,zero_mul,add_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_right (geom2 hp hu M) hp)
  rw [sum_mul]
  exact sum_le_sum fun n _ => by
    rw [←pow_succ]
    exact mul_le_of_le_one_left (by positivity) (lgcoef ..)

end Shape
end
end PartSeriesBound
