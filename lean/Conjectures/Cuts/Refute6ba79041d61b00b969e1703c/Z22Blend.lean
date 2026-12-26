import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z21Packet
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z17Atomic
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z18Kernel
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z19Support

section PartBlend
noncomputable section
namespace Shape
open Quarter Finset Complex MeasureTheory
open scoped Classical
variable {l h B σ H a L : ℝ} {n : ℕ} {f : Wave} {b : ℝ → ℝ}

lemma draw_sum {ι : Type} (s : Finset ι) (b : ι → ℝ → ℝ) (hb : ∀ i ∈ s, Integrable (b i)) (t : ℝ) :
    draw (fun x => ∑ i ∈ s, b i x) t = ∑ i ∈ s, draw (b i) t := by
  unfold draw average
  simp only [id_eq,ofReal_sum,sum_mul]
  exact integral_finsetSum _ (fun i hi => draw_int (hb i hi) t)

lemma atPr_scale_sum {ι : Type} (s : Finset ι) (b : ι → ℝ → ℝ) (H a r t : ℝ) :
    atPr H a (fun x => r * ∑ i ∈ s, b i x) t = (r:ℂ) * ∑ i ∈ s, atPr H a (b i) t := by
  unfold atPr;rw [sum_comm (s:=s),mul_sum]
  refine sum_congr rfl fun p hp => ?_
  simp only [ofReal_mul,ofReal_sum,←Finset.sum_mul,←Finset.mul_sum];ring

lemma pitch_eq (l : ℝ) (n : ℕ) (B σ : ℝ) (f : Wave) :
    pitch l n B σ f = fun x => (4*normal) * ∑ i ∈ range (n+1),
      slice (slot l i) x * shapePart B σ f x := by
  ext x : 1
  rw [pitch,deck,←sum_mul,mul_assoc]

lemma pitch_int (hf : Smooth l h B f) (n : ℕ) (σ : ℝ) :
    Integrable (pitch l n B σ f) := by
  rw [pitch_eq]
  exact (integrable_finsetSum _ (fun i _ => side_int _ _ hf)).const_mul _

lemma pitch_delta (hf : Smooth l h B f) (n : ℕ) (H a σ t : ℝ) :
    atPr H a (pitch l n B σ f) t - draw (pitch l n B σ f) t =
    (↑(4*normal):ℂ) * ∑ i ∈ range (n+1),
      (atPr H a (fun x => slice (slot l i) x * shapePart B σ f x) t -
        draw (fun x => slice (slot l i) x * shapePart B σ f x) t) := by
  rw [pitch_eq,draw_mul]
  let b := fun (i : ℕ) x => slice (slot l i) x * shapePart B σ f x
  rw [atPr_scale_sum _ b,draw_sum _ b (fun i _ => side_int _ _ hf),←mul_sub,←sum_sub_distrib]

def toll (l : ℝ) (n : ℕ) (B : ℝ) :=
  4*normal*((n:ℝ)+1)*(fare * Real.exp (1-l/2))*(B*tax)

lemma pitch_bound (hf : Smooth l h B f) (hs : |σ| = 1) (hRH : RiemannHypothesis)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hl : 2 ≤ l) (hH : l+n/4 ≤ H) (t : ℝ) :
    ‖atPr H a (pitch l n B σ f) t - draw (pitch l n B σ f) t‖ ≤ toll l n B * growth t := by
  have h1 := normal_pos
  have h2 := tax_pos
  have h3 := fare_pos
  have h4 := growth_pos t
  have h5 := hf.nn
  rw [pitch_delta hf,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ ≤ 4*normal * ∑ _i ∈ range (n+1),
        fare * Real.exp (1-l/2) * growth t * (B*tax) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
      have hu : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      have h0 : a ≤ slot l i := by unfold slot;linarith [Nat.cast_nonneg (α:=ℝ) i]
      have hh : slot l i-a ≤ H := by unfold slot;linarith
      apply (side_bound hf hs hRH h0 hh t).trans
      have he : -(slot l i-a)/2 ≤ 1-l/2 := by unfold slot;linarith [Nat.cast_nonneg (α:=ℝ) i]
      gcongr
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,toll];push_cast;ring

lemma pitch_inverse (hf : Smooth l h B f) (hh : h ≤ l+n/4) :
    draw (pitch l n B 1 f) = f + draw (pitch l n B (-1) f) := by
  have he : pitch l n B 1 f = fun x => density f x + pitch l n B (-1) f x := by
    ext x : 1
    by_cases h : x ∈ Set.Icc l h
    · unfold pitch shapePart
      rw [deck_one h.1 (h.2.trans hh)]
      ring
    · unfold pitch shapePart
      rw [hf.supp.density_out hf.int h];ring
  ext t : 1
  rw [he,draw_add (hf.supp.density_int hf.int) (pitch_int hf n (-1)),
    show draw (density f) = f from hf.inverse,Pi.add_apply]

theorem pitch_pair (hf : Smooth l h B f) (hRH : RiemannHypothesis)
    (hl : 2 ≤ l) (hh : h ≤ l+n/4) (hH : l+n/4 ≤ H) (t : ℝ) :
    ‖atPr H (Real.log 2) (pitch l n B 1 f) t - atPr H 0 (pitch l n B (-1) f) t - f t‖ ≤
      2*toll l n B * growth t := by
  have hp := pitch_bound hf (by simp : |(1:ℝ)| = 1) hRH (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (by linarith [Real.log_two_lt_d9]) hl hH t
  have hm := pitch_bound hf (by simp : |(-1:ℝ)| = 1) hRH (le_refl 0) zero_le_one hl hH t
  rw [pitch_inverse hf hh,Pi.add_apply] at hp
  refine le_trans (le_of_eq ?_) ((norm_sub_le ..).trans ((add_le_add hp hm).trans_eq (by ring)))
  congr 1;ring
end Shape
end
end PartBlend

section PartCoreNorm
noncomputable section
namespace Shape
open Finset Quarter BH04 PowerSeries
open scoped Classical
variable {K k : ℕ} {V R r s η t : ℝ} {ω : Pick K}

lemma pn_mono (hr : 0 ≤ r) (hs : r ≤ s) (M : ℕ) (t : ℝ) (f : PS) :
    pn M r t f ≤ pn M s t f :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hs _) (norm_nonneg _)

lemma Chosen.sb (h : Chosen k V R ω) : 0 < sbase K V := by
  have hp := (aBox_bounds h.hK).hK_pos
  have hv : 0 < V := by linarith [h.hv]
  unfold sbase; positivity

lemma Chosen.norm_pair (h : Chosen k V R ω) (hV : 200 * Real.log (base K) ≤ V)
    (hη : 22/V ≤ η) (M : ℕ) (t : ℝ) :
    pn M (1/sbase K V) t (coreP k ω) ≤ 3 * (1+|t|)^η ∧
    pn M (1/sbase K V) t (recip k ω) ≤ 3 * (1+|t|)^η := by
  have hp := h.sb
  have ht := Real.exp_le_exp.mpr (h.log_norm hV hη M t)
  rw [Real.exp_add,mul_comm η, ←Real.rpow_def_of_pos (by positivity : 0 < 1+|t|)] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9] :
    Real.exp 1 ≤ 3) (by positivity))
  constructor
  · rw [←coreP_ex]
    exact (pn_ex (by positivity) M t (coreLog_const ..)).trans hh
  · rw [recip]
    refine (pn_ex (by positivity) M t (f:=-coreLog k ω) (by rw [map_neg,coreLog_const,neg_zero])).trans ?_
    rw [pn_neg]; exact hh

lemma Chosen.pair_sqrt (h : Chosen k V R ω) (hV : 200 * Real.log (base K) ≤ V)
    (M : ℕ) (t : ℝ) :
    pn M (1/sbase K V) t (coreP k ω) ≤ 3 * Real.sqrt (1+|t|) ∧
    pn M (1/sbase K V) t (recip k ω) ≤ 3 * Real.sqrt (1+|t|) := by
  have hv : 0 < V := by linarith [h.hv]
  have he : 22/V ≤ 1/2 := by
    rw [div_le_iff₀ hv];unfold base at hV; linarith [(aBox_bounds h.hK).hlogN]
  rw [Real.sqrt_eq_rpow]
  exact h.norm_pair hV he M t

lemma Chosen.core_bound (h : Chosen k V R ω) (hV : 200 * Real.log (base K) ≤ V)
    (hη : 22/V ≤ η) (l : ℕ) (t : ℝ) :
    ‖PowerSeries.coeff l (coreP k ω) t‖ ≤ (sbase K V)^l * (3 * (1+|t|)^η) := by
  have hp := h.sb
  have hh := (pn_coeff (by positivity : 0 ≤ 1/sbase K V) _ t le_rfl).trans
    (h.norm_pair hV hη l t).1
  rwa [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at hh

end Shape
end
end PartCoreNorm

section PartHighPass
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

variable {K k l : ℕ} {V R r t : ℝ} {ω : Pick K}

def flat (R : ℝ) (f : PS) : PS :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff n f * kernel R n
lemma flat_const (R : ℝ) (f : PS) : constantCoeff (flat R f) = 0 := by
  rw [←coeff_zero_eq_constantCoeff,flat,coeff_mk,ite_eq_left rfl]
lemma flat_coeff (R : ℝ) (f : PS) (hl : 1 ≤ l) :
    PowerSeries.coeff l (flat R f) = PowerSeries.coeff l f * kernel R l := by
  rw [flat,coeff_mk,ite_eq_right (by omega)]
def banded (k : ℕ) (R : ℝ) (ω : Pick K) := coreP k ω - flat R (coreP k ω)
def ratioP (k : ℕ) (R : ℝ) (ω : Pick K) := -(flat R (coreP k ω) * recip k ω)
def correctP (k : ℕ) (R : ℝ) (ω : Pick K) := lg (ratioP k R ω)

lemma ratioP_const (k : ℕ) (R : ℝ) (ω : Pick K) : constantCoeff (ratioP k R ω) = 0 := by
  rw [ratioP,map_neg,map_mul,flat_const,zero_mul,neg_zero]
lemma correctP_const (k : ℕ) (R : ℝ) (ω : Pick K) : constantCoeff (correctP k R ω) = 0 :=
  lg_const (ratioP_const ..)

theorem cancel_identity (k : ℕ) (R : ℝ) (ω : Pick K) :
    coreP k ω * ex (correctP k R ω) = banded k R ω := by
  rw [correctP,ex_log (ratioP_const ..),ratioP,mul_add,mul_one,mul_neg,
    mul_left_comm (coreP k ω),coreP_recip,mul_one,banded,sub_eq_add_neg]

lemma banded_coeff (k : ℕ) (R : ℝ) (ω : Pick K) (hl : 1 ≤ l) :
    PowerSeries.coeff l (banded k R ω) = PowerSeries.coeff l (coreP k ω) * (1-kernel R l) := by
  rw [banded,map_sub,flat_coeff R _ hl,mul_sub,mul_one]

lemma flat_factor (hr : 0 < r) (hR : 1 ≤ R) (hl : 1 ≤ l) (t : ℝ) :
    (1+|t|)^4 * ((1/(r*R^5))^l * ‖kernel R l t‖) ≤ 6561/R * (1/r)^l := by
  have hp : 0 < R := by linarith
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (kernel_decay hR l t) (by positivity : 0 ≤ (1/(r*R^5))^l)).trans
  calc
    _ = 6561/R^l * (1/r)^l := by
      rw [div_pow,mul_pow,one_pow,div_pow,one_pow,←pow_mul R,←pow_mul R]
      field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hp (le_self_pow₀ hR (by omega))) (by positivity)

lemma pn_flat (hr : 0 < r) (hR : 1 ≤ R) (M : ℕ) (t : ℝ) (f : PS) :
    (1+|t|)^4 * pn M (1/(r*R^5)) t (flat R f) ≤
      6561/R * pn M (1/r) t f := by
  have hp : 0 < R := by linarith
  rw [pn,pn,mul_sum,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    rw [coeff_zero_eq_constantCoeff,flat_const,Pi.zero_apply,norm_zero,mul_zero,mul_zero]
    positivity
  rw [flat_coeff R f h,Pi.mul_apply,norm_mul,mul_comm ‖PowerSeries.coeff n f t‖,←mul_assoc,←mul_assoc,←mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (flat_factor hr hR h t)
    (norm_nonneg (PowerSeries.coeff n f t))

end Shape
end
end PartHighPass

section PartHighEst
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical
variable {K k l : ℕ} {V R r t : ℝ} {ω : Pick K}

def bigBase (K : ℕ) (V R : ℝ) := sbase K V * R^5

lemma Chosen.bigBase_pos (h : Chosen k V R ω) : 0 < bigBase K V R :=
  mul_pos h.sb (pow_pos (by linarith [h.hr]) _)

lemma Chosen.ratio_norm (h : Chosen k V R ω) (hV : 200 * Real.log (base K) ≤ V)
    (hR : 200000 ≤ R) (M : ℕ) (t : ℝ) :
    (1+|t|)^3 * pn M (1/bigBase K V R) t (ratioP k R ω) ≤ 1/2 := by
  have hr : 0 < R := by linarith
  have hs := h.sb
  have hp := h.bigBase_pos
  have he : 1/bigBase K V R ≤ 1/sbase K V :=
    one_div_le_one_div_of_le hs (le_mul_of_one_le_right hs.le (one_le_pow₀ h.hr))
  have ⟨ha,hb⟩ := h.pair_sqrt hV M t
  have h1 := (pn_flat hs h.hr M t (coreP k ω)).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))
  have h2 := (pn_mono (by positivity) he M t (recip k ω)).trans hb
  have h3 : 0 < 1+|t| := by positivity
  apply le_of_mul_le_mul_left _ h3
  rw [←mul_assoc,←pow_succ',ratioP,pn_neg]
  apply (mul_le_mul_of_nonneg_left (pn_mul (by positivity) ..) (by positivity)).trans
  rw [←mul_assoc]
  refine (mul_le_mul h1 h2 (pn_nn (by positivity) ..) (by positivity)).trans ?_
  calc
    _ = 59049 / R * (1+|t|) := by
      rw [mul_assoc,←sq,mul_pow,Real.sq_sqrt h3.le];ring
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hr];linarith) h3.le

lemma Chosen.correct_norm (h : Chosen k V R ω) (hV : 200 * Real.log (base K) ≤ V)
    (hR : 200000 ≤ R) (M : ℕ) (t : ℝ) :
    (1+|t|)^3 * pn M (1/bigBase K V R) t (correctP k R ω) ≤ 1 := by
  have hp := h.bigBase_pos
  have h1 := h.ratio_norm hV hR M t
  have h2 : 1 ≤ (1+|t|)^3 := one_le_pow₀ (by simp)
  have hh := (le_mul_of_one_le_left (pn_nn (by positivity : 0 ≤ 1/bigBase K V R) M t
    (ratioP k R ω)) h2).trans h1
  exact (mul_le_mul_of_nonneg_left (pn_lg (by positivity) (ratioP_const ..) hh)
    (by positivity : 0 ≤ (1+|t|)^3)).trans (by linarith)

theorem Chosen.correct_decay (h : Chosen k V R ω) (hV : 200 * Real.log (base K) ≤ V)
    (hR : 200000 ≤ R) (j : ℕ) (t : ℝ) :
    ‖PowerSeries.coeff j (correctP k R ω) t‖ ≤ (bigBase K V R)^j / (1+|t|)^3 := by
  have hp := h.bigBase_pos
  have hh := (mul_le_mul_of_nonneg_left
    (pn_coeff (by positivity : 0 ≤ 1/bigBase K V R) (correctP k R ω) t le_rfl)
    (by positivity : 0 ≤ (1+|t|)^3)).trans (h.correct_norm hV hR j t)
  rw [div_pow,one_pow,one_div,←div_eq_inv_mul,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm] at hh
  exact (le_div_iff₀ (by positivity)).mpr hh

end Shape
end
end PartHighEst

section PartHorizon
noncomputable section
namespace Shape
open Quarter Finset PowerSeries
open scoped Classical
variable {K k n : ℕ} {ω : Pick K} {V R l h : ℝ} {P : PS}

lemma strip_flat (hp : Strip l h P) (hR : 1 ≤ R) :
    Strip l (h+1) (flat R P) := by
  intro n
  rcases Nat.eq_zero_or_pos n with h0|hn
  · subst n;rw [coeff_zero_eq_constantCoeff,flat_const];exact (encl_zero ..).supp
  rw [flat_coeff _ _ hn]
  apply ((hp n).mul (kernel_encl hR n).supp).mono
  · simp
  rw [mul_add,mul_one]
  exact add_le_add_right ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hR (n:=n))).trans
    (by simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn))) _

lemma log9 : Real.log 9 ≤ 3 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 4)
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma horizon (hK : minK ≤ (K:ℝ)) (e : BlkIdx K) :
    Real.log (base K) ≤ Real.log (mBlk K e) ∧ Real.log (mBlk K e) ≤ Real.log (base K)+3 := by
  have hb := (aBox_bounds hK).hN_pos
  have hm := (blk_basic_bounds hK).1 e
  refine ⟨Real.log_le_log hb hm.1,(Real.log_le_log (hb.trans_le hm.1) hm.2).trans ?_⟩
  rw [Real.log_mul (by norm_num) hb.ne',add_comm]
  exact add_le_add_right log9 _

lemma strip_coreLog (hK : minK ≤ (K:ℝ)) (k : ℕ) (ω : Pick K) :
    Strip (Real.log (base K)) (Real.log (base K)+3) (coreLog k ω) := by
  apply strip_block
  intro e _
  exact ((encl_atom _).supp.mono (horizon hK e).1 (horizon hK e).2).smul _

lemma strip_core (hK : minK ≤ (K:ℝ)) (k : ℕ) (ω : Pick K) :
    Strip (Real.log (base K)) (Real.log (base K)+3) (coreP k ω) := by
  rw [←coreP_ex]
  exact (strip_coreLog hK k ω).ex (coreLog_const ..)

lemma strip_correct (hK : minK ≤ (K:ℝ)) (k : ℕ) (ω : Pick K) (hR : 1 ≤ R) :
    Strip (Real.log (base K)) (Real.log (base K)+4) (correctP k R ω) := by
  have hr := (strip_coreLog hK k ω).neg.ex (by rw [map_neg,coreLog_const,neg_zero])
  apply Strip.lg _ (ratioP_const ..)
  apply Strip.neg
  rw [show Real.log (base K)+4 = Real.log (base K)+3+1 by ring]
  exact (strip_flat (strip_core hK k ω) hR).mul (hr.mono le_rfl (by linarith))

lemma strip_banded (hK : minK ≤ (K:ℝ)) (k : ℕ) (ω : Pick K) (hR : 1 ≤ R) :
    Strip (Real.log (base K)) (Real.log (base K)+4) (banded k R ω) := by
  rw [←cancel_identity]
  exact ((strip_core hK k ω).mono le_rfl (by linarith)).mul
    ((strip_correct hK k ω hR).ex (correctP_const ..))
end Shape
end
end PartHorizon

section PartSquareWave
noncomputable section
namespace Shape
open Quarter Complex MeasureTheory Set
open scoped Classical
variable {K k : ℕ}

def blockL (K : ℕ) := Real.log (base K)
def ampSquare (K k : ℕ) (u : ℝ) := (MBlk K k:ℝ)*(win u * Real.exp u)
def squareWave (K k : ℕ) : Wave := fun t =>
  (MBlk K k:ℂ) * atom (Real.log 3+blockL K) (2*t) * W (1 + (↑(2*t):ℂ)*I)

lemma ampSquare_int (K k : ℕ) : Integrable (ampSquare K k) := by
  have hc : Continuous (ampSquare K k) :=
    continuous_const.mul (win_cont.mul Real.continuous_exp)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (0:ℝ) (1/2)) isCompact_Icc
  intro x hx
  have hm := win_in (u:=x) (fun h => hx (by simp [ampSquare,h]))
  exact ⟨hm.1.le,hm.2.le⟩

lemma squareWave_eq (K k : ℕ) :
    squareWave K k = average volume (ampSquare K k) (fun x => 2*(Real.log 3 + blockL K + x)) := by
  ext t : 1
  unfold squareWave W transform average
  rw [←integral_const_mul]
  congr 1;ext x : 1
  unfold ampSquare
  have he : atom (2*(Real.log 3 + blockL K + x)) t =
      atom (Real.log 3 + blockL K) (2*t) * Complex.exp ((↑(2*t):ℂ)*I*x) := by
    unfold atom osc
    rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [he,add_mul,one_mul,Complex.exp_add]
  push_cast;ring

lemma squareWave_supp (K k : ℕ) :
    Supp (2*blockL K) (2*(blockL K+4)) (squareWave K k) := by
  rw [squareWave_eq]
  refine (encl_average (ampSquare_int ..) (by fun_prop) ?_).supp
  filter_upwards with x hx
  have hs := win_in (u:=x) (fun h => hx (by simp [ampSquare,h]))
  constructor
  · linarith [hs.1,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  · linarith [hs.2,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

lemma squareWave_smooth (h : Raw K k) :
    Smooth (2*blockL K) (2*(blockL K+4)) (1200*K) (squareWave K k) := by
  refine ⟨squareWave_supp ..,by positivity,?_⟩
  intro t
  rw [squareWave,norm_mul,norm_mul,atom_norm,mul_one,norm_natCast]
  have he : |t| ≤ ‖1 + (↑(2*t):ℂ)*I‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    simp only [add_im,one_im,mul_I_im,ofReal_re,zero_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg t]
  refine (mul_le_mul h.hM (W_bound (by simp)) (norm_nonneg _) (by positivity)).trans ?_
  rw [←mul_div_assoc,mul_comm (K:ℝ)]
  gcongr

lemma Raw.logbig (h : Raw K k) : 40000 ≤ blockL K := (aBox_bounds h.hK).hlogN

def fixWave {K : ℕ} (k : ℕ) (R : ℝ) (ω : Pick K) (j : ℕ) : Wave :=
  PowerSeries.coeff j (correctP k R ω) - if j = 2 then squareWave K k else 0
def fixBound (K : ℕ) (V R : ℝ) (j : ℕ) := (40*bigBase K V R)^j

lemma Chosen.fix_smooth {V R : ℝ} {ω : Pick K} (h : Chosen k V R ω)
    (hV : 200 * blockL K ≤ V) (hR : 200000 ≤ R) (j : ℕ) :
    Smooth (j*blockL K) (j*(blockL K+4)) (fixBound K V R j) (fixWave k R ω j) := by
  have hp := h.bigBase_pos
  have hc : Smooth (j*blockL K) (j*(blockL K+4)) (bigBase K V R ^ j)
      (PowerSeries.coeff j (correctP k R ω)) := by
    refine ⟨strip_correct h.hK k ω h.hr j,by positivity,fun t =>
      (h.correct_decay hV hR j t).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by simp) (by decide)))⟩
  rw [fixWave,fixBound]
  split
  · subst j
    rw [Nat.cast_ofNat] at hc ⊢
    have hs := hc.sub (squareWave_smooth h.toRaw)
    have hv := h.hv
    have hk : (K:ℝ) ≤ bigBase K V R ^ 2 := by
      have hh : Real.sqrt K ≤ bigBase K V R := by
        unfold bigBase sbase
        exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ V)).trans
          (le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (one_le_pow₀ h.hr))
      simpa using pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
    exact ⟨hs.supp,by positivity,fun t => (hs.decay t).trans
      (div_le_div_of_nonneg_right (by nlinarith) (by positivity))⟩
  · rw [sub_zero]
    exact ⟨hc.supp,by positivity,fun t => (hc.decay t).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hp.le (by linarith) _) (by positivity))⟩

end Shape
end
end PartSquareWave
