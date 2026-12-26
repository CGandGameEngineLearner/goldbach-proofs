import Conjectures.TriangleLogSaving.Br01.Z04Driver
import Conjectures.TriangleLogSaving.Br01.Z03Cube
import Conjectures.TriangleLogSaving.Rsv1Cut1
import Conjectures.TriangleLogSaving.Rsv1Cut3
import Conjectures.TriangleLogSaving.Mbr10.Digamma

section PartGroup
noncomputable section
namespace Osc.Tiny
open Real MeasureTheory Filter Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : (ι → ℝ) → ℝ} {d : ℝ}

structure Patch (F : (ι → ℝ) → ℝ) where
  ids : Finset ι
  ne : ids.Nonempty
  f : Continuous F
  c : ι → ℝ
  a : ι → ℝ
  pos : ∀ i ∈ ids, c i ≠ 0
  size : ∀ i ∈ ids, (c i)⁻¹^2 ≤ 8 * ids.card
  wave : ∀ i ∈ ids, ∀ x, ∃ b, ∀ t, F (Function.update x i t) = b + c i*cwave (a i) t

namespace Patch
variable (p : Patch F)

def vec (i : ι) (t : ℝ) := cwave (p.a i) t / p.c i
def score (x : ι → ℝ) := ∑ i ∈ p.ids, p.vec i (x i)
lemma vec_cont (i : ι) : Continuous (p.vec i) := (cwave_cont _).div_const _
lemma score_cont : Continuous p.score :=
  continuous_finsetSum _ (fun i _ => (p.vec_cont i).comp (continuous_apply i))

lemma sq : (∫ x, p.score x ^ 2 ∂cube ι) ≤ 8 * (p.ids.card:ℝ)^2 := by
  apply (orth_bound p.ids p.vec p.vec_cont ?_ (fun _ => 8 * p.ids.card) ?_).trans
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · intro i hi
    simp [vec,integral_div,cwave_mean]
  intro i hi t
  rw [vec,div_eq_mul_inv,mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))).trans (p.size i hi)

lemma cost (hd : 0 < d) : (∫ x, out d (F x) * p.score x ∂cube ι) ≤ 6 * p.ids.card := by
  let m : ℝ := p.ids.card
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr p.ne)
  have hi : Integrable (fun x => out d (F x)*p.score x) (cube ι) :=
    cube_int (((out_cont hd).comp p.f).mul p.score_cont)
  have hj : Integrable (fun x => p.score x^2) (cube ι) := cube_int (p.score_cont.pow 2)
  have hk : ∀ x, 2*m*(out d (F x)*p.score x) ≤ 4*m^2 + p.score x^2 := by
    intro x
    have hb : (out d (F x))^2 ≤ 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (out d (F x)),out_bound d (F x)]
    nlinarith [sq_nonneg (m*out d (F x) - p.score x), mul_le_mul_of_nonneg_left hb (sq_nonneg m)]
  have hh := integral_mono (hi.const_mul (2*m)) ((integrable_const (4*m^2)).add hj) hk
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add (integrable_const _) hj,integral_const,probReal_univ,
    one_smul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
  change _ ≤ 2 * m * (6*m)
  have hl : (∫ x, p.score x ^ 2 ∂cube ι) ≤ 8 * m^2 := p.sq
  linarith

include p in
lemma hit_bound (hd : 0 < d) : (∫ x, hit d (F x) ∂cube ι) ≤ 130 := by
  have hh := sum_le_sum (fun i hi => charge hd p.f i _ _ (p.pos i hi) (p.wave i hi))
  have hi (i : ι) (_ : i ∈ p.ids) :
      Integrable (fun x => out d (F x) * (cwave (p.a i) (x i) / p.c i)) (cube ι) :=
    cube_int (((out_cont hd).comp p.f).mul ((p.vec_cont i).comp (continuous_apply i)))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← integral_finsetSum _ hi] at hh
  simp only [← mul_sum] at hh
  have hm : 0 < (p.ids.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr p.ne)
  apply le_of_mul_le_mul_left _ hm
  apply hh.trans
  have ha := p.cost hd
  unfold score vec at ha
  linarith
end Patch
end Osc.Tiny
end
end PartGroup

section PartNeg
noncomputable section
namespace Osc.Tiny
open MeasureTheory Filter
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : (ι → ℝ) → ℝ}

namespace Patch
variable (p : Patch F)
include p

lemma upper_int : (∫⁻ x, upper (F x) ∂cube ι) ≤ ENNReal.ofReal 130 := by
  let g := fun n x => ENNReal.ofReal (hit (step n) (F x))
  have hm (n : ℕ) : Measurable (g n) :=
    ((hit_cont (step_pos n)).comp p.f).measurable.ennreal_ofReal
  have hmon : Monotone g := fun _ _ h x => hit_mono (F x) h
  unfold upper
  rw [lintegral_iSup hm hmon]
  refine iSup_le fun n => ?_
  have hi : Integrable (fun x => hit (step n) (F x)) (cube ι) :=
    cube_int ((hit_cont (step_pos n)).comp p.f)
  unfold g
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · exact ENNReal.ofReal_le_ofReal (p.hit_bound (step_pos n))
  exact Eventually.of_forall (fun x => by change 0 ≤ hit _ _; unfold hit; have := step_pos n; positivity)

lemma ae_ne : ∀ᵐ x ∂cube ι, F x ≠ 0 := by
  have hm : Measurable (fun x => upper (F x)) :=
    Measurable.iSup (fun n => ((hit_cont (step_pos n)).comp p.f).measurable.ennreal_ofReal)
  filter_upwards [ae_lt_top hm (p.upper_int.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
  intro h
  simp [h,upper_zero] at hx

lemma negative {G : (ι → ℝ) → ℂ} (hg : Continuous G) (hr : ∀ x, (G x).re = F x) :
    (∀ᵐ x ∂cube ι, G x ≠ 0) ∧
    Integrable (fun x => ‖G x‖^(-(1/12):ℝ)) (cube ι) ∧
    (∫ x, ‖G x‖^(-(1/12):ℝ) ∂cube ι) ≤ 130 := by
  let A := fun x => ‖G x‖^(-(1/12):ℝ)
  have hh : (∫⁻ x, ENNReal.ofReal (A x) ∂cube ι) ≤ ENNReal.ofReal 130 := by
    refine le_trans (lintegral_mono_ae ?_) p.upper_int
    filter_upwards [p.ae_ne] with x hx
    apply le_trans _ (upper_pos hx)
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hx)
      (by rw [← hr]; exact Complex.abs_re_le_norm _) (by norm_num)
  have hm : AEStronglyMeasurable A (cube ι) := (hg.norm.measurable.pow_const _).aestronglyMeasurable
  have hn : 0 ≤ᵐ[cube ι] A := Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨?_, ⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr
    (hh.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  · filter_upwards [p.ae_ne] with x hx
    exact fun h => hx (by rw [← hr,h]; rfl)
  change (∫ x, A x ∂cube ι) ≤ 130
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal (by norm_num))
end Patch
end Osc.Tiny
end
end PartNeg

section PartField
noncomputable section
namespace Osc
open MeasureTheory Finset Complex Rsv
open PrimeRows (X angle)
open scoped Classical

def remTerm (K : ℕ) (z : ℂ) : ℂ :=
  (-1:ℂ)^(K-1) * RSWindow.Y z ^ (-1/4:ℂ) * RSWindow.C (RSWindow.P K z)

def term (G : ℂ → ℂ) (a : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)

def field (G : ℂ → ℂ) (K : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  remTerm K z + ∑ n ∈ Finset.Icc 1 K, term G a z n

def rnd (G : ℂ → ℂ) (K : ℕ) (d : ℕ → ℝ) (x : X K) : ℂ → ℂ :=
  field G K (angle 2 x + d)

variable {K : ℕ} {G : ℂ → ℂ} {d : ℕ → ℝ}

lemma angle_cont (n : ℕ) : Continuous (fun x : X K => angle 2 x n) := by
  unfold angle PrimeRows.coord
  simp only [p_two,sum_singleton]
  split_ifs <;> fun_prop

lemma rnd_cont (G : ℂ → ℂ) (K : ℕ) (d : ℕ → ℝ) (z : ℂ) :
    Continuous (fun x => rnd G K d x z) := by
  unfold rnd field
  refine continuous_const.add (continuous_finsetSum _ (fun n hn => ?_))
  have ha := angle_cont (K := K) n
  simp only [term,Pi.add_apply]
  fun_prop

def offset (G : ℂ → ℂ) (d : ℕ → ℝ) (z : ℂ) (n : ℕ) :=
  th G z + (d n:ℂ) - z * (Real.log n:ℂ)
def level (G : ℂ → ℂ) (d : ℕ → ℝ) (z : ℂ) (n : ℕ) :=
  2*Real.cosh (offset G d z n).im / Real.sqrt n

lemma cos_real (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  rw [Complex.cos_eq,← ofReal_cos,← ofReal_cosh,← ofReal_sin,← ofReal_sinh]
  simp only [sub_re,mul_re,ofReal_re,ofReal_im, I_re,I_im,mul_im]
  ring

lemma term_real (G : ℂ → ℂ) (a d : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    (term G (a+d) z n).re = level G d z n * Real.cos ((offset G d z n).re + a n) := by
  rw [term, Pi.add_apply,ofReal_add,show th G z + ((a n:ℂ) + d n) - z*(Real.log n:ℂ) =
    offset G d z n + a n by unfold offset;ring,div_ofReal_re]
  simp [level,cos_real]
  ring

lemma num_projection {i : Fin (K+1)} (hK : 16 ≤ K) (hi : i ∈ upperOdd K)
    (z : ℂ) (x : X K) : ∃ b, ∀ t, (rnd G K d (Function.update x i t) z).re =
      b + level G d z i.val * Tiny.cwave (offset G d z i.val).re t := by
  have hm : i.val ∈ Icc 1 K := by
    have := upperOdd_large hK hi
    exact mem_Icc.mpr (by omega)
  refine ⟨(remTerm K z).re + ∑ n ∈ (Icc 1 K).erase i.val, (term G (angle 2 x+d) z n).re, ?_⟩
  intro t
  let a := angle 2 (Function.update x i t)
  have h₀ : (term G (a+d) z i.val).re =
      level G d z i.val * Tiny.cwave (offset G d z i.val).re t := by
    rw [term_real, show a i.val = _ from lone hK hi x t]; rfl
  have he : (∑ n ∈ (Icc 1 K).erase i.val, (term G (a+d) z n).re) =
      ∑ n ∈ (Icc 1 K).erase i.val, (term G (angle 2 x+d) z n).re := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hne,hn⟩ := mem_erase.mp hn
    have ha : a n = angle 2 x n := elsewhere hK hi hn hne x t
    simp only [term,Pi.add_apply,ha]
  change (remTerm K z + ∑ n ∈ Icc 1 K, term G (a+d) z n).re = _
  rw [add_re,re_sum,← sum_erase_add _ _ hm, ← add_assoc,he,h₀]
end Osc
end
end PartField

section PartZone
noncomputable section
namespace Osc
open Complex Real RSWindow
variable {K : ℕ} {z : ℂ}

structure Zone (K : ℕ) (z : ℂ) : Prop where
  large : 1000 ≤ K
  lo : 2*Real.pi*K^2 - 128 ≤ z.re
  hi : z.re ≤ 2*Real.pi*((K:ℝ)+1)^2 + 128
  thin : |z.im| < 1/2

namespace Zone
variable (h : Zone K z)
include h
lemma k : (1000:ℝ) ≤ K := by exact_mod_cast h.large
lemma xpos : 1 < z.re := by
  have hk : 1000^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) h.k 2
  have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (K:ℝ))
  linarith [h.lo]

lemma below : (K:ℝ)^2-32 ≤ (Y z).re := by
  rw [yr,le_div_iff₀ (by positivity)]
  linarith [h.lo,Real.pi_gt_three]
lemma above : (Y z).re ≤ ((K:ℝ)+1)^2+32 := by
  rw [yr,div_le_iff₀ (by positivity)]
  linarith [h.hi,Real.pi_gt_three]
lemma ylarge : (K:ℝ)^2/2 ≤ (Y z).re := by
  nlinarith [h.below,h.k]
lemma ypos : 0 < (Y z).re := by rw [yr]; exact div_pos (by linarith [h.xpos]) (by positivity)
lemma ythin : |(Y z).im| ≤ 1 := by
  rw [Y,show (2*(Real.pi:ℂ)) = ((2*Real.pi:ℝ):ℂ) by push_cast;rfl,div_ofReal_im,
    abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi), div_le_iff₀ (by positivity)]
  linarith [h.thin,Real.pi_gt_three]

lemma yclose : ‖Y z - (K:ℂ)^2‖ ≤ 3*(K:ℝ) := by
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,← Nat.cast_pow,natCast_re,natCast_im,sub_zero,Nat.cast_pow]
  have hp := abs_le.mpr (show -(2*(K:ℝ)+34) ≤ (Y z).re - (K:ℝ)^2 ∧
      (Y z).re - (K:ℝ)^2 ≤ 2*K+34 by constructor <;> nlinarith [h.k,h.above,h.below])
  linarith [h.k,h.ythin]
end Zone

lemma sqrt_re_pos {y : ℂ} (hy : 0 < y.re) : 0 < (y^(1/2:ℂ)).re := by
  have hn : y ≠ 0 := fun h => by simp [h] at hy
  rw [Complex.cpow_def_of_ne_zero hn, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  rw [show (Complex.log y*(1/2:ℂ)).im = y.arg/2 by simp [Complex.log_im]; ring]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

def patchBox := {w : ℂ | -(1/5) ≤ w.re ∧ w.re ≤ 6/5 ∧ |w.im| ≤ 1}

lemma Zone.loc (h : Zone K z) : P K z ∈ patchBox := by
  let b := Y z ^ (1/2:ℂ)
  have hb : b^2 = Y z := by unfold b; rw [one_div,cpow_ofNat_inv_pow]
  have hp : 0 < b.re := sqrt_re_pos h.ypos
  have he : b.re^2 - b.im^2 = (Y z).re := by rw [← hb];simp [sq]
  have hi : 2*b.re*b.im = (Y z).im := by rw [← hb];simp [sq]; ring
  have h₁ : (K:ℝ)-1/5 ≤ b.re := by nlinarith [h.below,h.k,sq_nonneg b.im]
  have h₂ : |b.im| ≤ 1 := by
    have h₀ := h.ythin
    rw [← hi,abs_mul,abs_of_pos (by positivity : 0 < 2*b.re)] at h₀
    nlinarith [h.k,abs_nonneg b.im]
  have h₃ : b.re ≤ (K:ℝ)+6/5 := by nlinarith [h.above,h.k,sq_abs b.im,abs_nonneg b.im]
  change (b-K) ∈ patchBox
  simp only [patchBox,Set.mem_ofPred_eq,sub_re,sub_im,natCast_re,natCast_im,sub_zero]
  exact ⟨by linarith,by linarith,h₂⟩
end Osc
end
end PartZone

section PartDig
noncomputable section
namespace Osc
open Complex Filter Topology
open Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.RSBounds.BacklundZeta23

lemma log_high {m : ℝ} (hm : 0 < m) {v w : ℂ}
    (hv : m ≤ v.im ∧ m ≤ w.im ∨ v.im ≤ -m ∧ w.im ≤ -m) :
    ‖Complex.log w - Complex.log v‖ ≤ m⁻¹ * ‖w-v‖ := by
  have H (S : Set ℂ) (hc : Convex ℝ S) (hi : ∀ z ∈ S, m ≤ |z.im|) (h₁ : v ∈ S) (h₂ : w ∈ S) :
      ‖Complex.log w - Complex.log v‖ ≤ m⁻¹ * ‖w-v‖ := by
    have hs (z) (hz : z ∈ S) : z ∈ slitPlane :=
      mem_slitPlane_iff.mpr (.inr (abs_pos.mp (hm.trans_le (hi z hz))))
    refine hc.norm_image_sub_le_of_norm_deriv_le (fun z hz =>
      (hasDerivAt_log (hs z hz)).differentiableAt) ?_ h₁ h₂
    intro z hz
    rw [deriv_log (hs z hz),norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hm ((hi z hz).trans (abs_im_le_norm _))
  rcases hv with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact H _ (convex_halfSpace_im_ge m) (fun z hz => le_trans hz (le_abs_self _)) h₁ h₂
  exact H _ (convex_halfSpace_im_le (-m))
    (fun z hz => le_trans (by change z.im ≤ -m at hz; linarith : m ≤ -z.im) (neg_le_abs _)) h₁ h₂

lemma psi_high {w : ℂ} {m : ℝ} (hm : 1 ≤ m) (hr : 0 < w.re) (hi : m ≤ |w.im|) :
    ‖digamma w - Complex.log w‖ ≤ 4/m := by
  have hp := zero_lt_one.trans_le hm
  have hn := hi.trans (abs_im_le_norm _)
  have hw := hp.trans_le hn
  have hd := StirlingVert.digamma_stirling hr (by linarith)
  have h₁ : ‖(1/2:ℂ)/w‖ ≤ 1/m := by
    rw [norm_div]
    exact div_le_div₀ zero_le_one (by norm_num) hp hn
  have h₂ : 3/w.im^2 ≤ 3/m := by
    apply div_le_div_of_nonneg_left (by norm_num) hp
    nlinarith [sq_abs w.im]
  have he := norm_sub_le (digamma w - Complex.log w + (1/2:ℂ)/w) ((1/2:ℂ)/w)
  rw [add_sub_cancel_right] at he
  exact he.trans ((add_le_add (hd.trans h₂) h₁).trans_eq (by ring))

lemma gamma_der {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt G (digamma z) z := by
  have he : (fun w => Complex.exp (G w)) =ᶠ[𝓝 z] Gamma := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact (hg.2 w hw).2
  have hh := (hg.2 z hz).1.hasDerivAt.cexp.congr_of_eventuallyEq he.symm
  apply (hg.2 z hz).1.hasDerivAt.congr_deriv
  rw [digamma_def,logDeriv_apply,hh.deriv,(hg.2 z hz).2,
    mul_comm, mul_div_cancel_right₀ _ (Gamma_ne_zero_of_re_pos hz)]
end Osc
end
end PartDig
