import Conjectures.TriangleLogSaving.Is2.Z12Rows
import Conjectures.TriangleLogSaving.Is2.Z11Mixed

section PartInkLog
noncomputable section
namespace Extend
open Shape Quarter Finset PowerSeries
open scoped Classical
variable {K j l : ℕ}

lemma mon_dilate {A : Type} [CommRing A] (d : ℕ) (v : A) (k : ℕ) :
    mon d v ^ k = mon (d*k) (v^k) := by rw [mon,mon,mul_pow,map_pow,pow_mul]

def firstRate := 1/4+30*chip
namespace ArrayP
variable (a : ArrayP K)
lemma sketch_coeff (ω : a.Toss) (l : ℕ) (t : ℝ) :
    PowerSeries.coeff l (a.sketch ω) t =
    ∑ k ∈ range (l+1), PowerSeries.coeff k (PowerSeries.log Wave) t *
      ∑ i ∈ a.multiple l k, a.ink ω i t ^ k := by
  have he (i) : PowerSeries.coeff l (lg (mon (a.d i) (a.ink ω i))) =
      ∑ k ∈ range (l+1), PowerSeries.coeff k (PowerSeries.log Wave) *
        (if l = a.d i*k then a.ink ω i ^ k else 0) := by
    rw [lg,subst_short (mon_const (Nat.ne_of_gt (a.pos i)) _) _ le_rfl]
    simp_rw [mon_dilate,read_mon]
  rw [sketch,map_sum]
  simp_rw [he]
  rw [sum_comm,wave_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [wave_sum,multiple,sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply];split <;> simp

variable {a} {ω : a.Toss}
lemma Calm.multiple (hc : a.Calm ω) (hl : 1 ≤ l) (k : ℕ) (t : ℝ) :
    ‖∑ i ∈ a.multiple l k, a.ink ω i t ^ k‖ ≤ 3*sigmaB K l * growth t := by
  have hp := sigmaB_pos K l
  have hg := growth_pos t
  rcases k with _|k
  · have h0 : l ≠ 0 := by omega
    simp only [ArrayP.multiple,mul_zero,h0,filter_false,sum_empty,norm_zero]
    positivity
  rcases k with _|k
  · have he : a.multiple l 1 = a.row l := by ext;simp [ArrayP.multiple,row,eq_comm]
    simp only [zero_add,he,pow_one]
    apply le_trans _ (show sigmaB K l * growth t ≤ _ by linarith [mul_pos hp hg])
    simpa only [note,wave_sum] using hc _ hl t
  exact (hc.high (by omega) l t).trans (le_mul_of_one_le_right (by positivity) (growth_one t))

lemma Calm.coeff (hc : a.Calm ω) (hl : 1 ≤ l) (t : ℝ) :
    ‖PowerSeries.coeff l (a.sketch ω) t‖ ≤
      Real.exp ((1/4+10*chip)*ledge K l) * growth t := by
  rw [a.sketch_coeff]
  apply (norm_sum_le ..).trans
  have hh (k : ℕ) : ‖PowerSeries.coeff k (PowerSeries.log Wave) t *
      ∑ i ∈ a.multiple l k, a.ink ω i t ^ k‖ ≤ 3*sigmaB K l * growth t := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (lgcoef ..)).trans (hc.multiple hl k t)
  apply (sum_le_sum (fun k _ => hh k)).trans
  rw [sum_const,nsmul_eq_mul,card_range,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (growth_pos t).le
  have hp : (↑(l+1:ℕ):ℝ)*3 ≤ 200*ledge K l := by
    push_cast;linarith [a.scale.ledge_ge l,a.scale.long hl]
  apply (mul_le_mul_of_nonneg_right (a.scale.small hl hp) (sigmaB_pos ..).le).trans
  rw [sigmaB,←Real.exp_add,Real.exp_le_exp,chip];linarith [a.scale.large l]
lemma Calm.gentle (hc : a.Calm ω) : gentle K firstRate (a.sketch ω) :=
  gentle_of a.scale (by unfold firstRate;linarith [chip_pos]) (a.sketch_const ω) (fun _ => hc.coeff)
lemma Calm.drawn (hc : a.Calm ω) (l : ℕ) (t : ℝ) :
    ‖a.drawn ω l t‖ ≤ 3*Real.exp (firstRate*ledge K l)*(1+|t|)^dust := by
  rw [ArrayP.drawn,←a.sketch_ex];exact hc.gentle.bound (a.sketch_const ω) l t
end ArrayP
end Extend
end
end PartInkLog

section PartBlend
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Finset
open scoped Classical
variable {K l n : ℕ} {b : Bool} {ε y F u δ : ℝ} {ψ : Wave}

namespace ArrayP
structure Tested (a : ArrayP K) (ω : a.Toss) : Prop where
  close : ∀ l, 1 ≤ l → a.short l ω
  wide : ∀ l, 1 ≤ l → ∀ n b, a.control l n b ω

lemma tested_high (a : ArrayP K) (h : Fit K) : High a.q (1/20) (a.Tested) := by
  have hh := (a.all_short.both (a.all_control h true)).both (a.all_control h false)
  refine (hh.weaken (by norm_num : (1/99+1/90+1/90:ℝ) ≤ 1/20)).map ?_
  intro ω hw
  refine ⟨hw.1.1,?_⟩
  rintro l hl n (_|_)
  · exact hw.2 _ hl n
  exact hw.1.2 _ hl n

variable {a : ArrayP K} {ω : a.Toss}
lemma blend_act (h : Fit K) (hr : Reads b ε y u ψ) (hu : u ≤ ledge K (l+n))
    (a : ArrayP K) (ω : a.Toss) :
    act (a.blend ω l n) ψ = ↑(∫ s in Set.Ioc (0:ℝ) 1, a.combined ω l n b (y-ε*s)) := by
  rw [ledge_add] at hu
  rw [blend,a.drawn_eq,sum_mul,act_sum _ _ (fun J _ =>
    ⟨_,_,((encl_atom _).supp.smul _).mul (frame_encl h n).supp⟩) hr.int]
  have hi (J : a.Row) :
      IntegrableOn (fun s => a.rand ω J * observe K n b (y-ε*s-Real.log (a.number J)))
        (Set.Ioc (0:ℝ) 1) := by
    simp only [show ∀ s : ℝ, y-ε*s-Real.log (a.number J) = y-Real.log (a.number J)-ε*s by
      intro s;ring]
    exact (observe_int h ..).const_mul _
  simp only [combined]
  rw [integral_finsetSum _ (fun J _ => hi J),Complex.ofReal_sum]
  refine sum_congr rfl fun J hj => ?_
  have ht := hr.displace (by linarith [(a.num_window hj).1] :
    u ≤ ledge K n + Real.log (a.number J))
  rw [mul_assoc,act_val,mul_comm (atom _),act_assoc,observe_act h ht le_rfl,
    integral_const_mul,Complex.ofReal_mul]
  simp only [show ∀ s : ℝ, y-ε*s-Real.log (a.number J) = y-Real.log (a.number J)-ε*s by
      intro s;ring]

lemma Tested.act (ht : a.Tested ω) (h : Fit K) (hr : Reads b ε y u ψ)
    (hu : u ≤ ledge K (l+n)) (he : 0 ≤ ε) (hf : 0 ≤ F) (hy : y ≤ ledge K (l+n)+F) :
    ‖Shape.act (a.blend ω l n) ψ‖ ≤ 3*quoteD K l n F := by
  rw [blend_act h hr hu,Complex.norm_real]
  have hc (D : ℝ) : IntegrableOn (fun _ => D) (Set.Ioc (0:ℝ) 1) := by simp
  apply le_trans (norm_integral_le_of_norm_le (hc (3*quoteD K l n F)) ?_) (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hv := (sub_le_self _ (mul_nonneg he hs.1.le)).trans hy
  rw [Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos l with hl|hl
  · subst l;rw [zero_add] at hv
    rw [a.combined_zero]
    apply (observe_price h hf hv b).trans
    rw [quoteD,show level K 0 0 = 1 by simp [level,ledge],one_mul]
    have hp := priceD_pos K n F
    have hm := Real.one_le_exp_iff.mpr (mul_nonneg chip_pos.le (h.toStrong.large n))
    gcongr;exact le_mul_of_one_le_left hp.le hm
  linarith only [combined_bound h hl (ht.wide _ hl n b) hf hv,quoteD_pos K l n F]

def sway (a : ArrayP K) (ω : a.Toss) (l n : ℕ) (δ : ℝ) :=
  a.blend ω l n - a.blend ω l n * atom δ
lemma Tested.act_wide (ht : a.Tested ω) (h : Fit K) (hr : Reads b ε y u ψ)
    (hu : u ≤ ledge K (l+n)) (he : 0 ≤ ε) (hf : 0 ≤ F) (hy : y ≤ ledge K (l+n)+F)
    (hd : 0 ≤ δ) : ‖Shape.act (a.sway ω l n δ) ψ‖ ≤ 6*quoteD K l n F := by
  have hs := a.blend_supp h ω l n
  rw [sway,act_sub hs (hs.mul (encl_atom _).supp) hr.int,act_assoc]
  apply (norm_sub_le ..).trans
  have hh := ht.act h (hr.displace (by linarith : u ≤ ledge K (l+n)+δ))
    le_rfl he hf (by linarith : y-δ ≤ ledge K (l+n)+F)
  linarith only [hh,ht.act h hr hu he hf hy]
end ArrayP
end Extend
end
end PartBlend

section PartTilt
noncomputable section
namespace Extend
open Shape Quarter Finset MeasureTheory
open scoped Classical
variable {K l n : ℕ} {b : Bool} {ε y F x u δ : ℝ} {ψ : Wave}

lemma Strong.gate_one (h : Strong K) : 1 ≤ gate K := by linarith [h.toScale.ghuge]
lemma Strong.delta (h : Strong K) (he : δ ≤ 1/gate K^l) : δ ≤ 1 :=
  he.trans ((div_le_one (pow_pos (zero_lt_one.trans_le h.gate_one) _)).mpr (one_le_pow₀ h.gate_one))
def closeD (K l n : ℕ) (F : ℝ) := bounty K n * (Real.exp F * level K l rho)
lemma closeD_eq (K l n : ℕ) (F : ℝ) : closeD K l n F =
    Real.exp ((1/4+6*chip-rho/2)*ledge K l + (1/2+12*chip)*ledge K n + F) := by
  rw [closeD,bounty,level,←Real.exp_add,←Real.exp_add];congr 1;ring
namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}

lemma Tested.small_scan (ht : a.Tested ω) (hl : 1 ≤ l) (hf : 0 ≤ F) (hx : 0 ≤ x)
    (hu : x ≤ Real.exp (ledge K l+F)) (hd : 0 ≤ δ) (he : δ ≤ 1/gate K^l) (b : Bool) :
    |((a.stroke ω l).double 1 hd (a.scale.delta he)).scan (readout b) x| ≤
      3*Real.exp F * level K l rho := by
  rw [Ribbon.double_scan,a.stroke_scan,a.stroke_scan,one_mul]
  have hh : δ ≤ 1/liftR K rho^l := by rw [liftR,←a.scale.toScale.gex];exact he
  have hp := level_pos K l rho
  cases b
  · apply (digit_tilt hx hd hh (ht.close _ hl)).trans
    have hm : x/Real.exp (ledge K l) ≤ Real.exp F := by
      rw [div_le_iff₀ (Real.exp_pos _),mul_comm,←Real.exp_add];exact hu
    gcongr
  apply (prefix_tilt hx hd hh (ht.close _ hl)).trans
  exact le_mul_of_one_le_left hp.le (by linarith [Real.one_le_exp_iff.mpr hf])

lemma Tested.act_close (ht : a.Tested ω) (h : Fit K) (hl : 1 ≤ l)
    (hr : Reads b ε y u ψ) (hu : u ≤ ledge K (l+n)) (he : 0 ≤ ε)
    (hf : 0 ≤ F) (hy : y ≤ ledge K (l+n)+F) (hd : 0 ≤ δ) (hh : δ ≤ 1/gate K^l) :
    ‖Shape.act (a.sway ω l n δ) ψ‖ ≤ 6*closeD K l n F := by
  let w := (a.stroke ω l).double 1 hd (a.scale.delta hh)
  have hw : w.signal = a.drawn ω l - a.drawn ω l * atom δ := by
    unfold w
    rw [Ribbon.double_signal,a.stroke_signal,show Shape.val 1 = 1 by ext;simp [Shape.val],one_mul]
  have hs : a.sway ω l n δ = frame K n * w.signal := by rw [hw,sway,blend];ring
  have hv := a.drawn_supp ω l
  have hi : Integrable (w.signal * ψ) := by
    obtain ⟨M,hM⟩ := hv
    rw [hw,sub_mul]
    exact (hM.integrable hr.int).sub ((hM.mul (encl_atom _)).integrable hr.int)
  have hp := level_pos K l rho
  rw [hs,act_assoc,closeD,show 6*(bounty K n*(Real.exp F*level K l rho)) =
    2*bounty K n*(3*Real.exp F*level K l rho) by ring]
  apply (frame_encl h n).test _ hi _ (by positivity)
  intro z hz _
  rw [←act_assoc,mul_comm,act_assoc]
  rw [ledge_add] at hu hy
  apply Ribbon.act_le w (hr.displace (by linarith : u ≤ ledge K l+z)) le_rfl he
  exact fun x hx hx' => ht.small_scan hl hf hx
    (hx'.trans (Real.exp_le_exp.mpr (by linarith))) hd hh b
end ArrayP
end Extend
end
end PartTilt

section PartBeam
noncomputable section
namespace Extend
open Shape Quarter PowerSeries Finset
open scoped Classical
variable {K l n : ℕ} {b : Bool} {ε y F u δ : ℝ} {ψ : Wave}

lemma Strong.age_le (h : Strong K) (n : ℕ) : (age K n:ℝ) ≤ ledge K n :=
  by linarith [(h.toScale.room n).1,Nat.cast_nonneg (α:=ℝ) n]
lemma Strong.ceil_le (h : Strong K) (n : ℕ) : ceilL K n + n ≤ top (age K n) := by
  apply le_trans _ (h.toScale.room n).2
  rw [ceilL,wall];linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma Strong.inter (h : Strong K) (l n : ℕ) (hf : 0 ≤ F) :
    6*min (quoteD K l n F) (closeD K l n F) ≤ strength (age K (l+n)) F := by
  have hu := h.large l
  have hv := h.large n
  have hm := h.toScale.ledge_hi (l+n)
  rw [ledge_add,top] at hm
  have hh := Nat.cast_nonneg (α:=ℝ) (age K (l+n))
  rw [quoteD_eq,closeD_eq,strength,←(Real.exp_strictMono.monotone.map_min)]
  apply mul_le_mul (by norm_num) _ (Real.exp_pos _).le (by norm_num)
  rw [Real.exp_le_exp]
  unfold leftRate tailRate chip rho
  unfold dust at hm
  rcases le_total ((1/4+6*(10^22:ℝ)⁻¹)*ledge K l+(10^22:ℝ)⁻¹*ledge K n+
    0.249997*(ledge K n+F)) (leftRate * ↑(age K (l+n)) + tailRate * F) with h1|h1
  · exact min_le_of_left_le h1
  apply min_le_of_right_le
  unfold leftRate tailRate chip at h1
  linarith only [hu,hv,hm,hh,hf,h1]

lemma Strong.initial (h : Strong K) (n : ℕ) (hf : 0 ≤ F) :
    3*quoteD K 0 n F ≤ strength (age K (0+n)) F := by
  rw [quoteD_eq,show ledge K 0 = 0 by simp [ledge],zero_add,strength]
  apply mul_le_mul (by norm_num) _ (Real.exp_pos _).le (by norm_num)
  have hh := h.toScale.ledge_hi n
  unfold top dust at hh
  rw [Real.exp_le_exp,leftRate,tailRate,chip];linarith [Nat.cast_nonneg (α:=ℝ) (age K n)]

namespace ArrayP
def filterP (a : ArrayP K) (ω : a.Toss) := a.canvas ω - flat (gate K) (a.canvas ω)
def beam (a : ArrayP K) (ω : a.Toss) (l n : ℕ) := PowerSeries.coeff l (a.filterP ω) * frame K n

variable {a : ArrayP K} {ω : a.Toss}
lemma beam_zero (a : ArrayP K) (ω : a.Toss) (n : ℕ) : a.beam ω 0 n = a.blend ω 0 n := by
  rw [beam,blend,drawn,filterP,map_sub,coeff_zero_eq_constantCoeff,
    flat_const,sub_zero]
lemma beam_pos (a : ArrayP K) (ω : a.Toss) (hl : 1 ≤ l) (n : ℕ) :
    a.beam ω l n = a.blend ω l n - a.blend ω l n * kernel (gate K) l := by
  rw [beam,blend,drawn,filterP,map_sub,flat_coeff _ _ hl];ring

lemma beam_supp (h : Fit K) (a : ArrayP K) (ω : a.Toss) (l n : ℕ) :
    Supp (age K (l+n)) (top (age K (l+n))) (a.beam ω l n) := by
  have hh := a.blend_supp h ω l n
  have hu := a.scale.ceil_le (l+n)
  have h0 := Nat.cast_nonneg (α:=ℝ) (l+n)
  have hb := hh.mono (a.scale.age_le _) (by linarith : ceilL K (l+n) ≤ top (age K (l+n)))
  rcases Nat.eq_zero_or_pos l with he|he
  · rw [he,a.beam_zero];subst l;exact hb
  rw [a.beam_pos ω he]
  apply hb.sub
  have hs := (kernel_avg a.scale.gate_one l).encl.supp
  apply (hh.mul hs).mono (by simpa using a.scale.age_le (l+n))
  have hn : (1:ℝ) ≤ (↑(l+n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ l+n by omega)
  linarith [a.scale.delta (l:=l) le_rfl]

lemma Tested.act_both (ht : a.Tested ω) (h : Fit K) (hl : 1 ≤ l)
    (hr : Reads b ε y (age K (l+n)) ψ) (he : 0 ≤ ε)
    (hf : 0 ≤ F) (hy : y ≤ (age K (l+n):ℝ)+F) (hd : 0 ≤ δ) (hh : δ ≤ 1/gate K^l) :
    ‖Shape.act (a.sway ω l n δ) ψ‖ ≤ strength (age K (l+n)) F := by
  have hb := a.scale.age_le (l+n)
  have hu := hy.trans (add_le_add_left hb F)
  apply le_trans _ (a.scale.inter _ _ hf)
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min (ht.act_wide h hr hb he hf hu hd) (ht.act_close h hl hr hb he hf hu hd hh)

lemma Tested.check (ht : a.Tested ω) (h : Fit K)
    (hr : Reads b ε y (age K (l+n)) ψ) (he : 0 ≤ ε)
    (hf : 0 ≤ F) (hy : y ≤ (age K (l+n):ℝ)+F) :
    ‖Shape.act (a.beam ω l n) ψ‖ ≤ strength (age K (l+n)) F := by
  rcases Nat.eq_zero_or_pos l with hl|hl
  · subst l
    have hu := a.scale.age_le (0+n)
    rw [a.beam_zero]
    exact (ht.act h hr hu he hf (by linarith)).trans (a.scale.initial _ hf)
  obtain ⟨M,hM⟩ := a.blend_supp h ω l n
  have ha := kernel_avg a.scale.gate_one l
  rw [a.beam_pos ω hl,act_sub hM.supp (hM.mul ha.encl).supp hr.int,
    mul_comm (a.blend _ _ _),act_assoc]
  apply ha.test _ (hM.integrable hr.int)
  intro d hd hd'
  have hn := ht.act_both h hl hr he hf hy hd hd'
  rw [sway,act_sub hM.supp (hM.mul (encl_atom _)).supp hr.int,
    mul_comm (a.blend _ _ _),act_assoc] at hn
  exact hn
end ArrayP
end Extend
end
end PartBeam

section PartReverse
noncomputable section
namespace Extend
open Shape Quarter Finset PowerSeries
open scoped Classical
variable {K j : ℕ}

def seedBase (K : ℕ) := Real.exp (firstRate*blockL K)
def basis (K : ℕ) := seedBase K * gate K ^ 5
lemma seedBase_pos (K : ℕ) : 0 < seedBase K := Real.exp_pos _
lemma Strong.basis_pos (h : Strong K) : 0 < basis K :=
  mul_pos (seedBase_pos _) (pow_pos (zero_lt_one.trans_le h.gate_one) _)
lemma seedBase_inv (K : ℕ) : 1/seedBase K = radius K firstRate := by
  rw [seedBase,radius,one_div,neg_mul,Real.exp_neg]
lemma gentle.sq {P : PS} (hg : gentle K firstRate P) (hz : constantCoeff P = 0) (M : ℕ) (t : ℝ) :
    pn M (1/seedBase K) t (ex P) ≤ 3 * Real.sqrt (1+|t|) := by
  rw [seedBase_inv,Real.sqrt_eq_rpow]
  apply (pn_ex (radius_pos ..).le M t hz).trans
  apply (Real.exp_le_exp.mpr (hg M t)).trans
  rw [growth,mul_add,mul_one,Real.exp_add]
  apply mul_le_mul exp_dust _ (Real.exp_pos _).le (by norm_num)
  rw [Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
  exact (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left (by norm_num [dust])
    (Real.log_nonneg (by simp)))

namespace ArrayP
variable (a : ArrayP K)
def reverseP (ω : a.Toss) := ex (-a.sketch ω)
def ratio (ω : a.Toss) := -(flat (gate K) (a.canvas ω)*a.reverseP ω)
def repair (ω : a.Toss) := lg (a.ratio ω)
lemma reverse_zero (ω : a.Toss) : constantCoeff (-a.sketch ω) = 0 := by
  rw [map_neg,a.sketch_const,neg_zero]
lemma invert (ω : a.Toss) : a.canvas ω * a.reverseP ω = 1 := by
  rw [←a.sketch_ex,reverseP,ex_cancel (a.sketch_const ω)]
lemma ratio_zero (ω : a.Toss) : constantCoeff (a.ratio ω) = 0 := by
  rw [ratio,map_neg,map_mul,flat_const,zero_mul,neg_zero]
lemma repair_zero (ω : a.Toss) : constantCoeff (a.repair ω) = 0 := lg_const (a.ratio_zero ω)
lemma repair_eq (ω : a.Toss) : a.canvas ω * ex (a.repair ω) = a.filterP ω := by
  rw [repair,ex_log (a.ratio_zero ω),ratio,mul_add,mul_one,mul_neg,
    mul_left_comm (a.canvas ω),a.invert,mul_one,filterP,sub_eq_add_neg]

lemma strip_sketch (ω : a.Toss) : Strip (blockL K) (blockL K+1) (a.sketch ω) := by
  apply Strip.sum
  intro i _
  apply Strip.lg _ (mon_const (Nat.ne_of_gt (a.pos i)) _)
  exact strip_mon _ (((encl_atom _).supp.mono (a.window i).1 (a.window i).2).smul _)
lemma strip_repair (ω : a.Toss) :
    Strip (blockL K) (blockL K+4) (a.repair ω) := by
  have hs := a.strip_sketch ω
  have ha := hs.neg.ex (a.reverse_zero ω)
  have hb := hs.ex (a.sketch_const ω)
  rw [a.sketch_ex] at hb
  apply Strip.lg _ (a.ratio_zero ω)
  apply Strip.neg
  exact ((strip_flat hb a.scale.gate_one).mono le_rfl (by linarith)).mul
    (ha.mono le_rfl (by linarith))

variable {a} {ω : a.Toss}
lemma Calm.pair (hc : a.Calm ω) (M : ℕ) (t : ℝ) :
    pn M (1/seedBase K) t (a.canvas ω) ≤ 3 * Real.sqrt (1+|t|) ∧
    pn M (1/seedBase K) t (a.reverseP ω) ≤ 3 * Real.sqrt (1+|t|) := by
  rw [←a.sketch_ex]
  have hg : Extend.gentle K firstRate (-a.sketch ω) := by
    intro n s;rw [pn_neg];exact hc.gentle n s
  exact ⟨hc.gentle.sq (a.sketch_const ω) M t,hg.sq (a.reverse_zero ω) M t⟩
end ArrayP
end Extend
end
end PartReverse
