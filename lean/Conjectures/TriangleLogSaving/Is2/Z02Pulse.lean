import Conjectures.TriangleLogSaving.Is2.Z01Moment
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z28Cloud

section PartPulse
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Complex
open scoped Classical FourierTransform
variable {T l h B : ℝ} {f : Wave}

lemma pulse_encl (T : ℝ) : Encl T (T+1/2) 2 (pulseWave T) := by
  have hs (x : ℝ) (h : slice T x ≠ 0) : T ≤ id x ∧ id x ≤ T+1/2 := by
    obtain ⟨h₁,h₂⟩ := win_in (show win (x-T) ≠ 0 from h)
    simp only [id_eq];constructor <;> linarith
  apply (encl_average (slice_int T) continuous_id (Filter.Eventually.of_forall hs)).mono le_rfl le_rfl
  have he : ∫ x, |slice T x| = ∫ x in Set.Icc T (T+1/2), |slice T x| :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [show slice T x = 0 by by_contra hh;exact hx (hs x hh),abs_zero])).symm
  rw [he]
  apply le_trans (integral_mono ((slice_int T).abs.integrableOn) (g:=fun _ => 4) (by simp) (fun x =>
    by rw [slice,abs_of_nonneg (win_bound _).1];exact (win_bound _).2))
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul];linarith

lemma pulse_smooth (T : ℝ) : Smooth T (T+1/2) 1200 (pulseWave T) := by
  refine ⟨(pulse_encl _).supp,by norm_num,?_⟩
  intro t
  rw [pulse_eq,norm_mul,atom_norm,one_mul]
  simpa using W_bound (z:=(t:ℂ)*I) (by simp)

lemma pulse_density (T x : ℝ) : density (pulseWave T) x = win (x-T) := by
  have h := congrFun (profile_cont.fourierInv_fourier_eq profile_int transform_int) (x-T)
  rw [Real.fourierInv_eq_fourier_neg,fourier_act] at h
  let g (s : ℝ) := pulseWave T s * atom (-x) s
  have he : act (𝓕 profile) (atom (-(tau * -(x-T)))) = ∫ t, g (-tau*t) := by
    unfold act;congr 1
    ext t : 1
    rw [fourier_profile]
    dsimp only [g];rw [pulse_eq,tau,show -(2*Real.pi) = -2 * Real.pi by ring]
    rw [mul_comm (atom T _),mul_assoc (W _)]
    congr 1
    rw [show atom T (-2 * Real.pi * t) * atom (-x) (-2 * Real.pi * t) =
      atom (T + -x) (-2 * Real.pi * t) by rw [atom_add];rfl]
    unfold atom osc;congr 2;push_cast;ring
  rw [he,Measure.integral_comp_mul_left,inv_neg,abs_neg,abs_of_pos (inv_pos.mpr tau_pos),Complex.real_smul] at h
  apply ofReal_injective
  rw [(pulse_encl T).supp.density_formula];exact h

lemma density_scaled (c x : ℝ) (f : Wave) :
    density (val c * f) x = c * density f x := by
  rw [density,density,act_val,mul_re,ofReal_re,ofReal_im];ring

lemma density_shift (x y : ℝ) (f : Wave) :
    density (atom y * f) x = density f (x-y) := by
  rw [density,density,mul_comm (atom y),act_assoc,←atom_add,show y + -x = -(x-y) by ring]

lemma pulse_mass_pos : 0 < (pulseWave 0 0).re := by
  simp only [pulseWave,Shape.average,atom,osc,zero_mul,ofReal_zero,Complex.exp_zero,mul_one,
    integral_complex_ofReal,ofReal_re]
  refine integral_pos_of_integrable_nonneg_ne_zero (x:=1/4)
    (win_cont.comp (continuous_id.sub continuous_const)) (slice_int 0) (fun x => (win_bound _).1) ?_
  exact ne_of_gt (by simp only [slice,sub_zero,win,tent];exact div_pos (by norm_num) normal_pos)
end Extend
end
end PartPulse

section PartChances
noncomputable section
namespace Extend
open Finset Shape
open scoped Classical
variable {K l m : ℕ} {r : ℝ}

def wager (K : ℕ) (r : ℝ) := Real.exp ((1/4+3*chip-r/2)*blockL K)
lemma liftR_le (h : Strong K) (hr : 0 ≤ r) (hu : r ≤ rho) :
    1 ≤ liftR K r ∧ liftR K r ≤ capR K := by
  have ht := h.toScale.Lpos
  have hl := mul_le_mul_of_nonneg_right hu ht.le
  rw [liftR,capR,Real.one_le_exp_iff,Real.exp_le_exp]
  unfold rho at hl
  exact ⟨by positivity,by linarith⟩
lemma wager_one (h : Strong K) (hu : r ≤ rho) : 1 ≤ wager K r :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by unfold rho at hu;unfold chip;linarith) h.toScale.Lpos.le)
lemma wager_cost (h : Strong K) (r : ℝ) (d : ℕ) :
    Real.exp (limitQ*ledge K d) ≤ (wager K r ^2)^d * (liftR K r / capR K)^d := by
  rw [←mul_pow,wager,liftR,capR,←Real.exp_sub,←Real.exp_nat_mul,←Real.exp_add,
    ←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat,ledge,limitQ]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold chip
  linarith [h.vast]

lemma power_two (k : ℕ) : (2:ℝ)^k ≤ Real.exp k := by
  simpa using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp (1:ℝ)] : 2 ≤ Real.exp 1) k).trans_eq
    (Real.exp_nat_mul 1 k).symm

lemma wager_tilt (h : Strong K) (hl : 1 ≤ l)
    (hp : 2*(m:ℝ)+10 ≤ chip*blockL K) (r : ℝ) :
    wager K r ^ l * (2^(2*m*l)*(2*(2^l*3))) / level K l r ≤
      Real.exp (-chip * ledge K l) := by
  rw [div_le_iff₀ (level_pos ..)]
  have h2 := power_two (2*m*l)
  have h3 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h4 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h2 (mul_le_mul h3
    (mul_le_mul (power_two l) h4 (by norm_num) (by positivity)) (by positivity) (by positivity))
    (by positivity) (by positivity)) (by unfold wager;positivity : 0 ≤ wager K r ^ l)).trans
  rw [wager,level,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add,
    ←Real.exp_add,Real.exp_le_exp,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,ledge]
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) l),hl1,
    mul_nonneg chip_pos.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) h.toScale.Lpos.le)]

lemma odds_cost (h : Strong K) (hl : 1 ≤ l) (hp : 2*(m:ℝ)+10 ≤ chip*blockL K)
    (hm : 100 ≤ (m:ℝ)*chip) (r : ℝ) :
    (wager K r ^ l * (2^(2*m*l)*(2*(2^l*3))) / level K l r) ^ (2*m) ≤ odds K l := by
  have hu := level_pos K l r
  apply (pow_le_pow_left₀ (by unfold wager;positivity) (wager_tilt h hl hp r) (2*m)).trans
  rw [odds,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hm ((show 0 ≤ ledge K l from mul_nonneg (Nat.cast_nonneg _) h.toScale.Lpos.le)),(show 0 ≤ ledge K l from mul_nonneg (Nat.cast_nonneg _) h.toScale.Lpos.le)]

lemma ArrayP.test_high (a : ArrayP K) (hl : 1 ≤ l) (hr : 0 ≤ r) (hu : r ≤ rho)
    {c : Finset a.key → ℝ} (hc : a.close c l (1/liftR K r^l))
    (hb : ∀ i ∈ a.active c l, |c i| ≤ 3) :
    High a.q (odds K l) (fun ω => |noise a.d a.q l c ω| ≤ level K l r) := by
  obtain ⟨m,hm,hp⟩ := a.scale.depth
  obtain ⟨ha,hn⟩ := liftR_le a.scale hr hu
  have hh : 0 < liftR K r := zero_lt_one.trans_le ha
  exact (a.toRecord.chance a.q01 a.single_cap (by positivity) hc ha hn (by rw [one_div,inv_mul_cancel₀
    (pow_ne_zero _ hh.ne')]) (by norm_num) hb (wager_one a.scale hu)
    (fun i => (a.rate i).2.trans (wager_cost a.scale r _)) (level_pos ..) m).weaken
    (odds_cost a.scale hl hp hm r)
end Extend
end
end PartChances

section PartGrid
noncomputable section
namespace Extend
open Finset Shape
open scoped Classical
variable {K l : ℕ}

def input (K l : ℕ) := Real.exp (6*ledge K l)
def mesh (K l : ℕ) := Icc 0 ⌊input K l⌋₊
lemma Strong.ledge_ge (h : Strong K) (l : ℕ) : (l:ℝ) ≤ ledge K l :=
  le_mul_of_one_le_right (by positivity) (by linarith [h.vast])
lemma Strong.large (h : Strong K) (l : ℕ) : 0 ≤ ledge K l :=
  (Nat.cast_nonneg _).trans (h.ledge_ge l)
lemma Strong.cap_power (h : Strong K) (l : ℕ) :
    capR K^l ≤ Real.exp (2*ledge K l) := by
  rw [capR,←Real.exp_nat_mul,Real.exp_le_exp]
  have := h.ledge_ge l;unfold ledge at *;linarith
lemma Strong.num_input (h : Strong K) (l : ℕ) : capR K^l ≤ input K l :=
  (h.cap_power l).trans (Real.exp_le_exp.mpr (by linarith [h.large l]))
lemma Strong.cards (h : Strong K) (hl : 1 ≤ l) :
    ((mesh K l).card:ℝ) ≤ Real.exp (7*ledge K l) := by
  rw [mesh,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
  have h1 : 1 ≤ input K l := Real.one_le_exp_iff.mpr (by linarith [h.large l])
  have h2 : 2 ≤ Real.exp (ledge K l) := by linarith [Real.add_one_le_exp (ledge K l),h.long hl]
  apply (show (⌊input K l⌋₊:ℝ)+1 ≤ input K l*2 by linarith [Nat.floor_le (zero_le_one.trans h1)]).trans
  exact (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ input K l)).trans_eq
    (by rw [input,←Real.exp_add];congr 1;ring)

lemma Strong.mesh_cost (h : Strong K) (hl : 1 ≤ l) {s : Finset ℕ}
    (hs : s = mesh K l) :
    ((s ×ˢ s).card:ℝ) * odds K l ≤ (1/100:ℝ)^l := by
  rw [hs,card_product,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (h.cards hl) (h.cards hl)
    (by positivity) (by positivity)) (odds_pos ..).le).trans
  rw [odds,←Real.exp_add,←Real.exp_add,show 7*ledge K l + 7*ledge K l + -100*ledge K l =
    (l:ℝ)*(-86 * blockL K) by unfold ledge;ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [neg_mul,Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.vast,Real.add_one_le_exp (86*blockL K)])

lemma Strong.grid_cost (h : Strong K) (hl : 1 ≤ l) :
    ((mesh K l).card:ℝ) * odds K l ≤ (1/100:ℝ)^l := by
  apply le_trans _ (h.mesh_cost hl rfl)
  have hu : 1 ≤ (mesh K l).card := Finset.card_pos.mpr ⟨0,mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩⟩
  rw [card_product]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hu)) (odds_pos _ _).le

namespace ArrayP
variable (a : ArrayP K)
lemma span_high {s : Finset a.key} (hs : s ∈ grade a.d l) : (a.number s:ℝ) ≤ input K l :=
  ((a.num_le a.single_cap s).trans_eq (by rw [Record.wt,grade_eq.mp hs])).trans (a.scale.num_input _)
lemma span_low {s : Finset a.key} (hs : s ∈ grade a.d l) :
    Real.exp (ledge K l) ≤ a.number s := (Real.exp_le_exp.mpr (a.num_window hs).1).trans_eq
      (Real.exp_log (a.num_pos s))
end ArrayP
end Extend
end
end PartGrid

section PartMean
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Complex
open scoped Classical

def sizeW (K : ℕ) := Real.exp (alpha*blockL K)
def seed (K : ℕ) := val (sizeW K) * pulseWave (blockL K)
def layer (K j : ℕ) := val (1/(j:ℝ)) * seed K ^ j
def amp (K j : ℕ) := Real.exp ((1/2 + 2*chip)*ledge K j)
def ceilL (K j : ℕ) := (j:ℝ)*(blockL K+1)
def baseQ (K j p : ℕ) := pwgt p * density (layer K j) (Real.log p)
lemma sizeW_pos (K : ℕ) : 0 < sizeW K := Real.exp_pos _
lemma amp_pos (K j : ℕ) : 0 < amp K j := Real.exp_pos _
lemma ceil_add (K j l : ℕ) : ceilL K (j+l) = ceilL K j + ceilL K l := by
  unfold ceilL;push_cast;ring
lemma ceil_decomp (K j : ℕ) : ceilL K j = ledge K j + j := by unfold ceilL ledge;ring
lemma ceil_gt (K j : ℕ) : ledge K j ≤ ceilL K j := by rw [ceil_decomp];exact le_add_of_nonneg_right (by positivity)

variable {K j : ℕ} {l h t : ℝ} {f : Wave}
lemma seed_encl (K : ℕ) : Encl (blockL K) (blockL K+1/2) (sizeW K*2) (seed K) := by
  simpa only [seed,abs_of_pos (sizeW_pos K)] using (pulse_encl (blockL K)).smul (sizeW K)
lemma seed_decay (K : ℕ) (t : ℝ) : ‖seed K t‖ ≤ sizeW K*(1200/(1+|t|)^2) := by
  rw [seed,Pi.mul_apply,norm_mul,val,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sizeW_pos _)]
  exact mul_le_mul_of_nonneg_left ((pulse_smooth _).decay _) (sizeW_pos _).le
lemma seed_pow (K j : ℕ) : Encl (ledge K j) (ceilL K j) ((sizeW K*2)^j) (seed K ^ j) :=
  ((seed_encl K).pow _).mono le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
lemma Strong.mass_seed (hK : Strong K) (hj : 1 ≤ j) :
    1200 * (sizeW K*2)^j ≤ amp K j := by
  have hx : 1200 ≤ Real.exp 1200 := by linarith [Real.add_one_le_exp 1200]
  apply (mul_le_mul hx (pow_le_pow_left₀ (mul_nonneg (sizeW_pos K).le (by norm_num))
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ Real.exp 1)
      (sizeW_pos _).le) j) (by unfold sizeW;positivity) (by positivity)).trans
  rw [sizeW,←Real.exp_add,←Real.exp_nat_mul,←Real.exp_add,amp,Real.exp_le_exp,alpha,ledge]
  have ht : (1201:ℝ) ≤ chip*blockL K := by unfold chip;linarith [hK.vast]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) j),
    (by exact_mod_cast hj : (1:ℝ) ≤ j)]

lemma inv_bound (hj : 1 ≤ j) : 1/(j:ℝ) ≤ 1 :=
  div_le_self zero_le_one (by exact_mod_cast hj)
lemma Strong.layer_smooth (hK : Strong K) (hj : 1 ≤ j) :
    Smooth (ledge K j) (ceilL K j) (amp K j) (layer K j) := by
  refine ⟨(seed_pow _ _).supp.smul _,(amp_pos ..).le,?_⟩
  intro t
  rw [layer,Pi.mul_apply,norm_mul,val,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_bound hj)).trans
  rcases j with _|j
  · omega
  have hu := ((seed_encl K).pow j).bound t
  rw [pow_succ,Pi.mul_apply,norm_mul]
  apply (mul_le_mul hu (seed_decay _ _) (norm_nonneg _) (by have := sizeW_pos K;positivity)).trans
  apply le_trans _ (div_le_div_of_nonneg_right (hK.mass_seed hj) (sq_nonneg _))
  rw [pow_succ (sizeW K*2) j]
  have hp := sizeW_pos K
  exact (le_of_eq (by ring : (sizeW K*2)^j * (sizeW K * (1200/(1+|t|)^2)) =
    (1200 * ((sizeW K*2)^j * sizeW K))/(1+|t|)^2)).trans (by gcongr;linarith)
end Extend
end
end PartMean

section PartCascade
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Complex
open scoped Classical
variable {K j : ℕ} {l h t : ℝ} {f : Wave}

lemma cascade (T : ℝ) (hs : Supp l h f) (hi : Integrable f)
    (hp : ∀ x, 0 ≤ density f x) (x : ℝ) : 0 ≤ density (pulseWave T * f) x := by
  have hi' := (encl_atom (-x)).integrable hi
  rw [density,act_assoc,mul_comm f, pulseWave,average_swap (slice_int T) continuous_id hi']
  apply mul_nonneg (inv_pos.mpr tau_pos).le
  have hp' (u : ℝ) : 0 ≤ (act f (atom (-(x-u)))).re :=
    nonneg_of_mul_nonneg_right (hp (x-u)) (inv_pos.mpr tau_pos)
  have hh (u : ℝ) : 0 ≤ ((slice T u:ℂ) * act (atom (id u)) (atom (-x)*f)).re := by
    rw [←act_assoc,←atom_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      id_eq,show u + -x = -(x-u) by ring,act]
    rw [show (∫ t, atom (-(x-u)) t * f t) = act f (atom (-(x-u))) by
      unfold act;congr 1;ext;exact mul_comm ..]
    exact mul_nonneg (win_bound _).1 (hp' _)
  by_cases hc : Integrable (fun u => (slice T u:ℂ) * act (atom (id u)) (atom (-x)*f))
  · exact (integral_nonneg hh).trans_eq (integral_re hc)
  rw [integral_undef hc];simp

lemma seed_int (K j : ℕ) : Integrable (seed K ^ (j+1)) := by
  rw [pow_succ,seed,mul_comm (val _),←mul_assoc]
  have hu := (seed_encl K).pow j
  rw [seed,mul_comm (val _)] at hu
  rw [mul_right_comm]
  exact (hu.mul (encl_val _)).integrable (pulse_smooth _).int

lemma seed_density_nn (K j : ℕ) : ∀ x : ℝ, 0 ≤ density (seed K ^ (j+1)) x := by
  induction j with
  | zero =>
    intro x
    rw [zero_add,pow_one,seed,density_scaled,pulse_density]
    exact mul_nonneg (sizeW_pos _).le (win_bound _).1
  | succ j ih =>
    intro x
    rw [pow_succ' (seed K) (j+1),show seed K * seed K ^ (j+1) =
        val (sizeW K)*(pulseWave (blockL K)*seed K ^ (j+1)) by rw [←mul_assoc];rfl,
      density_scaled]
    exact mul_nonneg (sizeW_pos _).le (cascade _ (seed_pow _ _).supp (seed_int ..) ih _)

lemma layer_nn (K : ℕ) (hj : 1 ≤ j) (x : ℝ) : 0 ≤ density (layer K j) x := by
  rcases j with _|j
  · omega
  rw [layer,density_scaled];exact mul_nonneg (by positivity) (seed_density_nn ..)

lemma baseQ_nn (K : ℕ) (hj : 1 ≤ j) (p : ℕ) : 0 ≤ baseQ K j p :=
  mul_nonneg (pwgt_nn _) (layer_nn _ hj _)
end Extend
end
end PartCascade
