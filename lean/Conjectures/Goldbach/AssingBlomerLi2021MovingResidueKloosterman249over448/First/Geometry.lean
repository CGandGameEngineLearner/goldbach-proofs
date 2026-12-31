import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Reciprocity
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Resolution
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound01
-- SPDX-License-Identifier: Apache-2.0

/-! ### LogWindow -/

/-! Smooth log cutoffs for the trace and the Fourier variable of the d-sum. -/

noncomputable section
namespace WattSpec
open scoped ContDiff

def bump : ContDiffBump (0:ℝ) := ⟨4,8,by norm_num,by norm_num⟩
def cut (x : ℝ) : ℂ := bump x
lemma cut_smooth : ContDiff ℝ ∞ cut := Complex.ofRealCLM.contDiff.comp bump.contDiff
lemma cut_one {x : ℝ} (hx : |x| ≤ 4) : cut x = 1 := by
  unfold cut
  rw [bump.one_of_mem_closedBall,Complex.ofReal_one]
  rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero]
lemma cut_zero {x : ℝ} (hx : x ∉ Set.Icc (-8:ℝ) 8) : cut x = 0 := by
  have h : 8 ≤ |x| := le_of_not_gt fun h => hx (abs_le.mp h.le)
  unfold cut
  rw [bump.zero_of_le_dist,Complex.ofReal_zero]
  rwa [Real.dist_eq,sub_zero]

def linear (ξ u : ℝ) := cut u * wave (ξ*u)
def twist (ξ u : ℝ) := cut u * wave (ξ * Real.exp u)

lemma jet_cut {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (he : ∀ u, HasDerivAt g (h u) u) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ : ℝ, Jet (fun u => cut u * wave (ξ * g u)) n (A * (1+|ξ|)^n) := by
  obtain ⟨B,hB,hb⟩ := jet_of_smooth cut_smooth n
  obtain ⟨C,hC,hc⟩ := jet_chain (Complex.ofRealCLM.contDiff.comp hh) n
  refine ⟨2^n * B * C * (2*Real.pi)^n,by positivity,fun ξ => ?_⟩
  let c : ℂ := 2*Real.pi*Complex.I*(ξ:ℂ)
  let f : ℕ → ℝ → ℂ := fun _ u => wave (ξ*g u)
  have hs : ∀ j, ContDiff ℝ ∞ (f j) :=
    fun _ => smooth_wave.comp (contDiff_const.mul hg)
  have hd : ∀ j, deriv (f j) = fun u => c * (((h u):ℂ) * f (j+1) u) := by
    intro j
    ext u : 1
    have h' := (((he u).const_mul ξ).ofReal_comp.const_mul (2*Real.pi*Complex.I)).cexp
    change deriv (fun x => Complex.exp (2*Real.pi*Complex.I*((ξ*g x:ℝ):ℂ))) u = _
    rw [h'.deriv]
    unfold f c wave
    push_cast
    ring
  have hj := hc f c 1 zero_le_one hs hd (fun j _ u _ => (norm_wave _).le)
  refine (hb.mul hj).mono le_rfl ?_
  have hn : ‖c‖ = 2*Real.pi*|ξ| := by
    simp [c]
  rw [hn,mul_one]
  calc
    _ ≤ 2^n * (B*(C*(2*Real.pi*(1+|ξ|))^n)) := by
      gcongr
      linarith [Real.pi_gt_three]
    _ = _ := by rw [mul_pow (2*Real.pi)]; ring

theorem linear_test :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ, Test (linear ξ) (A*cap ξ) := by
  obtain ⟨A,hA,h⟩ := jet_cut (g:=id) (h:=fun _ => 1) contDiff_id contDiff_const hasDerivAt_id 4
  refine ⟨A,hA,fun ξ => ⟨(h ξ).nn,(h ξ).smooth,?_,fun u hu j hj => (h ξ).bound j hj u hu⟩⟩
  intro u hu
  exact by_contra fun hh => hu (by rw [linear,cut_zero hh,zero_mul])

theorem twist_envelope :
    ∃ A : ℝ, 0 < A ∧ ∀ (L ξ : ℝ), |ξ| ≤ L → Envelope (twist ξ) (A*(1+L)^6) := by
  obtain ⟨A,hA,h⟩ := jet_cut Real.contDiff_exp Real.contDiff_exp Real.hasDerivAt_exp 6
  refine ⟨A,hA,fun L ξ hξ => ?_⟩
  have hj := (h ξ).mono le_rfl (show A*(1+|ξ|)^6 ≤ A*(1+L)^6 by gcongr)
  exact ⟨hj.nn,hj.smooth,fun u hu => by rw [twist,cut_zero hu,zero_mul],hj.bound⟩

end WattSpec
end

/-! ### LogPhi -/

/-! Bounds for Mellin inversion on the c-variable of the original tests. -/

noncomputable section
namespace WattSum
open WattSpec Finset
open scoped ContDiff

lemma log_support {u : ℝ} (hu : 1/2 ≤ Real.exp u) (hv : Real.exp u ≤ 5/2) : |u| ≤ 2 := by
  have h : Real.exp (-u) ≤ 2 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos u) (by norm_num)).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-u)],by linarith [Real.add_one_le_exp u]⟩

namespace Data
variable {B : ℕ → ℝ} (a : Data B) (r s : ℕ) (x y : ℝ)

def zLog (u : ℝ) := a.test r s x y (Real.exp u)
lemma zLog_active {u : ℝ} (h : a.zLog r s x y u ≠ 0) : |u| ≤ 2 := by
  apply log_support
  · exact le_of_not_gt fun hh => h (a.ht _ _ _ _ _ (by tauto))
  · exact le_of_not_gt fun hh => h (a.ht _ _ _ _ _ (by tauto))

lemma z_smooth (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j (fun z => a.test r s x y z)) := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact contDiff_of_differentiable_iteratedDeriv fun j _ => a.mixedBound.1 r s j x y
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem zLog_envelope (hB : ∀ j, 0 < B j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Data B) (r s : ℕ) (x y : ℝ), Envelope (a.zLog r s x y) K := by
  let M := ∑ j ∈ range 7, B j
  have hM : 0 < M := sum_pos (fun i _ => hB i) (by simp)
  obtain ⟨C,hC,hc⟩ := jet_chain (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp) 6
  refine ⟨C * M * (1+‖(1:ℂ)‖)^6,by positivity,fun a r s x y => ?_⟩
  let f := fun j => iteratedDeriv j (fun z => a.test r s x y z)
  let g := fun (j : ℕ) u => f j (Real.exp u)
  have hd (j : ℕ) : deriv (g j) = fun u => 1 * ((Real.exp u:ℂ) * g (j+1) u) := by
    funext u
    have h : HasDerivAt (f j) (f (j+1) (Real.exp u)) (Real.exp u) := by
      unfold f
      rw [iteratedDeriv_succ]
      exact (a.mixedBound.1 r s j x y _).hasDerivAt
    have hh := (h.scomp u (Real.hasDerivAt_exp u)).deriv
    simpa only [g,Function.comp_def,one_mul,Complex.real_smul] using hh
  have hv (j : ℕ) (hj : j ≤ 6) (u : ℝ) (_ : u ∈ Set.Icc (-8:ℝ) 8) : ‖g j u‖ ≤ M := by
    refine le_trans (b:=B j) ?_ (single_le_sum (f:=B) (fun i _ => (hB i).le)
      (mem_range.mpr (by omega)))
    simpa [g,f] using (a.mixedBound.2.2.2 r s 0 0 j).2 x y (Real.exp u)
  have hj := hc g 1 M hM.le (fun j => (a.z_smooth r s x y j).comp Real.contDiff_exp) hd hv
  have h0 : g 0 = a.zLog r s x y := by funext u; simp [g,f,zLog]
  rw [h0] at hj
  refine ⟨hj.nn,hj.smooth,fun u hu => ?_,hj.bound⟩
  by_contra hh
  have hv' := abs_le.mp (a.zLog_active r s x y hh)
  exact hu ⟨by linarith [hv'.1],by linarith [hv'.2]⟩

end Data
end WattSum
end

/-! ### Ten -/

/-! Tenth derivative estimates for the completed frequency and logarithmic test. -/

noncomputable section
namespace WattSpec
open MeasureTheory Filter Finset
open Bfi47Spec.Watt
open scoped FourierTransform ContDiff Topology

def cap₈ (ξ : ℝ) := (1+|ξ|)^8
lemma cap₈_pos (ξ : ℝ) : 0 < cap₈ ξ := by unfold cap₈; positivity
def major₁₀ (K ξ : ℝ) := 16384 * K * (1+ξ^2)⁻¹ / cap₈ ξ
def tax₁₀ (K : ℝ) := 16384 * K * Real.pi
lemma major₁₀_nn {K : ℝ} (h : 0 ≤ K) (ξ : ℝ) : 0 ≤ major₁₀ K ξ := by
  have := cap₈_pos ξ
  unfold major₁₀
  positivity
lemma tax₁₀_nn {K : ℝ} (h : 0 ≤ K) : 0 ≤ tax₁₀ K := by unfold tax₁₀; positivity

structure Envelope₁₀ (f : ℝ → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  smooth : ContDiff ℝ ∞ f
  zero : ∀ x ∉ Set.Icc (-8:ℝ) 8, f x = 0
  deriv : ∀ j ≤ 10, ∀ x ∈ Set.Icc (-8:ℝ) 8, ‖iteratedDeriv j f x‖ ≤ K

variable {K J : ℝ} {f : ℝ → ℂ}
lemma Envelope₁₀.all (h : Envelope₁₀ f K) {j : ℕ} (hj : j ≤ 10) (x : ℝ) :
    ‖iteratedDeriv j f x‖ ≤ K := by
  by_cases hx : x ∈ Set.Icc (-8:ℝ) 8
  · exact h.deriv j hj x hx
  · have he : f =ᶠ[𝓝 x] 0 :=
      (isClosed_Icc.isOpen_compl.eventually_mem hx).mono fun y hy => h.zero y hy
    rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
    exact h.nn

lemma Envelope₁₀.inverse (h : Envelope₁₀ f K) :
    Integrable (𝓕 f) ∧ ∀ x : ℝ, f x = ∫ ξ : ℝ, wave (ξ*x) * 𝓕 f ξ := by
  obtain ⟨ha,hb⟩ := fourier_inv_c2_compact (by norm_num : (-8:ℝ) ≤ 8)
    (h.smooth.of_le (by norm_cast)) h.zero
  refine ⟨ha,fun x => (hb x).trans ?_⟩
  simp only [wave,Complex.ofReal_mul,mul_assoc]

lemma growth₁₀ (ξ : ℝ) :
    (1+ξ^2)*cap₈ ξ ≤ 512*(1+(2*Real.pi*|ξ|)^10) := by
  have hx := abs_nonneg ξ
  have hp : |ξ| ≤ 2 * Real.pi * |ξ| :=
    le_mul_of_one_le_left hx (by linarith [Real.pi_gt_three])
  unfold cap₈
  rcases le_total |ξ| 1 with h|h
  · have h₂ := pow_le_pow_left₀ hx h 2
    rw [sq_abs,one_pow] at h₂
    calc
      _ ≤ (1+1)*(1+1:ℝ)^8 := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ (2*Real.pi*|ξ|)^10 by positivity]
  · have h₂ := pow_le_pow_left₀ zero_le_one h 2
    rw [sq_abs,one_pow] at h₂
    calc
      _ ≤ (ξ^2+ξ^2)*(|ξ|+|ξ|)^8 := by gcongr
      _ = 512 * |ξ|^10 := by rw [←sq_abs ξ]; ring
      _ ≤ _ := by gcongr; exact (pow_le_pow_left₀ hx hp 10).trans (le_add_of_nonneg_left zero_le_one)

lemma Envelope₁₀.hat (h : Envelope₁₀ f K) (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ major₁₀ K ξ := by
  obtain ⟨h₁,h₂⟩ := fourier_ck_decay (k := 10) (by norm_num : (-8:ℝ) ≤ 8) h.nn h.nn
    (h.smooth.of_le (by simp)) h.zero (by simpa using h.all (j := 0) (by norm_num)) (h.all le_rfl) ξ
  unfold major₁₀
  rw [le_div_iff₀ (cap₈_pos _),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (1+ξ^2)*cap₈ ξ*‖𝓕 f ξ‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (growth₁₀ ξ) (norm_nonneg _)).trans
      (by linarith only [h₁,h₂])

lemma Envelope₁₀.inverse_int (h : Envelope₁₀ f K) (x : ℝ) :
    Integrable (fun ξ => wave (ξ*x) * 𝓕 f ξ) := by
  have hcont : Continuous (fun ξ => wave (ξ*x)) :=
    smooth_wave.continuous.comp (continuous_id.mul continuous_const)
  exact h.inverse.1.bdd_mul (c := 1) hcont.aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_wave _).le)

theorem absorb₁₀ {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ) (F : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Envelope₁₀ (F i) K)
    (h : ∀ ξ, ‖∑ i ∈ s, a i * (wave (ξ*x i) * 𝓕 (F i) ξ)‖ ≤ J * cap₈ ξ * major₁₀ K ξ) :
    ‖∑ i ∈ s, a i * F i (x i)‖ ≤ J * tax₁₀ K := by
  let g := fun i ξ => a i * (wave (ξ*x i) * 𝓕 (F i) ξ)
  have hg : ∀ i ∈ s, Integrable (g i) :=
    fun i hi => ((hf i hi).inverse_int (x i)).const_mul _
  have hi := integrable_finsetSum s hg
  have he : ∑ i ∈ s, a i * F i (x i) = ∫ ξ, ∑ i ∈ s, g i ξ := by
    rw [integral_finsetSum s hg]
    refine sum_congr rfl fun i h' => ?_
    rw [(hf i h').inverse.2,←integral_const_mul]
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hi.norm (integrable_inv_one_add_sq.const_mul (J*(16384*K))) ?_).trans_eq ?_
  · intro ξ
    refine (h ξ).trans_eq ?_
    dsimp only [major₁₀]
    have := cap₈_pos ξ
    field_simp
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]
    unfold tax₁₀
    ring




lemma modulation₁₀ (ξ η : ℝ) :
    (1+|-(ξ-η)|)^6 * (1+|-(ξ+η)|) ≤ cap₈ ξ * cap₈ η := by
  let Z := (1+|ξ|)*(1+|η|)
  have hz : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
    (by linarith [abs_nonneg ξ]) (by linarith [abs_nonneg η])
  have h₁ : 1+|-(ξ-η)| ≤ Z := by
    rw [abs_neg]
    unfold Z
    linarith only [abs_sub ξ η,mul_nonneg (abs_nonneg ξ) (abs_nonneg η)]
  have h₂ : 1+|-(ξ+η)| ≤ Z := by
    rw [abs_neg]
    unfold Z
    linarith only [abs_add_le ξ η,mul_nonneg (abs_nonneg ξ) (abs_nonneg η)]
  have hp := one_pos.trans_le hz
  calc
    _ ≤ Z^6 * Z := by gcongr
    _ = Z^7 := (pow_succ Z 6).symm
    _ ≤ Z^8 := pow_le_pow_right₀ hz (by decide)
    _ = _ := by unfold Z cap₈; rw [mul_pow]

theorem separate_shift₁₀ {ι : Type*} {J K L : ℝ} (s : Finset ι) (a : ι → ℂ) (x b : ι → ℝ)
    (F G : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Envelope₁₀ (F i) K) (hg : ∀ i ∈ s, Envelope₁₀ (G i) L)
    (h : ∀ ξ η, ‖∑ i ∈ s, a i * (𝓕 (F i) ξ * 𝓕 (G i) η) * wave ((ξ-η)*x i + η*b i)‖ ≤
      J * cap₈ ξ * major₁₀ K ξ * (cap₈ η * major₁₀ L η)) :
    ‖∑ i ∈ s, a i * G i (b i-x i) * F i (x i)‖ ≤ J * tax₁₀ L * tax₁₀ K := by
  refine absorb₁₀ (J := J * tax₁₀ L) s (fun i => a i * G i (b i-x i)) x F hf ?_
  intro ξ
  have h' : ∀ η, ‖∑ i ∈ s, (a i * (wave (ξ*x i) * 𝓕 (F i) ξ)) *
      (wave (η*(b i-x i)) * 𝓕 (G i) η)‖ ≤ J * cap₈ ξ * major₁₀ K ξ * cap₈ η * major₁₀ L η := by
    intro η
    refine le_trans ?_ ((h ξ η).trans_eq (by ring))
    apply le_of_eq
    apply congrArg (fun z : ℂ => ‖z‖)
    refine sum_congr rfl fun i hi => ?_
    rw [show (ξ-η)*x i + η*b i = ξ*x i+η*(b i-x i) by ring,wave_add]
    ring
  refine le_trans ?_ ((absorb₁₀ (J := J * cap₈ ξ * major₁₀ K ξ) s (fun i => a i * (wave (ξ*x i) * 𝓕 (F i) ξ))
    (fun i => b i-x i) G hg h').trans_eq (by ring))
  apply le_of_eq
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun i hi => ?_
  ring

theorem twist_ten :
    ∃ A : ℝ, 0 < A ∧ ∀ (L ξ : ℝ), |ξ| ≤ L → Envelope₁₀ (twist ξ) (A*(1+L)^10) := by
  obtain ⟨A,hA,h⟩ := jet_cut Real.contDiff_exp Real.contDiff_exp Real.hasDerivAt_exp 10
  refine ⟨A,hA,fun L ξ hξ => ?_⟩
  have hj := (h ξ).mono le_rfl (show A*(1+|ξ|)^10 ≤ A*(1+L)^10 by gcongr)
  exact ⟨hj.nn,hj.smooth,fun u hu => by rw [twist,cut_zero hu,zero_mul],hj.bound⟩


end WattSpec

namespace WattSum
open WattSpec Finset
open scoped ContDiff

namespace Data
variable {B : ℕ → ℝ} (a : Data B) (r s : ℕ) (x y : ℝ)

theorem zLog_ten (hB : ∀ j, 0 < B j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Data B) (r s : ℕ) (x y : ℝ), Envelope₁₀ (a.zLog r s x y) K := by
  let M := ∑ j ∈ range 11, B j
  have hM : 0 < M := sum_pos (fun i _ => hB i) (by simp)
  obtain ⟨C,hC,hc⟩ := jet_chain (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp) 10
  refine ⟨C * M * (1+‖(1:ℂ)‖)^10,by positivity,fun a r s x y => ?_⟩
  let f := fun j => iteratedDeriv j (fun z => a.test r s x y z)
  let g := fun (j : ℕ) u => f j (Real.exp u)
  have hd (j : ℕ) : deriv (g j) = fun u => 1 * ((Real.exp u:ℂ) * g (j+1) u) := by
    funext u
    have h : HasDerivAt (f j) (f (j+1) (Real.exp u)) (Real.exp u) := by
      unfold f
      rw [iteratedDeriv_succ]
      exact (a.mixedBound.1 r s j x y _).hasDerivAt
    have hh := (h.scomp u (Real.hasDerivAt_exp u)).deriv
    simpa only [g,Function.comp_def,one_mul,Complex.real_smul] using hh
  have hv (j : ℕ) (hj : j ≤ 10) (u : ℝ) (_ : u ∈ Set.Icc (-8:ℝ) 8) : ‖g j u‖ ≤ M := by
    refine le_trans (b:=B j) ?_ (single_le_sum (f:=B) (fun i _ => (hB i).le)
      (mem_range.mpr (by omega)))
    simpa [g,f] using (a.mixedBound.2.2.2 r s 0 0 j).2 x y (Real.exp u)
  have hj := hc g 1 M hM.le (fun j => (a.z_smooth r s x y j).comp Real.contDiff_exp) hd hv
  have h0 : g 0 = a.zLog r s x y := by funext u; simp [g,f,zLog]
  rw [h0] at hj
  refine ⟨hj.nn,hj.smooth,fun u hu => ?_,hj.bound⟩
  by_contra hh
  have hv' := abs_le.mp (a.zLog_active r s x y hh)
  exact hu ⟨by linarith [hv'.1],by linarith [hv'.2]⟩

end Data
end WattSum
end

/-! ### Frame -/

/-! Normalized functions with separate derivative estimates. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory WattEnergy WattSpec
open scoped Classical FourierTransform SchwartzMap ContDiff

/-- No smoothness, support restriction or separation is imposed in the first
real variable. Pure derivatives in the other two variables suffice. -/
structure Frame (B : ℕ → ℝ) where
  sign : ℤ
  hs : sign = 1 ∨ sign = -1
  test : WattSum.Test
  ht : ∀ r s x y z, (y < 1/2 ∨ 5/2 < y ∨ z < 1/2 ∨ 5/2 < z) → test r s x y z = 0
  dy : ∀ r s j x z, Differentiable ℝ (iteratedDeriv j (fun y => test r s x y z))
  byy : ∀ r s j x y z, ‖iteratedDeriv j (fun y' => test r s x y' z) y‖ ≤ B j
  dz : ∀ r s j x y, Differentiable ℝ (iteratedDeriv j (fun z => test r s x y z))
  bzz : ∀ r s j x y z, ‖iteratedDeriv j (fun z' => test r s x y z') z‖ ≤ B j

variable {B : ℕ → ℝ} {T : ℝ}
lemma Frame.abs (a : Frame B) : a.sign.natAbs = 1 := by
  rcases a.hs with h|h <;> rw [h] <;> decide

namespace Frame
variable (a : Frame B) (r s : ℕ) (x z : ℝ)

lemma d_supp (y : ℝ) (hy : y ∉ Set.Icc (1/2:ℝ) (5/2)) : a.test r s x y z = 0 := by
  apply a.ht
  by_cases h : y < 1/2
  · exact .inl h
  · exact .inr (.inl (lt_of_not_ge (fun h' => hy ⟨le_of_not_gt h,h'⟩)))

lemma d_compact : HasCompactSupport (fun y => a.test r s x y z) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=(1/2:ℝ)) (b:=(5/2:ℝ)))
    (fun y hy => by_contra fun h => hy (a.d_supp r s x z y h))

lemma d_smooth : ContDiff ℝ ∞ (fun y => a.test r s x y z) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  exact a.dy r s j x z

def slice : 𝓢(ℝ,ℂ) := (a.d_compact r s x z).toSchwartzMap (a.d_smooth r s x z)

lemma slice_apply (y : ℝ) : a.slice r s x z y = a.test r s x y z := rfl

end Frame
namespace Frame
variable (a : Frame B) (r s : ℕ) (x z : ℝ)

lemma d_integral (j : ℕ) :
    (∫ y, ‖iteratedDeriv j (a.slice r s x z : ℝ → ℂ) y‖) ≤ 2*B j := by
  apply norm_integral_test (deriv_outside isClosed_Icc (a.d_supp r s x z) j)
  intro y
  exact a.byy r s j x y z

lemma d_norm_integral : (∫ y, ‖a.slice r s x z y‖) ≤ 2*B 0 := by
  simpa using a.d_integral r s x z 0

lemma hat_bound (u : ℝ) : ‖𝓕 (a.slice r s x z : ℝ → ℂ) u‖ ≤ 2*B 0 :=
  (Real.norm_fourier_le_integral_norm _ _).trans (a.d_norm_integral r s x z)

lemma hat_decay (j : ℕ) (u : ℝ) :
    (1+|u|^j) * ‖𝓕 (a.slice r s x z : ℝ → ℂ) u‖ ≤ decayCost B j := by
  have h : ContDiff ℝ j (a.slice r s x z : ℝ → ℂ) := (a.slice r s x z).smooth _
  have hint (k : ℕ) (hk : k ≤ j) : Integrable (iteratedDeriv k (a.slice r s x z : ℝ → ℂ)) := by
    apply (h.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a:=(1/2:ℝ)) (b:=(5/2:ℝ)))
    intro t ht
    exact by_contra fun hh => ht (deriv_outside isClosed_Icc (a.d_supp r s x z) k t hh)
  refine (Real.one_add_pow_mul_norm_fourier_le h hint u).trans ?_
  exact add_le_add (a.d_norm_integral r s x z)
    (mul_le_mul_of_nonneg_left (a.d_integral r s x z j) (by positivity))

end Frame
namespace Frame
variable (a : Frame B) (r s : ℕ) (x y : ℝ)

def zLog (u : ℝ) := a.test r s x y (Real.exp u)
lemma zLog_active {u : ℝ} (h : a.zLog r s x y u ≠ 0) : |u| ≤ 2 := by
  apply log_support
  · exact le_of_not_gt fun hh => h (a.ht _ _ _ _ _ (by tauto))
  · exact le_of_not_gt fun hh => h (a.ht _ _ _ _ _ (by tauto))

lemma z_smooth (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j (fun z => a.test r s x y z)) := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact contDiff_of_differentiable_iteratedDeriv fun j _ => a.dz r s j x y
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2
theorem zLog_ten (hB : ∀ j, 0 < B j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Frame B) (r s : ℕ) (x y : ℝ), Envelope₁₀ (a.zLog r s x y) K := by
  let M := ∑ j ∈ range 11, B j
  have hM : 0 < M := sum_pos (fun i _ => hB i) (by simp)
  obtain ⟨C,hC,hc⟩ := jet_chain (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp) 10
  refine ⟨C * M * (1+‖(1:ℂ)‖)^10,by positivity,fun a r s x y => ?_⟩
  let f := fun j => iteratedDeriv j (fun z => a.test r s x y z)
  let g := fun (j : ℕ) u => f j (Real.exp u)
  have hd (j : ℕ) : deriv (g j) = fun u => 1 * ((Real.exp u:ℂ) * g (j+1) u) := by
    funext u
    have h : HasDerivAt (f j) (f (j+1) (Real.exp u)) (Real.exp u) := by
      unfold f
      rw [iteratedDeriv_succ]
      exact (a.dz r s j x y _).hasDerivAt
    have hh := (h.scomp u (Real.hasDerivAt_exp u)).deriv
    simpa only [g,Function.comp_def,one_mul,Complex.real_smul] using hh
  have hv (j : ℕ) (hj : j ≤ 10) (u : ℝ) (_ : u ∈ Set.Icc (-8:ℝ) 8) : ‖g j u‖ ≤ M := by
    refine le_trans (b:=B j) ?_ (single_le_sum (f:=B) (fun i _ => (hB i).le)
      (mem_range.mpr (by omega)))
    exact a.bzz r s j x y (Real.exp u)
  have hj := hc g 1 M hM.le (fun j => (a.z_smooth r s x y j).comp Real.contDiff_exp) hd hv
  have h0 : g 0 = a.zLog r s x y := by funext u; simp [g,f,zLog]
  rw [h0] at hj
  refine ⟨hj.nn,hj.smooth,fun u hu => ?_,hj.bound⟩
  by_contra hh
  have hv' := abs_le.mp (a.zLog_active r s x y hh)
  exact hu ⟨by linarith [hv'.1],by linarith [hv'.2]⟩

end Frame
end WattSum
end

/-! ### FrameFourier -/

/-! Absolute convergence and decay for the completed sums. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus
open scoped Classical SchwartzMap FourierTransform
variable {B : ℕ → ℝ} {T η : ℝ} {n r s c : ℕ} {j : ℤ}

namespace Box
variable (p : Box)

lemma flatParam (a : Frame B) : Params p.cLen p.dLen p.nLen p.R p.S a.sign 1 := by
  have h := a.abs
  refine ⟨?_,?_,?_,p.hr,p.hs,fun hh => ?_,le_rfl⟩
  · unfold cLen; linarith [p.hc]
  · unfold dLen; linarith [p.hd]
  · rw [nLen_eq]; linarith [p.hN]
  · simp [hh] at h

def flatTestFn (a : Frame B) : Weight :=
  fun c d n r s => a.test ⌊r⌋₊ ⌊s⌋₊ (n/p.N) (d/p.D) (c/p.C)

def flatInner (a : Frame B) (n r s : ℕ) :=
  ∑ c ∈ Icc 1 ⌊3*p.C⌋₊,
    ∑ d ∈ (Icc 1 ⌊3*p.D⌋₊).filter (fun d : ℕ => Nat.Coprime (r*d) (s*c)),
      a.test r s ((n:ℝ)/p.N) ((d:ℝ)/p.D) ((c:ℝ)/p.C) *
        WattEnergy.osc (a.sign*n) (s*c) r d

lemma flatInner_eq (a : Frame B) : p.flatInner a = kernel p.cLen p.dLen a.sign 1 0 0 (p.flatTestFn a) := by
  funext n r s
  simp only [flatInner,kernel,lineSum,residue,one_mul,Nat.mod_one,filter_true,flatTestFn,Nat.floor_natCast,
    cLen,dLen,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_filter]

lemma flatScale_eq (a : Frame B) :
    scale p.cLen p.dLen p.nLen p.R p.S a.sign 1 = 27/4 * p.X := by
  unfold WattEnergy.scale cLen dLen nLen X
  rw [a.abs]
  push_cast
  ring

lemma flatAdm (a : Frame B) (ht : Allowance (27*p.X) T) :
    Allowance (4*scale p.cLen p.dLen p.nLen p.R p.S a.sign 1) T := by
  rwa [flatScale_eq,←mul_assoc,show (4:ℝ)*(27/4) = 27 by norm_num]

def flatTerm (a : Frame B) (n r s c : ℕ) (j : ℤ) :=
  harmonic p.D (s*c) r (a.sign*n)
    (a.slice r s (n/p.N) (c/p.C)) j

def flatColumn (a : Frame B) (j : ℤ) : Coef :=
  fun n r s => ∑ c ∈ Icc 1 ⌊3*p.C⌋₊, p.flatTerm a n r s c j

lemma flatCol_sum (a : Frame B) (n r s : ℕ) :
    Summable (fun j => p.flatColumn a j n r s) :=
  summable_sum fun _ _ => harmonic_sum p.dp _ _ _ _

lemma flatCol_total (a : Frame B) (n r : ℕ) (hs : s ∈ band p.S) :
    HasSum (fun j => p.flatColumn a j n r s) (p.flatInner a n r s) := by
  have hs₁ := (mem_Icc.mp (band_sub _ hs)).1
  suffices he : (∑' j : ℤ, p.flatColumn a j n r s) = p.flatInner a n r s by
    rw [←he]
    exact (p.flatCol_sum a n r s).hasSum
  unfold flatColumn flatInner flatTerm
  rw [Summable.tsum_finsetSum (fun c _ => harmonic_sum p.dp (s*c) r (a.sign*n)
    (a.slice r s (n/p.N) (c/p.C)))]
  refine sum_congr rfl fun c hc => ?_
  have hm : 1 ≤ s*c := Nat.mul_pos hs₁ (mem_Icc.mp hc).1
  exact (strip_poisson p.dp hm r (a.sign*n) (a.slice r s (n/p.N) (c/p.C))
    (a.d_supp r s (n/p.N) (c/p.C))).symm

lemma flatTerm_outside (a : Frame B) {c : ℕ} (hc : (c:ℝ) ≤ p.cLen/4) (n r s : ℕ) (j : ℤ) :
    p.flatTerm a n r s c j = 0 := by
  apply harmonic_vanish
  intro y
  rw [Frame.slice_apply]
  apply a.ht
  right; right; left
  rw [div_lt_iff₀ p.cp]
  unfold cLen at hc
  linarith [p.cp]

lemma flatCol_active (a : Frame B) (j : ℤ) (n r s : ℕ) :
    p.flatColumn a j n r s = ∑ c ∈ active 1 0 p.cLen, p.flatTerm a n r s c j := by
  have he : residue 1 0 p.cLen = Icc 1 ⌊3*p.C⌋₊ := by
    simp only [residue,cLen,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Nat.mod_one,filter_true]
  rw [flatColumn,active,he]
  symm
  refine sum_subset (filter_subset ..) fun c hc h => ?_
  exact p.flatTerm_outside a (le_of_not_gt fun hh => h (mem_filter.mpr ⟨hc,hh⟩)) n r s j

lemma flatCutoff_each (a : Frame B)
    (hη : 0 < η) (hj : p.window η < |(j:ℝ)|)
    (hs : s ∈ band p.S) (hc : c ∈ Icc 1 ⌊3*p.C⌋₊) (n r : ℕ) :
    ‖p.flatTerm a n r s c j‖ * (p.X^2 * (j:ℝ)^2) ≤ 36 * decayCost B (cutoffPower η + 2) := by
  have h₁ := p.dp
  have h₂ := p.xp
  have hm : 1 ≤ s*c := Nat.mul_pos (mem_Icc.mp (band_sub _ hs)).1 (mem_Icc.mp hc).1
  have hp : (0:ℝ) < ↑(s*c) := by exact_mod_cast hm
  have hsc := p.sc_upper hs hc
  let f := a.slice r s (n/p.N) (c/p.C)
  let u := (j:ℝ)*p.D/↑(s*c)
  let t := cutoffPower η
  have hz := p.cutoff_scale hη hj hm hsc
  have hh : |u|^(t+2) * ‖𝓕 (f:ℝ → ℂ) u‖ ≤ decayCost B (t+2) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans
      (a.hat_decay r s (n/p.N) (c/p.C) (t+2) u)
  have hml : (↑(s*c):ℝ)^2 ≤ 36*p.X^2*p.D := by
    have hl := hsc.trans (mul_le_mul_of_nonneg_left p.sc_le_X (by norm_num))
    refine (pow_le_pow_left₀ hp.le hl 2).trans ?_
    rw [mul_pow,show (6:ℝ)^2 = 36 by norm_num]
    exact le_mul_of_one_le_right (by positivity) p.hd
  have hgeom : p.D * (p.X^2*(j:ℝ)^2) ≤ 36 * (p.X^4 * |u|^2) := by
    rw [sq_abs]
    unfold u
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hml (sq_nonneg (j:ℝ))]
  calc
    _ ≤ (p.D * ‖𝓕 (f:ℝ → ℂ) u‖) * (p.X^2 * (j:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (harmonic_bound p.dp _ _ _ _ _) (by positivity)
    _ = p.D * (p.X^2*(j:ℝ)^2) * ‖𝓕 (f:ℝ → ℂ) u‖ := by ring
    _ ≤ 36 * (|u|^t * |u|^2) * ‖𝓕 (f:ℝ → ℂ) u‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact hgeom.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) (by norm_num))
    _ ≤ 36 * decayCost B (t+2) := by
      rw [←pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Box
end WattSum
end

/-! ### FrameZero -/

/-! The zero frequency in the general coefficient case. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus MaynardPascadi.Smooth
open scoped Classical FourierTransform

variable {B : ℕ → ℝ} {m n r s c : ℕ} {T : ℝ}

namespace Box
variable (p : Box)

lemma flatTau_n (a : Frame B) (ht : Allowance (27*p.X) T) (hn : n ∈ small p.nLen) :
    tau n ≤ T := by
  have hu := ((p.flatParam a).numerator hn).2
  rw [Int.natAbs_mul,a.abs,one_mul,Int.natAbs_natCast] at hu
  exact (p.flatAdm a ht).divisors n (mem_Icc.mp hn).1 hu

lemma flatZero_each (a : Frame B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (hs : s ∈ band p.S) (hc : c ∈ active 1 0 p.cLen) (r : ℕ) :
    ‖p.flatTerm a n r s c 0‖ ≤ (p.D/(p.S*p.cLen/12) * (2*B 0*(T*gfac n s))) * gfac n c := by
  have h₁ := p.sp
  have h₂ := p.dp
  have h₃ := (p.flatParam a).basic.1
  have h₄ := hB 0
  have h₅ := ht.pos
  have hsc := (sc_range h₃ h₁ hs hc).1
  have hm := (show 0 < p.S*p.cLen/12 by positivity).trans_le hsc
  let : NeZero (s*c) := ⟨(Nat.cast_pos.mp hm).ne'⟩
  by_cases hr : r.Coprime (s*c)
  · have h := ram_gcd hr ((p.flatParam a).numerator hn).1
    rw [Int.natAbs_mul,a.abs,one_mul,Int.natAbs_natCast] at h
    have hh := h.trans (mul_le_mul (p.flatTau_n a ht hn) (gcd_prod (mem_Icc.mp hn).1 s c)
      (gcd_nn ..) ht.pos.le)
    have hns := gcd_nn n s
    have hnc := gcd_nn n c
    rw [flatTerm,harmonic_of_coprime hr,Int.cast_zero,Int.cast_zero,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul (div_le_div_of_nonneg_left h₂.le (by positivity) hsc)
      (mul_le_mul (a.hat_bound ..) hh (norm_nonneg _) (by positivity)) (by positivity)
        (by positivity)).trans_eq ?_
    ring
  · have hns := gcd_nn n s
    have hnc := gcd_nn n c
    rw [flatTerm,harmonic,dite_eq_right (fun h => hr h.1),norm_zero]
    positivity

lemma flatZero_column (a : Frame B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (hs : s ∈ band p.S) (r : ℕ) :
    ‖p.flatColumn a 0 n r s‖ ≤ (48*B 0*T^2*p.D/p.S)*gfac n s := by
  have h₁ := p.sp
  have h₂ := p.dp
  have h₃ := (p.flatParam a).basic.1
  have h₄ := hB 0
  have h₅ := ht.pos
  have hns := gcd_nn n s
  rw [p.flatCol_active]
  refine (norm_sum_le ..).trans ((sum_le_sum fun c hc => p.flatZero_each a hB ht hn hs hc r).trans ?_)
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (gcd_sum (mem_Icc.mp hn).1 (p.flatTau_n a ht hn) h₃.le (active_sub ..))
      (by positivity)).trans_eq ?_
  field_simp
  ring

lemma flatZero_row (a : Frame B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T)
    (hn : n ∈ small p.nLen) (r : ℕ) :
    ∑ s ∈ band p.S, ‖p.flatColumn a 0 n r s‖^2 ≤ 9216*(B 0)^2*T^5*p.D^2 := by
  have h := gcd_sq_sum (mem_Icc.mp hn).1 (p.flatTau_n a ht hn) p.sp.le (band_sub p.S)
  have h₁ := p.sp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
    (sq_nonneg (48*B 0*T^2*p.D/p.S))).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.flatZero_column a hB ht hn hs r) 2
  · field_simp
    ring

theorem flatZero_energy (a : Frame B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.flatColumn a 0) ≤ (loss B T)^2 * p.diagonal := by
  have hn := (p.flatParam a).basic.2.2.1
  have hr := p.rp
  have hd := p.dp
  have ht' := ht.pos
  have h₀ := hB 0
  have h₁ := hB 1
  have h : (192 * lineCost (ctrl B) * T^4)^2 ≥ 55296*(B 0)^2*T^5 := by
    rw [mul_pow _ (T^4),←pow_mul]
    refine mul_le_mul ?_ (pow_le_pow_right₀ ht.one (by norm_num)) (by positivity) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (show (55296:ℝ) ≤ 576^2 by norm_num)
      (sq_nonneg (B 0))).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by unfold lineCost ctrl; linarith) _
  have hp : 0 ≤ 9216*(B 0)^2*T^5*p.D^2 := by positivity
  refine (upper_sum (range_card hn.le (Subset.rfl : small p.nLen ⊆ Icc 1 ⌊p.nLen⌋₊))
    (mul_nonneg (by positivity : 0 ≤ 2*p.R) hp) (fun _ hnn =>
      upper_sum (range_card (by positivity) (band_sub p.R)) hp
        (fun r _ => p.flatZero_row a hB ht hnn r))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h p.diag_pos.le)
  rw [nLen_eq,diagonal]
  ring

end Box
end WattSum
end

/-! ### Balance -/

/-! A bilinear spectral bound with independent heights.

Adapted from DIBound00, RedTeamSplitSwitchUpper, based on
Erdos287.ClassicalDI.CorrectedBound, copyright the Erdos287 contributors,
Apache-2.0. Both heights are parameters here. -/

noncomputable section

namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform

open scoped ComplexConjugate

def loss (Y A B : ℝ) := (max 1 (Y^2 / (A*B))) ^ ((1:ℝ)/4)

lemma loss_one (Y A B : ℝ) : 1 ≤ loss Y A B :=
  Real.one_le_rpow (le_max_left _ _) (by norm_num)

lemma loss_balances {Y A B t : ℝ} (hy : 0 < Y) (ha : 0 < A) (hb : 0 < B)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    Y^(2*t) ≤ loss Y A B * A^t * B^t := by
  calc
    _ = (Y^2 / (A*B))^t * A^t * B^t := by
      rw [mul_assoc,← Real.mul_rpow ha.le hb.le,
        ←Real.mul_rpow (by positivity) (by positivity),div_mul_cancel₀ _ (by positivity),
        ← Real.rpow_natCast_mul hy.le]
      norm_num
    _ ≤ _ := by
      have h' : (Y^2 / (A*B))^t ≤ loss Y A B :=
        (Real.rpow_le_rpow (by positivity) (le_max_right _ _) ht).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) ht')
      gcongr

set_option maxHeartbeats 1200000 in
theorem two_weight_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →L[ℂ] H) 
    {Y A B C : ℝ} (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C)
    (f : C(spectrum ℝ M, ℂ)) (r : spectrum ℝ M) (hr : (3 / 16 : ℝ) ≤ r.val)
    (hreg : 1 / 4 ≤ r.val → ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖f r‖ ≤ (C * loss Y A B) *
      growthRootWeight M A hA r *
        growthRootWeight M B hB r := by
  let hZ := hA
  by_cases hregular : 1 / 4 ≤ r.val
  · have hs : growthRootWeight M A hZ r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change A ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    have ht : growthRootWeight M B hB r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change B ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    change ‖f r‖ ≤ (C * loss Y A B) * growthRootWeight M A hZ r * growthRootWeight M B hB r
    rw [hs, ht, mul_assoc]
    rw [Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
    exact (hreg hregular).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (loss_one Y A B))
      (decayingRegularSurfaceWeight_nonneg _))
  · have hrE : r.val ∈ IntervalMean.exceptionalBand := ⟨hr, lt_of_not_ge hregular⟩
    have hpar := IntervalMean.exceptionalBand_parameter hrE
    have hh := (hexc hrE).trans (mul_le_mul_of_nonneg_left
      (loss_balances hY hA hB hpar.1 hpar.2) hC)
    have hd : decayingRegularSurfaceWeight r.val = 1 := by
      simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
        Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith [hrE.2]),
        mul_zero, Real.cosh_zero, add_zero, one_pow, div_one]
    change ‖f r‖ ≤ (C * loss Y A B) * growthRootWeight M A hZ r * growthRootWeight M B hB r
    simp only [growthRootWeight, ContinuousMap.coe_mk, hd, Real.sqrt_one, mul_one]
    convert hh using 1
    ring

set_option maxHeartbeats 1200000 in
theorem two_sided {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (x y : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ r : spectrum ℝ (bandLaplacian hN U), 1 / 4 ≤ r.val →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ x (complexContinuousCalculus (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) f y)‖ ^ 2 ≤
      (C * loss Y A B) ^ 2 *
        (Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
          IntervalMean.surfaceMass hN A I (fun n => conj (a n)) hn0) *
        (Real.exp 301000 * (1 + Q / N) * (∑ n ∈ J, ‖b n‖ ^ 2) +
          IntervalMean.surfaceMass hN B J (fun n => conj (b n)) hm0) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  change scalarMeasure M hM x =
    scalarMeasure M hM (bandCoefficientVector hN U I a hn0) at hmu
  change scalarMeasure M hM y =
    scalarMeasure M hM (bandCoefficientVector hN U J b hm0) at hnu
  have hsupportI := IntervalMean.bandCoefficientVector_scalar_support hN U I a hn0
  have hsupportJ := IntervalMean.bandCoefficientVector_scalar_support hN U J b hm0
  let s := growthRootWeight M A hA
  let t := growthRootWeight M B hB
  let G := loss Y A B
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ᵐ r ∂scalarMeasure M hM y, r.val ∈ Icc (3 / 16 : ℝ) U := by
    rw [hnu]
    exact hsupportJ
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    exact two_weight_bound M hY hA hB hC f r hr.1
      (hreg r) (hexc r)
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t (growthRootWeight_pos M A hA) x y hpt
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
        IntervalMean.surfaceMass hN A I (fun n => conj (a n)) hn0 := by
    rw [hmu]
    exact growthRootWeight_column_mass hN U hU A hA I a hP hn0 hnP hsupportI
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      Real.exp 301000 * (1 + Q / N) * (∑ n ∈ J, ‖b n‖ ^ 2) +
      IntervalMean.surfaceMass hN B J (fun n => conj (b n)) hm0 := by
    rw [hnu]
    exact growthRootWeight_column_mass hN U hU B hB J b hQ hm0 hmQ hsupportJ
  have hmass : 0 ≤ Real.exp 301000 * (1 + P / N) * (∑ n ∈ I, ‖a n‖ ^ 2) +
      IntervalMean.surfaceMass hN A I (fun n => conj (a n)) hn0 := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN hA.le I _ hn0)
  have hp := mul_le_mul ha hb (integral_nonneg (fun r => sq_nonneg (t r))) hmass
  apply hcs.trans
  convert mul_le_mul_of_nonneg_left hp (sq_nonneg (C * G)) using 1 <;> ring


end WattMean
end

/-! ### Band -/

/-! The estimate on a finite spectral band, valid at either cusp.
Based on DIBound00 of RedTeamSplitSwitchUpper, adapted from
Erdos287.ClassicalDI.CorrectedBound, copyright the Erdos287 contributors,
Apache-2.0. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform

open scoped ComplexConjugate

def cost {N : ℕ} (hN : 0 < N) (P A : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) : ℝ :=
  Real.exp 301000 * (1+P/N) * (∑ n ∈ I, ‖a n‖^2) +
    IntervalMean.surfaceMass hN A I a hn

lemma cost_nn {N : ℕ} (hN : 0 < N) {P A : ℝ} (hp : 0 ≤ P) (ha : 0 ≤ A)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) :
    0 ≤ cost hN P A I a hn := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN ha I a hn)

lemma cost_ge {N : ℕ} (hN : 0 < N) {P A : ℝ} (hp : 0 ≤ P) (ha : 0 ≤ A)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) :
    (1+P/N) * (∑ n ∈ I, ‖a n‖^2) ≤ cost hN P A I a hn := by
  unfold cost
  rw [mul_assoc]
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp (by norm_num))) (IntervalMean.surfaceMass_nonneg hN ha I a hn)

def arch {Y : ℝ} (g : LogTest Y) (A B : ℝ) :=
  2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * loss Y A B

lemma arch_nn {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (A B : ℝ) : 0 ≤ arch g A B :=
  mul_nonneg (mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY))
    (zero_le_one.trans (loss_one Y A B))

set_option maxHeartbeats 1200000 in
theorem band {N : ℕ} (hN : 0 < N) (T : ℝ) (hT : 1/4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y A B : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool)
    (x : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) x =
      scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)) :
    ‖inner ℂ x
      (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandProfile hN T g hY same) (bandCoefficientVector hN T J b hm0))‖ ≤
      arch g A B * Real.sqrt (cost hN P A I a hn0) *
        Real.sqrt (cost hN Q B J (fun m => conj (b m)) hm0) := by
  let f := bandProfile hN T g hY same
  have hbase := diRegularBudget_nonneg g hY
  have hc : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) :=
    mul_nonneg (by norm_num) hbase
  have hreg (r : spectrum ℝ (bandLaplacian hN T)) (hr : 1 / 4 ≤ r.val) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          decayingRegularSurfaceWeight r.val := by
    cases same
    · exact (oppositeRegularProfile_upper hN T g hY r hr).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_regular hN T g hY r hr]
      exact (sameSignRegularProfile_upper hN T g hY r).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
  have hexc (r : spectrum ℝ (bandLaplacian hN T))
      (hr : r.val ∈ IntervalMean.exceptionalBand) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
    have hr' : r.val ∈ Selberg.exceptionalSpectralBand := ⟨hr.1, hr.2.le⟩
    cases same
    · exact CorrectedBound.oppositeRegularProfile_exceptional_upper hN T g hY r hr'
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_exceptional hN T g hY r hr.2.le]
      exact sameSignExceptionalProfile_upper hN T g hY r hr'
  have hh := two_sided hN T hT I J (fun n => conj (a n)) b
    hP hQ (zero_lt_one.trans_le hY) hA hB hn0 hm0 hnP hmQ
    x (bandCoefficientVector hN T J b hm0) hmu rfl f hc hreg hexc
  simp only [Complex.norm_conj, Complex.conj_conj] at hh
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (arch_nn g hY A B) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (cost_nn hN hP.le hA.le I a hn0),
    Real.sq_sqrt (cost_nn hN hQ.le hB.le J _ hm0)]
  simpa only [cost, arch, f, Complex.norm_conj] using hh

theorem band_mixed {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y A B : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) :
    ‖mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      arch g A B * Real.sqrt (cost (Nat.mul_pos hu hv) P A I a hn0) *
        Real.sqrt (cost (Nat.mul_pos hu hv) Q B J (fun m => conj (b m)) hm0) := by
  let hN := Nat.mul_pos hu hv
  exact band hN T hT I J a b hP hQ hA hB g hY hn0 hm0 hnP hmQ same
    (CuspTransport.unitary w hu (bandCoefficientVector hN T I (fun n => conj (a n)) hn0))
    (band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T) _
      (bandCoefficientVector_projection hN T I (fun n => conj (a n)) hn0))

end WattMean
end

/-! ### Positive -/

/-! Two-sided estimates on positive-frequency geometric sums. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight
open scoped ComplexConjugate Topology

variable {u v N : ℕ} {P Q A B Y : ℝ}

def barrier (g : LogTest Y) (A B : ℝ) :=
  400 * derivativeBudget g + 2 * arch g A B

lemma barrier_nn (g : LogTest Y) (hY : 1 ≤ Y) (A B : ℝ) : 0 ≤ barrier g A B := add_nonneg (mul_nonneg (by norm_num) (derivativeBudget_nonneg g))
    (mul_nonneg (by norm_num) (arch_nn g hY _ _))

def price (hN : 0 < N) (P A : ℝ)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) : ℝ :=
  cost hN P A (natCarrier I) (natCoefficient a) (natCarrier_nonzero I hi)

lemma price_ge (hN : 0 < N) (hP : 0 < P) (hA : 0 < A)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) :
    (1+P/N)*(∑ n ∈ I, ‖a n‖^2) ≤ price hN P A I a hi := by
  rw [←natCoefficient_energy]
  exact cost_ge hN hP.le hA.le _ _ _

lemma price_nn (hN : 0 < N) (hP : 0 < P) (hA : 0 < A)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) :
    0 ≤ price hN P A I a hi :=
  cost_nn hN hP.le hA.le _ _ _

theorem positive_limit (hN : 0 < N) (hP : 0 < P) (hQ : 0 < Q)
    (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (g : LogTest Y) (hy : 1 ≤ Y) {z H : ℂ} {G : ℕ → ℂ}
    (ht : Tendsto (fun j => H - G j) atTop (𝓝 z))
    (hh : ‖H‖ ≤ 400 * derivativeBudget g *
      Real.sqrt ((1+P/N)*(∑ n ∈ I, ‖a n‖^2)) *
      Real.sqrt ((1+Q/N)*(∑ n ∈ J, ‖b n‖^2)))
    (hg : ∀ j : ℕ, 1/4 ≤ (j:ℝ) → ‖G j‖ ≤ arch g A B *
      Real.sqrt (price hN P A I a hi) *
      Real.sqrt (price hN Q B J (fun n => conj (b n)) hj)) :
    ‖z‖ ≤ barrier g A B * Real.sqrt (price hN P A I a hi) *
      Real.sqrt (price hN Q B J (fun n => conj (b n)) hj) := by
  refine le_of_tendsto ht.norm ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((1:ℝ)/4))] with j hj'
  have hl := price_ge hN hP hA I a hi
  have hr := price_ge hN hQ hB J (fun n => conj (b n)) hj
  simp only [Complex.norm_conj] at hr
  have hd := derivativeBudget_nonneg g
  have ha := arch_nn g hy A B
  refine (norm_sub_le _ _).trans ((add_le_add hh (hg j hj')).trans ?_)
  conv_rhs => rw [barrier,add_mul,add_mul]
  apply add_le_add
  · gcongr
  · gcongr
    linarith

set_option maxHeartbeats 1200000 in
theorem positive_mixed (hu : 1 < u) (hv : 0 < v) (hc : u.Coprime v)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖sameSignMixedGeometry (by omega : 0 < u) hv I J
        (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)‖ ≤
      barrier g A B * Real.sqrt (price (Nat.mul_pos (by omega : 0 < u) hv) P A I a hi) *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < u) hv) Q B J (fun n => conj (b n)) hj) := by
  let hu' : 0 < u := by omega
  let hN := Nat.mul_pos hu' hv
  let _ : NeZero (u*v) := ⟨hN.ne'⟩
  let w := CuspNormalizer.cuspData u v hc
  have ht := band_sameSign_mixed_columns_trace w hu hv I J (fun n => conj (a n)) b hi hj g hy
  refine positive_limit hN hP hQ hA hB I J a b hi hj g hy ht ?_ ?_
  · simpa only [Complex.norm_conj] using
      mixedHolomorphicPairing_bound w hu' g I J (fun n => conj (a n)) b
        hP hQ hi hj hip hjq
  intro j hj'

  rw [natBandColumn_eq _ _ I _ hi,natBandColumn_eq _ _ J _ hj]
  exact band_mixed w hu' hv _ hj' (natCarrier I) (natCarrier J)
    (natCoefficient a) (natCoefficient b) hP hQ hA hB g hy
    (natCarrier_nonzero I hi) (natCarrier_nonzero J hj)
    (natCarrier_length I hip) (natCarrier_length J hjq) true

end WattMean
end

/-! ### Ordinary -/

/-! The cusp at infinity, including the diagonal case. Parts of the
band argument are adapted from RedTeamSplitSwitchUpper.DIBound01,
based on Erdos287, copyright the Erdos287 contributors, Apache-2.0. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight HolomorphicPoincare HolomorphicSieve
open Erdos287.SpectralGap.Hecke
open scoped ComplexConjugate Topology ModularForm

variable {N v : ℕ} {P Q A B Y : ℝ}

lemma translate_identity {k : ℕ} (f : Forms (1*v) k) :
    cuspTranslate (identityNormalizer v).inverse zero_lt_one f = f := by
  ext z
  have h := cuspTranslate_coe (identityNormalizer v).inverse zero_lt_one f
  rw [normalizerGL,CuspNormalizer.Data.element_inverse,identityNormalizer_element,
    inv_one,map_one] at h
  simpa using congrFun h z

lemma holo_eq [NeZero (1*v)] (g : LogTest Y) (n m : ℕ) :
    mixedNeumannHolomorphicSpectrum (identityNormalizer v) zero_lt_one g n m =
      neumannHolomorphicSpectrum g (1*v) n m := by
  unfold mixedNeumannHolomorphicSpectrum neumannHolomorphicSpectrum
  simp only [translate_identity]

def holo (N : ℕ) [NeZero N] (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ) :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) * neumannHolomorphicSpectrum g N n m

theorem holo_bound (N : ℕ) [NeZero N] (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hP : 0 < P) (hQ : 0 < Q)
    (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q) :
    ‖holo N g I J a b‖ ≤ 400 * derivativeBudget g *
      Real.sqrt ((1+P/N)*(∑ n ∈ I, ‖a n‖^2)) *
      Real.sqrt ((1+Q/N)*(∑ n ∈ J, ‖b n‖^2)) := by
  have h := mixedHolomorphicPairing_bound (identityNormalizer N) zero_lt_one g I J a b
    hP hQ hi hj hip hjq
  unfold mixedHolomorphicPairing at h
  simp_rw [holo_eq] at h
  simpa only [Nat.one_mul,holo] using h

def same_ordinary (N : ℕ) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) *
    ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
      (by exact_mod_cast (hn n n.property).ne') (by exact_mod_cast (hm m m.property).ne')
      (div_pos (Real.exp_pos (-10)) hY) g.physical

set_option maxHeartbeats 1200000 in
theorem ordinary_profile (hN : 0 < N) (T : ℝ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (g : LogTest Y) (hY : 1 ≤ Y) :
    sameSignOrdinaryMaassBandPairing hN T g n m hn hm =
      inner ℂ (bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne'))
        (complexContinuousCalculus (bandLaplacian hN T)
          (bandLaplacian_isSelfAdjoint hN T)
          (CorrectedBound.completeSameSignProfile hN T g hY)
          (bandRadialCoefficient hN T (n : ℤ) (by exact_mod_cast hn.ne'))) := by
  let x := bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne')
  let y := bandRadialCoefficient hN T (n : ℤ) (by exact_mod_cast hn.ne')
  let f := CorrectedBound.completeSameSignProfile hN T g hY
  refine Eq.trans ?_ (complexContinuousCalculus_pairing_spectrum (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) f x y).symm
  refine spectrumMatrixSpectralIntegral_congr_ae_pair (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) (fun t => sameSignPositiveMultiplier g t.val) f x y ?_ ?_
  · filter_upwards [bandRadialCoefficient_selberg_support hN T (m:ℤ)
      (by exact_mod_cast hm.ne')] with r hr
    exact (completeSameSignProfile_eq_bandProfile hN T g hY r hr).symm
  · filter_upwards [bandRadialCoefficient_selberg_support hN T (n:ℤ)
      (by exact_mod_cast hn.ne')] with r hr
    exact (completeSameSignProfile_eq_bandProfile hN T g hY r hr).symm

set_option maxHeartbeats 1200000 in
theorem ordinary_trace [NeZero N] (hN : 0 < N)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => holo N g I J a b -
      inner ℂ (natBandColumn hN (j : ℝ) I a)
        (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
          (bandLaplacian_isSelfAdjoint hN (j : ℝ))
          (CorrectedBound.completeSameSignProfile hN (j : ℝ) g hY)
          (natBandColumn hN (j : ℝ) J b))) atTop
      (𝓝 (same_ordinary N I J a b hm hn g (zero_lt_one.trans_le hY))) := by
  let f (j : ℕ) (m : I) (n : J) : ℂ := (star (a m) * b n) *
    (neumannHolomorphicSpectrum g N n m -
      sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n m (hn n n.property) (hm m m.property))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 (same_ordinary N I J a b hm hn g (zero_lt_one.trans_le hY))) := by
    apply tendsto_finsetSum
    intro m _
    apply tendsto_finsetSum
    intro n _
    exact (nAtive_sameSign_ordinary_trace hN (hn n n.property) (hm m m.property)
      g hY).const_mul _
  refine ht.congr (fun j => Eq.symm ?_)
  rw [natBandColumn_eq_radial_sum hN _ I a hm, natBandColumn_eq_radial_sum hN _ J b hn]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold holo
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [f]
  rw [ordinary_profile hN (j : ℝ) (hn n n.property) (hm m m.property) g hY]
  simp only [starRingEnd_apply]
  ring

end WattMean
end

/-! ### Negative -/

/-! The raw, opposite-sign Kloosterman sum in the same normalization. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight
open scoped ComplexConjugate Topology

variable {u v N : ℕ} {P Q A B Y : ℝ}

lemma negative_limit (hN : 0 < N)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hi : ∀ n ∈ I, n ≠ 0) (hj : ∀ n ∈ J, n ≠ 0)
    (g : LogTest Y) (hy : 1 ≤ Y) {z : ℂ} {G : ℕ → ℂ}
    (ht : Tendsto G atTop (𝓝 ((2/Real.pi:ℝ) • z)))
    (hg : ∀ j : ℕ, 1/4 ≤ (j:ℝ) → ‖G j‖ ≤ arch g A B *
      Real.sqrt (cost hN P A I a hi) *
      Real.sqrt (cost hN Q B J (fun n => conj (b n)) hj)) :
    ‖z‖ ≤ barrier g A B * Real.sqrt (cost hN P A I a hi) *
      Real.sqrt (cost hN Q B J (fun n => conj (b n)) hj) := by
  have h := le_of_tendsto ht.norm (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((1:ℝ)/4)) |>.mono hg)
  have hpi := Real.pi_pos
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at h
  have hh : 1 ≤ 2*(2/Real.pi) := by
    rw [←mul_div_assoc,le_div_iff₀ hpi]
    linarith [Real.pi_le_four]
  have hd := derivativeBudget_nonneg g
  have ha := arch_nn g hy A B
  refine (le_mul_of_one_le_left (norm_nonneg _) hh).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  gcongr
  unfold barrier
  linarith

theorem negative_mixed (hu : 1 < u) (hv : 0 < v) (hc : u.Coprime v)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hi : ∀ n ∈ I, n < 0) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P)
    (hjq : ∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖mixedOppositeRawGeometry (by omega : 0 < u) hv I J
        (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)‖ ≤
      barrier g A B * Real.sqrt (cost (Nat.mul_pos (by omega : 0 < u) hv)
        P A I a (fun n h => (hi n h).ne)) *
      Real.sqrt (cost (Nat.mul_pos (by omega : 0 < u) hv)
        Q B J (fun n => conj (b n)) (fun n h => (hj n h).ne')) := by
  let hu' : 0 < u := by omega
  let hN := Nat.mul_pos hu' hv
  let w := CuspNormalizer.cuspData u v hc
  have ht := band_opposite_mixed_bilinear_trace w hu hv I J (fun n => conj (a n)) b
    hi hj g (zero_lt_one.trans_le hy)
  have hr := mixedOppositeRawGeometry_eq hu' hv I J (fun n => conj (a n)) b
    hi hj g (zero_lt_one.trans_le hy)
  have hh := congrArg (fun z : ℂ => (2/Real.pi:ℝ) • z) hr
  rw [smul_smul,show (2/Real.pi:ℝ)*(Real.pi/2) = 1 by
    field_simp [Real.pi_ne_zero],one_smul] at hh
  rw [←hh] at ht
  refine negative_limit hN I J a b (fun n h => (hi n h).ne)
    (fun n h => (hj n h).ne') g hy ht ?_
  exact fun j hj' => band_mixed w hu' hv _ hj' I J a b hP hQ hA hB g hy
    (fun n h => (hi n h).ne) (fun n h => (hj n h).ne') hip hjq false

end WattMean
end

/-! ### OrdinarySigns -/

/-! Bounds at infinity for both signs. The ordinary opposite-sign trace
uses the argument in BlueKloostermanModulationV2.Pack47 at arbitrary
level. The bilinear step adapts RedTeamSplitSwitchUpper.DIAux01,
based on Erdos287 (copyright the Erdos287 contributors, Apache-2.0). -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight
open scoped ComplexConjugate Topology

variable {N : ℕ} {P Q A B Y : ℝ}

theorem positive_ordinary (hN : 0 < N)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖same_ordinary N I J (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)‖ ≤
      barrier g A B * Real.sqrt (price hN P A I a hi) *
      Real.sqrt (price hN Q B J (fun n => conj (b n)) hj) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have ht := ordinary_trace hN I J (fun n => conj (a n)) b hi hj g hy
  refine positive_limit hN hP hQ hA hB I J a b hi hj g hy ht ?_ ?_
  · simpa only [Complex.norm_conj] using
      holo_bound N g I J (fun n => conj (a n)) b hP hQ hi hj hip hjq
  intro j hj'
  rw [natBandColumn_eq _ _ I _ hi,natBandColumn_eq _ _ J _ hj]
  exact band hN _ hj' (natCarrier I) (natCarrier J)
    (natCoefficient a) (natCoefficient b) hP hQ hA hB g hy
    (natCarrier_nonzero I hi) (natCarrier_nonzero J hj)
    (natCarrier_length I hip) (natCarrier_length J hjq) true _ rfl

private lemma two_pi_smul_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E) :
    (2 / Real.pi : ℝ) • Inner.inner ℂ u ((Real.pi / 2 : ℝ) • v) = Inner.inner ℂ u v := by
  have h : ((Real.pi / 2 : ℝ) • v) = ((Real.pi / 2 : ℝ) : ℂ) • v := (Complex.coe_smul _ _).symm
  rw [h, inner_smul_right, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp, Complex.ofReal_one, one_mul]

private theorem opposite_trace (hN : 0 < N) {n m : ℤ} (hn : 0 < n) (hm : m < 0) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => Inner.inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((2 / Real.pi : ℝ) • ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_lt hm)
        (div_pos (Real.exp_pos (-10)) hY) g.physical)) := by
  let l := Real.exp (-10) / Y
  let U := Real.exp 10 / Y
  have hl : 0 < l := div_pos (Real.exp_pos _) hY
  have hlU : l ≤ U := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hY.le
  have hcut : ∀ P, g.physical P ≠ 0 → l ≤ P ∧ P ≤ U := by
    intro P hP
    exact ⟨(logTest_physical_support g hY hP).1, (logTest_physical_support g hY hP).2.1⟩
  have hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z := by
    intro z hz
    exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window_on_tsupport hz).1)
  have hdi := ordinary_singleton_di_tendsto_of_cutoff_trace hN n m (ne_of_gt hn) (ne_of_lt hm)
    g hY hl hlower
    (ordinaryCutoffGeometricSum N (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (fun D hD => nAtiveDI_ordinary_cutoff_trace hN hn hm (logTest_physical_contDiff g hY)
      hl hlU (lt_of_lt_of_le zero_lt_one hD) hcut)
    (ordinaryCutoffGeometricSum_tendsto N (ne_of_gt hn) (ne_of_lt hm)
      (logTest_physical_continuous g hY) hl hcut)
  refine (hdi.const_smul (2 / Real.pi : ℝ)).congr fun j => ?_
  rw [complexCFC_diTestProfile_eq_opposite _ _ g hY, ContinuousLinearMap.smul_apply]
  exact two_pi_smul_inner _ _


def opposite_ordinary (N : ℕ) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) *
    ordinaryPhysicalGeometricSum N (ne_of_gt (hn n n.property)) (ne_of_lt (hm m m.property))
      (div_pos (Real.exp_pos (-10)) hY) g.physical

set_option maxHeartbeats 1200000 in
theorem opposite_bilinear (hN : 0 < N)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n) (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandCoefficientVector hN (j : ℝ) I a (fun m hmI => ne_of_lt (hm m hmI)))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandCoefficientVector hN (j : ℝ) J b (fun n hnJ => ne_of_gt (hn n hnJ))))) atTop
      (𝓝 ((2/Real.pi:ℝ) • opposite_ordinary N I J a b hm hn g hY)) := by
  let f : ℕ → I → J → ℂ := fun j m n => (star (a m) * b n) *
    inner ℂ (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt (hm m m.property)))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt (hn n n.property))))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 ((2/Real.pi:ℝ) • opposite_ordinary N I J a b hm hn g hY)) := by
    unfold opposite_ordinary
    simp_rw [Finset.smul_sum, ←mul_smul_comm]
    apply tendsto_finsetSum
    intro m hmI
    apply tendsto_finsetSum
    intro n hnJ
    exact (opposite_trace hN (hn n n.property) (hm m m.property) g hY).const_mul _
  have he (j : ℕ) : inner ℂ
      (bandCoefficientVector hN (j : ℝ) I a (fun m hmI => ne_of_lt (hm m hmI)))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandCoefficientVector hN (j : ℝ) J b (fun n hnJ => ne_of_gt (hn n hnJ)))) =
      ∑ m : I, ∑ n : J, f j m n := by
    simp only [bandCoefficientVector, map_sum, map_smul, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, f]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hmI
    apply Finset.sum_congr rfl
    intro n hnJ
    simp only [starRingEnd_apply]
    ac_rfl
  simpa only [← he] using ht

theorem negative_ordinary (hN : 0 < N)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hi : ∀ n ∈ I, n < 0) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P)
    (hjq : ∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖opposite_ordinary N I J (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)‖ ≤
      barrier g A B * Real.sqrt (cost hN P A I a (fun n h => (hi n h).ne)) *
      Real.sqrt (cost hN Q B J (fun n => conj (b n)) (fun n h => (hj n h).ne')) := by
  have ht := opposite_bilinear hN I J (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)
  refine negative_limit hN I J a b (fun n h => (hi n h).ne)
    (fun n h => (hj n h).ne') g hy ht ?_
  exact fun j hj' => band hN _ hj' I J a b hP hQ hA hB g hy
    (fun n h => (hi n h).ne) (fun n h => (hj n h).ne') hip hjq false _ rfl

end WattMean
end

/-! ### Geometry -/

/-! Exact log coordinates and finite geometric support on a dyadic pair. -/

noncomputable section
namespace WattSpec
open Finset Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

def kernel (r s c : ℕ) (ε : ℤ) (m n : ℕ) := geomTerm r s c ε (fun _ => 1) m n
def scale (r s : ℕ) (C : ℝ) (M N : ℕ) := 4*Real.pi*Real.sqrt ((M:ℝ)*N) / (s*C*Real.sqrt r)
def shift (M m : ℕ) := Real.log (Real.sqrt ((m:ℝ)/M))
def coord (C : ℝ) (c : ℕ) := Real.log ((c:ℝ)/C)
def spanC (C : ℝ) := Icc 1 ⌊C*Real.exp 10⌋₊

variable {r s c M N m n : ℕ} {ε : ℤ} {C : ℝ} {S T : Finset ℕ}

lemma scale_pos (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hm : 0 < M) (hn : 0 < N) :
    0 < scale r s C M N := by unfold scale; positivity

lemma exp_coord (hC : 0 < C) (hc : 0 < c) : Real.exp (coord C c) = (c:ℝ)/C :=
  Real.exp_log (by positivity)

lemma exp_shift (hM : 0 < M) (hm : 0 < m) : Real.exp (shift M m) = Real.sqrt ((m:ℝ)/M) :=
  Real.exp_log (by positivity)

lemma Slot.shift_le (h : Slot S M) (hm : m ∈ S) : |shift M m| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (h.sub hm)
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr h.one
  have hlo : 1 ≤ (m:ℝ)/M := (one_le_div hM).mpr (by exact_mod_cast h₁)
  have hhi : (m:ℝ)/M ≤ 2 := (div_le_iff₀ hM).mpr (by exact_mod_cast h₂.le)
  have hlo' : 1 ≤ Real.sqrt ((m:ℝ)/M) := by simpa using Real.sqrt_le_sqrt hlo
  have hhi' : Real.sqrt ((m:ℝ)/M) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  unfold shift
  rw [abs_of_nonneg (Real.log_nonneg hlo')]
  linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le hlo')]

lemma coord_eq (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hc : 0 < c)
    (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) :
    Real.log ((4*Real.pi*Real.sqrt ((m:ℝ)*n) / ((↑(s*c:ℕ):ℝ)*Real.sqrt r)) /
      scale r s C M N) = shift M m + shift N n - coord C c := by
  have hx := scale_pos hr hs hC hM hN
  apply Real.exp_injective
  rw [Real.exp_log (by positivity),Real.exp_sub,Real.exp_add,exp_shift hM hm,exp_shift hN hn,
    exp_coord hC hc,scale,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m),
    Real.sqrt_mul (Nat.cast_nonneg M),Real.sqrt_div (Nat.cast_nonneg m),
    Real.sqrt_div (Nat.cast_nonneg n)]
  field_simp

lemma term_eq (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hc : 0 < c)
    (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) (φ : ℝ → ℂ) :
    geomTerm r s c ε (fun w => φ (Real.log (w / scale r s C M N))) m n =
      kernel r s c ε m n * φ (shift M m + shift N n - coord C c) := by
  unfold kernel geomTerm
  split
  · dsimp only
    rw [coord_eq hr hs hC hc hM hN hm hn]
    ring
  · rw [zero_mul]

lemma in_span (hC : 0 < C) (hc : 0 < c) (hk : coord C c ≤ 10) : c ∈ spanC C := by
  refine mem_Icc.mpr ⟨hc,Nat.le_floor ?_⟩
  have h' := Real.exp_le_exp.mpr hk
  rw [exp_coord hC hc] at h'
  exact (div_le_iff₀ hC).mp h' |>.trans_eq (mul_comm _ _)

lemma geom_sum (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hS : Slot S M) (hT : Slot T N) (hm : m ∈ S) (hn : n ∈ T) (ξ : ℝ) :
    geom r s ε (fun w => linear ξ (Real.log (w / scale r s C M N))) m n =
      ∑ c ∈ spanC C, kernel r s c ε m n * linear ξ (shift M m + shift N n - coord C c) := by
  unfold geom
  rw [tsum_eq_sum (s:=spanC C)]
  · exact sum_congr rfl fun c hc => term_eq hr hs hC (mem_Icc.mp hc).1
      hS.one hT.one (hS.pos _ hm) (hT.pos _ hn) _
  intro c hc
  rcases Nat.eq_zero_or_pos c with h|h
  · simp [geomTerm,h]
  rw [term_eq hr hs hC h hS.one hT.one (hS.pos _ hm) (hT.pos _ hn),linear]
  have hv : shift M m + shift N n - coord C c ∉ Set.Icc (-8:ℝ) 8 :=
    fun hh => hc (in_span hC h (by
      linarith [hh.1,(abs_le.mp (hS.shift_le hm)).2,(abs_le.mp (hT.shift_le hn)).2]))
  rw [cut_zero hv,zero_mul,mul_zero]

end WattSpec
end

/-! ### Separate -/

/-! Two applications of Mellin inversion for independent row and column factors. -/

noncomputable section
namespace WattSpec
open Finset
open scoped FourierTransform

theorem separate {ι : Type*} {J K L : ℝ} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ)
    (F G : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Envelope (F i) K) (hg : ∀ i ∈ s, Envelope (G i) L)
    (h : ∀ ξ η, ‖∑ i ∈ s, a i * (𝓕 (F i) ξ * 𝓕 (G i) η) * wave ((ξ-η)*x i)‖ ≤
      J * cap ξ * major K ξ * (cap η * major L η)) :
    ‖∑ i ∈ s, a i * G i (-x i) * F i (x i)‖ ≤ J * tax L * tax K := by
  refine absorb (J := J * tax L) s (fun i => a i * G i (-x i)) x F hf ?_
  intro ξ
  have h' : ∀ η, ‖∑ i ∈ s, (a i * (wave (ξ*x i) * 𝓕 (F i) ξ)) *
      (wave (η*(-x i)) * 𝓕 (G i) η)‖ ≤ J * cap ξ * major K ξ * cap η * major L η := by
    intro η
    refine le_trans ?_ ((h ξ η).trans_eq (by ring))
    apply le_of_eq
    apply congrArg (fun z : ℂ => ‖z‖)
    refine sum_congr rfl fun i hi => ?_
    rw [show (ξ-η)*x i = ξ*x i+η*(-x i) by ring,wave_add]
    ring
  refine le_trans ?_ ((absorb (J := J * cap ξ * major K ξ) s (fun i => a i * (wave (ξ*x i) * 𝓕 (F i) ξ))
    (fun i => -x i) G hg h').trans_eq (by ring))
  apply le_of_eq
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun i hi => ?_
  ring

end WattSpec
end

/-! ### Coordinates -/

/-! A bilinear estimate in log coordinates with a row weight and a column weight. -/

noncomputable section
namespace WattSpec
open Finset
open scoped ComplexConjugate FourierTransform

variable {δ θ R C K L U V H : ℝ} {r s M N : ℕ} {S T : Finset ℕ} {ε : ℤ}

lemma separate_three {J : ℝ} (S T W : Finset ℕ) (a : ℕ → ℕ → ℕ → ℂ) (x : ℕ → ℝ)
    (F G : ℕ → ℝ → ℂ) (hf : ∀ n ∈ T, Envelope (F n) K) (hg : ∀ m ∈ S, Envelope (G m) L)
    (h : ∀ ξ η, ‖∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ W, a m n c *
       (𝓕 (F n) ξ * 𝓕 (G m) η) * wave ((ξ-η)*x c)‖ ≤
      J * cap ξ * major K ξ * (cap η * major L η)) :
    ‖∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ W, a m n c * G m (-x c) * F n (x c)‖ ≤ J * tax L * tax K := by
  have h' := separate (J:=J) (K:=K) (L:=L) (S ×ˢ T ×ˢ W)
    (fun p => a p.1 p.2.1 p.2.2) (fun p => x p.2.2) (fun p => F p.2.1) (fun p => G p.1)
    (fun p hp => hf _ (mem_product.mp (mem_product.mp hp).2).1)
    (fun p hp => hg _ (mem_product.mp hp).1) (by simpa only [sum_product] using h)
  simpa only [sum_product] using h'

def curved (r s M N : ℕ) (C : ℝ) (ε : ℤ) (d : ℕ → ℂ) (m n c : ℕ) :=
  d n * kernel r s c ε m n * cut (shift M m + shift N n - coord C c)

def ltCoeff (M : ℕ) (G : ℕ → ℝ → ℂ) (ξ η : ℝ) (m : ℕ) :=
  conj (𝓕 (G m) η * wave ((ξ-η)*shift M m))
def rtCoeff (N : ℕ) (F : ℕ → ℝ → ℂ) (d : ℕ → ℂ) (ξ η : ℝ) (n : ℕ) :=
  d n * 𝓕 (F n) ξ * wave ((ξ-η)*shift N n)

lemma mix_wave (α β x ξ : ℝ) :
    wave (ξ*x) = wave (ξ*α) * wave (ξ*β) * wave (-ξ*(α+β-x)) := by
  rw [←wave_add,←wave_add]
  exact congrArg wave (by ring)

lemma trace_coords (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hS : Slot S M) (hT : Slot T N) (F G : ℕ → ℝ → ℂ) (d : ℕ → ℂ) (ξ η : ℝ) :
    ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC C, curved r s M N C ε d m n c *
       (𝓕 (F n) ξ * 𝓕 (G m) η) * wave ((ξ-η)*coord C c) =
      trace r s ε (scale r s C M N) (linear (-(ξ-η))) S T
        (ltCoeff M G ξ η) (rtCoeff N F d ξ η) := by
  unfold trace
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  rw [geom_sum hr hs hC hS hT hm hn,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [mix_wave (shift M m) (shift N n),ltCoeff,rtCoeff,curved,linear,starRingEnd_self_apply]
  ring

def logSum (r s : ℕ) (C : ℝ) (ε : ℤ) (S T : Finset ℕ)
    (d : ℕ → ℂ) (F G : ℕ → ℝ → ℂ) :=
  ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC C,
    d n * kernel r s c ε m n * G m (-coord C c) * F n (coord C c)

lemma logSum_eq (hS : Slot S M) (hT : Slot T N)
    (F G : ℕ → ℝ → ℂ) (d : ℕ → ℂ) (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2) :
    logSum r s C ε S T d F G =
      ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC C,
        curved r s M N C ε d m n c * G m (-coord C c) * F n (coord C c) := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => sum_congr rfl fun c _ => ?_
  by_cases h : F n (coord C c) = 0
  · rw [h,mul_zero,mul_zero]
  have hv : |shift M m + shift N n - coord C c| ≤ 4 :=
    (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      (by linarith [hS.shift_le hm,hT.shift_le hn,hf n hn _ h]))
  rw [curved,cut_one hv,mul_one]

theorem log_bound (hR : 0 < R) (h : TraceBound δ θ R)
    (hH : 0 < H) (ht : ∀ ξ, Test (linear ξ) (H*cap ξ))
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1) (hC : 0 < C)
    (hS : Slot S M) (hT : Slot T N) (F G : ℕ → ℝ → ℂ) (d : ℕ → ℂ)
    (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2)
    (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hF : ∀ n ∈ T, Envelope (F n) K) (hG : ∀ m ∈ S, Envelope (G m) L)
    (hv : 0 ≤ V) (hd : ∀ n ∈ T, ‖d n‖ ≤ V) :
    ‖logSum r s C ε S T d F G‖ ≤
      H * R * V * profile δ θ (scale r s C M N) (r*s) M N * tax L * tax K := by
  rw [logSum_eq hS hT F G d hf]
  refine separate_three _ _ _ _ _ F G hF hG ?_
  intro ξ η
  rw [trace_coords hr hs hC hS hT]
  have hu' := major_nn hl η
  have hv' := mul_nonneg hv (major_nn hk ξ)
  have h₁ (m : ℕ) (hm : m ∈ S) : ‖ltCoeff M G ξ η m‖ ≤ major L η := by
    rw [ltCoeff,Complex.norm_conj,norm_mul,norm_wave,mul_one]
    exact (hG m hm).hat η
  have h₂ (n : ℕ) (hn : n ∈ T) : ‖rtCoeff N F d ξ η n‖ ≤ V * major K ξ := by
    rw [rtCoeff,norm_mul,norm_wave,mul_one,norm_mul]
    exact mul_le_mul (hd n hn) ((hF n hn).hat ξ) (norm_nonneg _) hv
  have hx := scale_pos hr hs hC hS.one hT.one
  have hp := profile_nn δ θ (scale r s C M N) (r*s) M N
  refine (h hr hs hrs he hx hS hT hu' hv' h₁ h₂ (ht _)).trans ?_
  rw [show cap (-(ξ-η)) = cap (ξ-η) by simp only [cap,abs_neg]]
  have hm := major_nn hk ξ
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap_sub ξ η) hH.le)
    (show 0 ≤ R * major L η * (V * major K ξ) *
      profile δ θ (scale r s C M N) (r*s) M N by positivity)).trans_eq ?_
  ring

end WattSpec
end

/-! ### GeometricTerm -/

/-! Identifying the individual Poisson terms with the geometric side. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus WattSpec
open scoped FourierTransform SchwartzMap

variable {B : ℕ → ℝ} {m n q r s c : ℕ} {σ : ℤ}
def ys := Set.Icc (1/2:ℝ) (5/2)

lemma sign_move [NeZero q] (hσ : |σ| = 1) (v : ZMod q) (k : ℤ) :
    kloostermanSum q (↑(σ*m:ℤ)) (v * ↑(k*n:ℤ)) =
      kloostermanSum q m (v * ((↑(σ*k:ℤ) : ZMod q)*n)) := by
  rcases eq_or_eq_neg_of_abs_eq (hσ.trans (abs_one : |(1:ℤ)| = 1).symm) with h|h
  · simp [h]
  · have h' := kloostermanSum_transfer_unit q m (v * (k*n)) (-1 : (ZMod q)ˣ)
    simpa [h] using h'.symm

namespace Box
variable (p : Box)

def tone (σ : ℤ) (s m : ℕ) (y : ℝ) := -((σ:ℝ)*m)*p.D*y/(s*p.C)
def leftWave (σ : ℤ) (s : ℕ) (y : ℝ) (m : ℕ) := twist (p.tone σ s m y)
def rightWave (a : Data B) (r s : ℕ) (y : ℝ) (n : ℕ) := a.zLog r s (n/p.N) y

lemma tone_exact (hc : 0 < c) (σ : ℤ) (s m : ℕ) (y : ℝ) :
    p.tone σ s m y * Real.exp (-coord p.C c) = -((↑(σ*m:ℤ):ℝ)*p.D/(↑(s*c:ℕ):ℝ))*y := by
  rw [Real.exp_neg,exp_coord p.cp hc,tone]
  push_cast
  have := p.cp
  by_cases hs : s = 0
  · simp [hs]
  · field_simp

lemma wave_exact (a : Data B) (hc : 0 < c) (σ : ℤ) (s m r n : ℕ) (y : ℝ) :
    p.leftWave σ s y m (-coord p.C c) * p.rightWave a r s y n (coord p.C c) =
      wave (-((↑(σ*m:ℤ):ℝ)*p.D/(↑(s*c:ℕ):ℝ))*y) * a.test r s (n/p.N) y (c/p.C) := by
  by_cases h : p.rightWave a r s y n (coord p.C c) = 0
  · rw [rightWave,Data.zLog,exp_coord p.cp hc] at h
    rw [rightWave,Data.zLog,exp_coord p.cp hc,h,mul_zero,mul_zero]
  have hh : |coord p.C c| ≤ 2 := a.zLog_active _ _ _ _ h
  rw [leftWave,twist,cut_one (by rw [abs_neg]; linarith),one_mul,p.tone_exact hc,
    rightWave,Data.zLog,exp_coord p.cp hc]

lemma slice_hat (a : Data B) (hc : 0 < c) (σ : ℤ) (s m r n : ℕ) :
    𝓕 (a.slice r s (n/p.N) (c/p.C) : ℝ → ℂ) ((↑(σ*m:ℤ):ℝ)*p.D/(↑(s*c:ℕ):ℝ)) =
      ∫ y in ys, p.leftWave σ s y m (-coord p.C c) *
        p.rightWave a r s y n (coord p.C c) := by
  rw [Real.fourier_eq',setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul,Data.slice_apply,p.wave_exact a hc,RCLike.inner_apply,conj_trivial,wave]
    apply congrArg (fun z : ℂ => z * a.test r s (n/p.N) y (c/p.C))
    apply congrArg Complex.exp
    push_cast
    ring
  · intro y hy
    rw [p.wave_exact a hc,a.d_supp _ _ _ _ _ hy,mul_zero]

lemma term_exact (a : Data B) (hr : 0 < r) (hc : 0 < c) (hσ : |σ| = 1) (s m n : ℕ) :
    p.term a n r s c (σ*m) =
      ((p.D*Real.sqrt r:ℝ):ℂ) * (WattSpec.kernel r s c (σ*a.sign) m n *
        ∫ y in ys, p.leftWave σ s y m (-coord p.C c) *
          p.rightWave a r s y n (coord p.C c)) := by
  unfold term harmonic WattSpec.kernel BilateralLocal.geomTerm
  split
  next h =>
    let _ : NeZero (s*c) := ⟨h.2⟩
    dsimp only
    rw [p.slice_hat a hc,sign_move hσ]
    push_cast
    have hp : (Real.sqrt (r:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs => h.2 (by simp [hs])
    field_simp
  · rw [zero_mul,mul_zero]

lemma col_span (a : Data B) (j : ℤ) (n r s : ℕ) :
    p.column a j n r s = ∑ c ∈ spanC p.C, p.term a n r s c j := by
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.floor_mono ?_)) ?_
  · rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 10]) p.cp.le
  intro c hc h
  have h' : 3*p.C < c := lt_of_not_ge fun hh => h (mem_Icc.mpr ⟨(mem_Icc.mp hc).1,Nat.le_floor hh⟩)
  apply harmonic_vanish
  intro y
  rw [Data.slice_apply]
  apply a.ht
  right; right; right; right; right
  rw [lt_div_iff₀ p.cp]
  linarith [p.cp]

lemma wave_continuous (a : Data B) (σ : ℤ) (r s m n : ℕ) (x : ℝ) :
    Continuous (fun y => p.leftWave σ s y m (-x) * p.rightWave a r s y n x) := by
  have h : Continuous (fun y => p.tone σ s m y * Real.exp (-x)) := by
    unfold tone
    fun_prop
  exact (continuous_const.mul (smooth_wave.continuous.comp h)).mul
    (a.d_smooth r s (n/p.N) (Real.exp x)).continuous

end Box
end WattSum
end

/-! ### Fractions -/

/-! Relating the two normalizations of the geometric side term by term. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology

variable {r s q m n c : ℕ} {ε : ℤ} {Y : ℝ}

lemma signed_abs (hε : |ε| = 1) (m : ℕ) : (ε*m).natAbs = m := by
  rcases eq_or_eq_neg_of_abs_eq (hε.trans (abs_one : |(1:ℤ)| = 1).symm) with h|h <;> simp [h]

lemma mixed_cop (z : MixedModulus r s) : r.Coprime (s*z.val) := by
  simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp z.property.2

set_option maxHeartbeats 900000 in
lemma mixed_klo (z : MixedModulus r s) (hε : |ε| = 1) (m n : ℕ) :
    star (mixedKloostermanSum z (ε*m) n) =
      Goldbach.Dyadic2k.HighModulus.kloostermanSum (s*z.val) m
        ((↑(ZMod.unitOfCoprime r (mixed_cop z))⁻¹ : ZMod (s*z.val)) * ((ε:ZMod (s*z.val))*n)) := by
  rw [star_mixedKloostermanSum]
  have h : ZMod.unitOfIsCoprime (r:ℤ) z.property.2 =
      ZMod.unitOfCoprime r (mixed_cop z) := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime,ZMod.coe_unitOfIsCoprime,Int.cast_natCast]
  let u := (ZMod.unitOfCoprime r (mixed_cop z))⁻¹
  unfold mixedKloostermanSum
  rw [h]
  change Goldbach.Dyadic2k.HighModulus.kloostermanSum (s*z.val) (↑(n:ℤ))
    (↑((ε*(m:ℤ)) * ((u : ZMod (s*z.val)).val : ℤ))) = _
  rw [Int.cast_natCast,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    mul_comm _ (u : ZMod (s*z.val)),kloostermanSum_transfer_unit,kloostermanSum_swap_args]
  have he := WattSum.sign_move (m:=m) (n:=n) hε (u : ZMod (s*z.val)) 1
  rw [one_mul,mul_one,Int.cast_natCast] at he
  exact he

lemma mixed_arg (z : MixedModulus r s) (hε : |ε| = 1) (m n : ℕ) :
    mixedPhysicalArgument (n:ℤ) (ε*m) z =
      4*Real.pi*Real.sqrt ((m:ℝ)*n) / ((↑(s*z.val:ℕ):ℝ)*Real.sqrt r) := by
  rw [mixedPhysicalArgument,signed_abs hε,Int.natAbs_natCast,mixedRealModulus,
    mul_comm (n:ℝ),mul_comm (Real.sqrt (r:ℝ))]

lemma mixed_term (z : MixedModulus r s) (hε : |ε| = 1) (m n : ℕ) (φ : ℝ → ℂ) :
    star (mixedKloostermanSum z (ε*m) n) *
        ((1/mixedRealModulus z) • φ (mixedPhysicalArgument n (ε*m) z)) =
      geomTerm r s z.val ε φ m n := by
  rw [geomTerm,dite_eq_left (show r.Coprime (s*z.val) ∧ s*z.val ≠ 0 from
    ⟨mixed_cop z,z.property.1.ne'⟩),mixed_arg z hε,mixed_klo z hε,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_one,mixedRealModulus,mul_comm (Real.sqrt (r:ℝ))]
  dsimp only
  ring

lemma ordinary_arg (z : Modulus s) (hε : |ε| = 1) (m n : ℕ) :
    ordinaryPhysicalArgument (n:ℤ) (ε*m) z =
      4*Real.pi*Real.sqrt ((m:ℝ)*n) / (z.val:ℝ) := by
  rw [ordinaryPhysicalArgument,signed_abs hε,Int.natAbs_natCast,mul_comm (n:ℝ)]

lemma ordinary_klo (q : ℕ) [NeZero q] (hε : |ε| = 1) (m n : ℕ) :
    conj (Kloosterman.sum q ((n:ℤ):ZMod q) ((ε*(m:ℤ):ℤ):ZMod q)) =
      Goldbach.Dyadic2k.HighModulus.kloostermanSum q m
        ((↑(ZMod.unitOfCoprime 1 (Nat.coprime_one_left q))⁻¹ : ZMod q) * ((ε:ZMod q)*n)) := by
  change star (MaassPoincare.kloostermanSum q n (ε*m)) = _
  rw [star_kloostermanSum]
  change Goldbach.Dyadic2k.HighModulus.kloostermanSum q (↑(n:ℤ)) (↑(ε*(m:ℤ):ℤ)) = _
  rw [←ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime,Nat.cast_one,ZMod.inv_one,Int.cast_natCast,
    kloostermanSum_swap_args]
  have he := WattSum.sign_move (m:=m) (n:=n) hε (1:ZMod q) 1
  rw [one_mul,mul_one,one_mul (n:ℤ),Int.cast_natCast] at he
  exact he

lemma ordinary_term (z : Modulus s) (hε : |ε| = 1) (m n : ℕ) (φ : ℝ → ℂ) :
    conj (Kloosterman.sum z.val ((n:ℤ):ZMod z.val) ((ε*(m:ℤ):ℤ):ZMod z.val)) *
        ((1/(z.val:ℝ)) • φ (ordinaryPhysicalArgument n (ε*m) z)) =
      geomTerm 1 s (z.val/s) ε φ m n := by
  obtain ⟨c,hc⟩ := z.property.2
  have hs : 0 < s := Nat.pos_of_dvd_of_pos z.property.2 z.property.1
  have hz : z.val/s = c := by rw [hc,Nat.mul_div_cancel_left c hs]
  have hq : 0 < s*c := hc ▸ z.property.1
  have eq : z = (⟨s*c,hq,dvd_mul_right _ _⟩ : Modulus s) := Subtype.ext hc
  rw [ordinary_arg z hε,ordinary_klo z.val hε,hz,eq]
  unfold geomTerm
  rw [dite_eq_left (show Nat.Coprime 1 (s*c) ∧ s*c ≠ 0 from
    ⟨Nat.coprime_one_left _,hq.ne'⟩)]
  dsimp only
  rw [Nat.cast_one,Real.sqrt_one,mul_one,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  ring

end WattMean
end

/-! ### Physical -/

/-! Passing from a finite list of physical moduli to the series over c. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight Finset
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology

variable {r s q m n c : ℕ} {ε : ℤ} {Y : ℝ}

theorem physical_mixed (hr : 0 < r) (hs : 0 < s) (hε : |ε| = 1)
    (hn : (n:ℤ) ≠ 0) (hm : ε*(m:ℤ) ≠ 0) (g : LogTest Y) (hy : 0 < Y) :
    mixedPhysicalGeometricSum hr hs hn hm (div_pos (Real.exp_pos (-10)) hy) g.physical =
      geom r s ε g.physical m n := by
  let hl := div_pos (Real.exp_pos (-10)) hy
  let Z := mixedPhysicalModuli hr hs hn hm hl
  unfold mixedPhysicalGeometricSum geom
  rw [tsum_eq_sum (s:=Z.image (fun z : MixedModulus r s => z.val))]
  · have inj : Set.InjOn (fun z : MixedModulus r s => z.val) Z :=
      fun _ _ _ _ h => Subtype.ext h
    rw [sum_image inj]
    exact sum_congr rfl fun z hz => mixed_term z hε m n _
  intro c hc
  rw [geomTerm]
  split
  next h =>
    dsimp only
    have hc' : g.physical (4*Real.pi*Real.sqrt ((m:ℝ)*n) / ((↑(s*c:ℕ):ℝ)*Real.sqrt r)) = 0 := by
      by_contra hnz
      let z : MixedModulus r s := ⟨c,Nat.pos_of_ne_zero h.2,
        Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using h.1)⟩
      have hz : z ∈ Z := by
        unfold Z
        rw [mem_mixedPhysicalModuli_iff,mixed_arg z hε]
        exact (logTest_physical_support g hy hnz).1
      exact hc (mem_image.mpr ⟨z,hz,rfl⟩)
    rw [hc',zero_mul,zero_div]
  · rfl

theorem physical_ordinary (hs : 0 < s) (hε : |ε| = 1)
    (hn : (n:ℤ) ≠ 0) (hm : ε*(m:ℤ) ≠ 0) (g : LogTest Y) (hy : 0 < Y) :
    ordinaryPhysicalGeometricSum s hn hm (div_pos (Real.exp_pos (-10)) hy) g.physical =
      geom 1 s ε g.physical m n := by
  let hl := div_pos (Real.exp_pos (-10)) hy
  let Z := ordinaryPhysicalModuli s hn hm hl
  unfold ordinaryPhysicalGeometricSum geom
  rw [tsum_eq_sum (s:=Z.image (fun z => z.val/s))]
  · have inj : Set.InjOn (fun z : Modulus s => z.val/s) Z := by
      intro z hz w hw h
      apply Subtype.ext
      simpa only [Nat.mul_div_cancel' z.property.2,Nat.mul_div_cancel' w.property.2]
        using congrArg (fun k => s*k) h
    rw [sum_image inj]
    exact sum_congr rfl fun z hz => ordinary_term z hε m n _
  intro c hc
  rw [geomTerm]
  split
  next h =>
    dsimp only
    rw [Nat.cast_one,Real.sqrt_one,mul_one]
    have hc' : g.physical (4*Real.pi*Real.sqrt ((m:ℝ)*n) / (↑(s*c:ℕ):ℝ)) = 0 := by
      by_contra hnz
      let z : Modulus s := ⟨s*c,Nat.pos_of_ne_zero h.2,dvd_mul_right _ _⟩
      have hz : z ∈ Z := by
        unfold Z
        rw [mem_ordinaryPhysicalModuli_iff,ordinary_arg z hε]
        exact (logTest_physical_support g hy hnz).1
      exact hc (mem_image.mpr ⟨z,hz,Nat.mul_div_cancel_left c hs⟩)
    rw [hc',zero_mul,zero_div]
  · rfl

end WattMean
end

/-! ### Signed -/

/-! The same positive-frequency quadratic price applies to both signs. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight Finset
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology

variable {r s q m n M N : ℕ} {I J : Finset ℕ} {Y P Q A B : ℝ}

def backwards (I : Finset ℕ) : Finset ℤ := (natCarrier I).image (fun n => -n)
def backwardsCoeff (a : ℕ → ℂ) (n : ℤ) := star (natCoefficient a (-n))

lemma positive_at (hi : ∀ m ∈ I, 0 < m) : ∀ m ∈ natCarrier I, 0 < m := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  change 0 < (m:ℤ)
  exact_mod_cast hi m hm

lemma negative_at (hi : ∀ m ∈ I, 0 < m) : ∀ m ∈ backwards I, m < 0 := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  exact neg_lt_zero.mpr (positive_at hi m hm)

lemma backwards_length (hi : ∀ m ∈ I, (m:ℝ) ≤ 2*P) :
    ∀ m ∈ backwards I, (m.natAbs:ℝ) ≤ 2*P := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  rw [Int.natAbs_neg]
  exact natCarrier_length I hi m hm

lemma backwards_sum (I : Finset ℕ) {E : Type*} [AddCommMonoid E] (f : ℤ → E) :
    ∑ m ∈ backwards I, f m = ∑ m ∈ I, f (-(m:ℤ)) := by
  rw [backwards,sum_image (fun _ _ _ _ h => neg_injective h)]
  exact natCarrier_sum I (fun n => f (-n))

lemma backwards_price (hq : 0 < q) (P A : ℝ) (a : ℕ → ℂ) (hi : ∀ m ∈ I, 0 < m) :
    cost hq P A (backwards I) (backwardsCoeff a) (fun m h => (negative_at hi m h).ne) =
      price hq P A I a hi := by
  rw [price,cost,cost,backwards_sum,natCoefficient_energy,MellinBudget.surfaceMass_negate hq A
    (natCarrier I) (natCoefficient a) (natCarrier_nonzero I hi)]
  simp only [backwardsCoeff,natCoefficient,neg_neg,Int.toNat_natCast,norm_star,backwards]
  rfl

lemma sum_attach {E : Type*} [AddCommMonoid E] {α β : Type} (S : Finset α) (T : Finset β)
    (f : α → β → E) :
    ∑ m : S, ∑ n : T, f m n = ∑ m ∈ S, ∑ n ∈ T, f m n := by
  rw [Finset.sum_coe_sort S (fun m => ∑ n : T, f m n)]
  exact sum_congr rfl fun m _ => Finset.sum_coe_sort T (fun n => f m n)

def raw (r s : ℕ) (ε : ℤ) (φ : ℝ → ℂ) (I J : Finset ℕ) (a b : ℕ → ℂ) :=
  ∑ m ∈ I, ∑ n ∈ J, conj (a m) * b n * geom r s ε φ m n

lemma sum_pos (r s : ℕ) (φ : ℝ → ℂ)
    (I J : Finset ℕ) (a b : ℕ → ℂ) :
    ∑ m : I, ∑ n : J, star (a m) * b n * geom r s 1 φ m n =
      raw r s 1 φ I J a b := by
  exact sum_attach I J (fun m n => conj (a m) * b n * geom r s 1 φ m n)

lemma sum_neg (r s : ℕ) (φ : ℝ → ℂ) (I J : Finset ℕ) (a b : ℕ → ℂ) :
    ∑ m : backwards I, ∑ n : natCarrier J,
      star (conj (backwardsCoeff a m)) * natCoefficient b n *
        geom r s (-1) φ m.val.natAbs n.val.natAbs =
      raw r s (-1) φ I J a b := by
  let f (m n : ℤ) := star (conj (backwardsCoeff a m)) * natCoefficient b n *
    geom r s (-1) φ m.natAbs n.natAbs
  rw [sum_attach (backwards I) (natCarrier J) f,backwards_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [natCarrier_sum]
  simp only [f,backwardsCoeff,natCoefficient,neg_neg,Int.toNat_natCast,Int.natAbs_neg,
    Int.natAbs_natCast,starRingEnd_apply,star_star]

end WattMean
end

/-! ### Raw -/

/-! Applying the weighted estimate to the Kloosterman matrix at arbitrary
coprime r,s with either sign. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight Finset
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology

variable {r s q m n M N : ℕ} {I J : Finset ℕ} {Y P Q A B : ℝ}

lemma abs_pos_coe {n : ℤ} (hn : 0 < n) : (n.natAbs:ℤ) = n :=
  Int.natCast_natAbs n |>.trans (abs_of_pos hn)

lemma abs_neg_coe {m : ℤ} (hm : m < 0) : (-1:ℤ)*(m.natAbs:ℤ) = m := by
  rw [Int.natCast_natAbs,abs_of_neg hm]
  ring

set_option maxHeartbeats 900000 in
lemma raw_mixed_pos (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw r s 1 g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < r) hs) P A I (fun m => conj (a m)) hi) *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < r) hs) Q B J (fun n => conj (b n)) hj) := by
  have h := positive_mixed hr hs hrs hP hQ hA hB I J
    (fun m => conj (a m)) b hi hj hip hjq g hy
  simp only [Complex.conj_conj] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [←sum_pos]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  congr 1
  have hm : (1:ℤ)*(m.val:ℤ) ≠ 0 := by simpa using (hi m m.property).ne'
  have hn : (n.val:ℤ) ≠ 0 := by exact_mod_cast (hj n n.property).ne'
  have hh := physical_mixed (by omega : 0 < r) hs (abs_one : |(1:ℤ)| = 1)
    hn hm g (zero_lt_one.trans_le hy)
  simpa only [one_mul] using hh.symm

set_option maxHeartbeats 900000 in
lemma raw_mixed_neg (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw r s (-1) g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < r) hs) P A I a hi) *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < r) hs) Q B J (fun n => conj (b n)) hj) := by
  have h := negative_mixed hr hs hrs hP hQ hA hB (backwards I) (natCarrier J)
    (backwardsCoeff a) (natCoefficient b) (negative_at hi) (positive_at hj)
    (backwards_length hip) (natCarrier_length J hjq) g hy
  rw [backwards_price _ _ _ _ hi] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [←sum_neg]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  congr 1
  have hn := positive_at hj n n.property
  have hm := negative_at hi m m.property
  have hh := physical_mixed (by omega : 0 < r) hs (show |(-1:ℤ)| = 1 by norm_num)
    (show (n.val.natAbs:ℤ) ≠ 0 by rw [abs_pos_coe hn]; exact hn.ne')
    (show (-1:ℤ)*(m.val.natAbs:ℤ) ≠ 0 by rw [abs_neg_coe hm]; exact hm.ne)
    g (zero_lt_one.trans_le hy)
  simpa only [abs_pos_coe hn,abs_neg_coe hm] using hh.symm

set_option maxHeartbeats 900000 in
lemma raw_ordinary_pos (hs : 0 < s)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw 1 s 1 g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price hs P A I (fun m => conj (a m)) hi) *
      Real.sqrt (price hs Q B J (fun n => conj (b n)) hj) := by
  have h := positive_ordinary hs hP hQ hA hB I J
    (fun m => conj (a m)) b hi hj hip hjq g hy
  simp only [Complex.conj_conj] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [←sum_pos]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  congr 1
  have hm : (1:ℤ)*(m.val:ℤ) ≠ 0 := by simpa using (hi m m.property).ne'
  have hn : (n.val:ℤ) ≠ 0 := by exact_mod_cast (hj n n.property).ne'
  have hh := physical_ordinary hs (abs_one : |(1:ℤ)| = 1)
    hn hm g (zero_lt_one.trans_le hy)
  simpa only [one_mul] using hh.symm

set_option maxHeartbeats 900000 in
lemma raw_ordinary_neg (hs : 0 < s)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw 1 s (-1) g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price hs P A I a hi) *
      Real.sqrt (price hs Q B J (fun n => conj (b n)) hj) := by
  have h := negative_ordinary hs hP hQ hA hB (backwards I) (natCarrier J)
    (backwardsCoeff a) (natCoefficient b) (negative_at hi) (positive_at hj)
    (backwards_length hip) (natCarrier_length J hjq) g hy
  rw [backwards_price _ _ _ _ hi] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [←sum_neg]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  congr 1
  have hn := positive_at hj n n.property
  have hm := negative_at hi m m.property
  have hh := physical_ordinary hs (show |(-1:ℤ)| = 1 by norm_num)
    (show (n.val.natAbs:ℤ) ≠ 0 by rw [abs_pos_coe hn]; exact hn.ne')
    (show (-1:ℤ)*(m.val.natAbs:ℤ) ≠ 0 by rw [abs_neg_coe hm]; exact hm.ne)
    g (zero_lt_one.trans_le hy)
  simpa only [abs_pos_coe hn,abs_neg_coe hm] using hh.symm


def face (ε : ℤ) (a : ℕ → ℂ) : ℕ → ℂ :=
  if ε = 1 then fun m => conj (a m) else a

theorem raw_bound (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {ε : ℤ} (he : |ε| = 1)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw r s ε g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price (Nat.mul_pos hr hs) P A I (face ε a) hi) *
      Real.sqrt (price (Nat.mul_pos hr hs) Q B J (fun n => conj (b n)) hj) := by
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp he with rfl|rfl
  · rw [face,ite_eq_left rfl]
    rcases eq_or_lt_of_le (show 1 ≤ r from hr) with h|h
    · subst r
      simpa only [Nat.one_mul] using raw_ordinary_pos hs hP hQ hA hB a b hi hj hip hjq g hy
    exact raw_mixed_pos h hs hrs hP hQ hA hB a b hi hj hip hjq g hy
  · rw [face,ite_eq_right (by norm_num : (-1:ℤ) ≠ 1)]
    rcases eq_or_lt_of_le (show 1 ≤ r from hr) with h|h
    · subst r
      simpa only [Nat.one_mul] using raw_ordinary_neg hs hP hQ hA hB a b hi hj hip hjq g hy
    exact raw_mixed_neg h hs hrs hP hQ hA hB a b hi hj hip hjq g hy

end WattMean
end
