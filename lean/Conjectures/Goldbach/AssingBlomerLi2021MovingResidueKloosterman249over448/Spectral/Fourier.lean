import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Means
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.LSeries.PrimesInAP
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageDirichlet -/

/-! A dyadic bound with a power saving contradicts weighted Dirichlet divergence. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {N p : ℕ} {r : ℝ}
theorem summable_of_dyadic {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hr : 0 < r) (C : ℝ)
    (hd : ∀ Y : ℕ, 0 < Y → ∑ n∈Ico Y (2*Y), f n ≤ C / (Y:ℝ)^r) :
    Summable f := by
  let a := ((2:ℝ)^r)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hr)
  have hs := (summable_geometric_of_lt_one ha hb).mul_left C
  have h : ∀ k : ℕ, ∑ n∈range (2^k), f n ≤ f 0 + ∑ j∈range k, C * a^j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hd (2^k) (by positivity)
      rw [show (↑((2:ℕ)^k) : ℝ)^r = ((2:ℝ)^r)^k by
        push_cast
        rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (k : ℝ),
          Real.rpow_mul_natCast (by norm_num)]] at hh
      rw [pow_succ',←sum_range_add_sum_Ico _ (by omega : 2^k ≤ 2 * 2^k),
        sum_range_succ,←add_assoc]
      refine add_le_add ih ?_
      simpa only [a,div_eq_mul_inv,inv_pow] using hh
  apply summable_of_sum_range_le (c:=f 0 + ∑' j : ℕ, C*a^j) hf
  intro n
  have hC : 0 ≤ C := by
    have h := (sum_nonneg (s:=Ico 1 (2*1)) (fun i _ => hf i)).trans (hd 1 one_pos)
    simpa using h
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self (n:=n)).le)
    (fun i _ _ => hf i)).trans ((h n).trans (add_le_add_right
      (hs.sum_le_tsum (range n) (fun j _ => mul_nonneg hC (pow_nonneg ha _))) _))

open ArithmeticFunction ArithmeticFunction.vonMangoldt

def ap (N M p : ℕ) : ℝ :=
  if M < p then (if p.Prime then residueClass (1:ZMod N) p else 0) / p else 0

lemma ap_nonneg (N M n : ℕ) : 0 ≤ ap N M n := by
  unfold ap
  split
  · exact div_nonneg (by split; exact residueClass_nonneg _ _; exact le_rfl) (Nat.cast_nonneg _)
  exact le_rfl

lemma ap_diverges (hN : 0 < N) (M : ℕ) : ¬ Summable (ap N M) := by
  letI : NeZero N := ⟨hN.ne'⟩
  intro h
  apply not_summable_residueClass_prime_div (a:=(1:ZMod N)) isUnit_one
  apply (summable_congr_atTop (f₁:=ap N M) _).mp h
  filter_upwards [Filter.eventually_gt_atTop M] with n hn
  simp [ap,hn]


lemma ap_point {M Y : ℕ} {f : ℕ → ℝ} (hp : Y ≤ p) (hy : 0 < Y)
    (hf : 0 ≤ f p) (hr : 0 < r)
    (h : M < p → p.Prime → (p:ZMod N) = 1 → ((p:ℝ)^r)^2 ≤ f p) :
    ap N M p ≤ f p / (r*Y*(Y:ℝ)^r) := by
  have hY : 0 < (Y:ℝ) := by exact_mod_cast hy
  have hP : 0 < (p:ℝ) := by exact_mod_cast hy.trans_le hp
  have hYP : (Y:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 ≤ f p / (r*Y*(Y:ℝ)^r) := by positivity
  by_cases hm : M < p
  · by_cases hp' : p.Prime
    · by_cases hc : (p:ZMod N) = 1
      · have hh := h hm hp' hc
        simp only [ap,ite_eq_left hm,ite_eq_left hp',residueClass,Set.indicator_of_mem
          (show p ∈ {n:ℕ | (n:ZMod N) = 1} from hc),vonMangoldt_apply_prime hp']
        calc
          _ ≤ (p:ℝ)^r/r/p := div_le_div_of_nonneg_right
            (Real.log_le_rpow_div hP.le hr) hP.le
          _ = ((p:ℝ)^r)^2 / (r * p * (p:ℝ)^r) := by field_simp
          _ ≤ _ := div_le_div₀ hf hh (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left hYP hr.le)
              (Real.rpow_le_rpow hY.le hYP hr.le) (by positivity) (by positivity))
      simpa [ap,hm,hp',residueClass,hc] using hpos
    simpa [ap,hm,hp'] using hpos
  simpa [ap,hm] using hpos

theorem dyadic_impossible {f : ℕ → ℝ} (hN : 0 < N) (M : ℕ) (hr : 0 < r)
    (hf : ∀ p, 0 ≤ f p) (h : ∀ p : ℕ, M < p → p.Prime → (p:ZMod N) = 1 →
      ((p:ℝ)^r)^2 ≤ f p)
    (C : ℝ) (hc : ∀ Y : ℕ, 0 < Y → ∑ p∈Ico Y (2*Y), f p ≤ C * Y) : False := by
  apply ap_diverges hN M
  apply summable_of_dyadic (ap_nonneg N M) hr (C/r)
  intro Y hy
  have hY : 0 < (Y:ℝ) := by exact_mod_cast hy
  calc
    _ ≤ ∑ p ∈ Ico Y (2*Y), f p / (r*Y*(Y:ℝ)^r) := sum_le_sum fun p hp =>
      ap_point (mem_Ico.mp hp).1 hy (hf p) hr (h p)
    _ = (∑ p ∈ Ico Y (2*Y), f p) / (r*Y*(Y:ℝ)^r) := by rw [sum_div]
    _ ≤ C*Y / (r*Y*(Y:ℝ)^r) :=
      div_le_div_of_nonneg_right (hc Y hy) (by positivity)
    _ = _ := by field_simp

end MovingPlane.Hecke.Stage
end

/-! ### StageVanish -/

/-! A second moment at the finite primes forces every constant term to vanish in the exceptional case. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

def Cluster (N M Y : ℕ) := {q ∈ Ico Y (2*Y) | M < q ∧ q.Prime ∧ (q:ZMod N) = 1}

def SecondMoment (N : ℕ) (a : ℕ → ℂ) :=
  ∃ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 0 < Y →
    ∑ q ∈ Cluster N M Y, ‖a q‖^2 ≤ C * (Y:ℝ)^ε * Y

lemma cluster_weight {M Y : ℕ} {C ε : ℝ} (hε : 0 < ε) (hy : 0 < Y)
    (h : ∑ q ∈ Cluster N M Y, ‖a q‖^2 ≤ C * (Y:ℝ)^ε * Y) :
    ∑ q ∈ Cluster N M Y, (‖a q‖^2 / (q:ℝ)^ε + 1) ≤ (C+1) * Y := by
  have hY : 0 < (Y:ℝ) := by exact_mod_cast hy
  have hd : (Cluster N M Y).card ≤ Y :=
    (card_filter_le ..).trans (by rw [Nat.card_Ico]; omega)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_mul,one_mul]
  refine add_le_add ?_ (by exact_mod_cast hd)
  calc
    _ ≤ ∑ q ∈ Cluster N M Y, ‖a q‖^2 / (Y:ℝ)^ε := by
      refine sum_le_sum fun q hq => div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      exact Real.rpow_le_rpow hY.le
        (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hq).1).1) hε.le
    _ = (∑ q ∈ Cluster N M Y, ‖a q‖^2) / (Y:ℝ)^ε := (sum_div ..).symm
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (h.trans_eq (by ring))

theorem height_zero (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hp : ¬p ∣ N) (hk : 2 < ‖a p‖) (ha : SecondMoment N a) (g : Motion)
    {t : ℝ} (ht₀ : 0 < t) : height N F g t = 0 := by
  apply le_antisymm _ (height_nn ..)
  by_contra! h
  obtain ⟨ε,K,hε,hK,H⟩ := jump_primes hm ht he hp hk g ht₀ h
  obtain ⟨M,hM⟩ := ha
  obtain ⟨C,hC,H'⟩ := hM ε hε
  let f := fun q : ℕ => if M < q ∧ q.Prime ∧ (q:ZMod N) = 1 then
    2*K^2*(‖a q‖^2 / (q:ℝ)^ε + 1) else 0
  apply dyadic_impossible (f:=f) (NeZero.pos N) M (half_pos hε)
    (fun q => by dsimp [f]; split <;> positivity) _ (2*K^2*(C+1))
  · intro Y hy
    unfold f
    rw [←sum_filter,←mul_sum,mul_assoc (2*K^2)]
    exact mul_le_mul_of_nonneg_left (cluster_weight hε hy (H' Y hy)) (by positivity)
  intro q hm hq hv
  simpa only [f,if_pos (show M < q ∧ q.Prime ∧ (q:ZMod N) = 1 from ⟨hm,hq,hv⟩)]
    using H q hq hv

def Cuspidal (N : ℕ) (F : Motion → ℂ) := ∀ γ g, constant N F γ g = 0

theorem cusp_of_jump (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hp : ¬p ∣ N) (hk : 2 < ‖a p‖) (ha : SecondMoment N a) : Cuspidal N F := by
  intro γ g
  have h := (profile_le hm g 1 γ).trans_eq (height_zero hm ht he hp hk ha g one_pos)
  simpa [profile] using h

end MovingPlane.Hecke.Stage
end

/-! ### StageModes -/

/-! Horizontal Fourier coefficients, Bessel's inequality, and detection of a nonconstant section. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}
open scoped Real
open AddCircle

def horizontal (F : Motion → ℂ) (g : Motion) (x : ℝ) := F (up x * g)

lemma continuous_horizontal (hc : Continuous F) (g : Motion) :
    Continuous (horizontal F g) := by unfold horizontal; have := cont_up; fun_prop

lemma horizontal_period (hm : Automorphic χ F) (g : Motion) : Function.Periodic (horizontal F g) 1 := by
  intro x
  have h := hm.same_row (γ:=slide 1) (δ:=1) (by
    intro j; fin_cases j <;> simp [slide,Matrix.one_apply]) (up x * g)
  rw [map_one,one_mul,deck_slide,Int.cast_one,←mul_assoc,up_mul,add_comm] at h
  exact h

def unitPhase (m : ℤ) (x : ℝ) := fourier (-m) (x : AddCircle (1:ℝ))

lemma unitPhase_exp (m : ℤ) (x : ℝ) :
    unitPhase m x = Complex.exp (2 * π * Complex.I * (-m) * x) := by
  rw [unitPhase,fourier_coe_apply,Complex.ofReal_one,div_one,Int.cast_neg]

lemma continuous_unitPhase (m : ℤ) : Continuous (unitPhase m) := by
  simp_rw [show unitPhase m = _ from funext (unitPhase_exp m)]
  fun_prop

def mode (F : Motion → ℂ) (g : Motion) (m : ℤ) :=
  ∫ x in (0:ℝ)..1, unitPhase m x * horizontal F g x

lemma mode_eq (F : Motion → ℂ) (g : Motion) (m : ℤ) :
    mode F g m = fourierCoeffOn (zero_lt_one : (0:ℝ) < 1) (horizontal F g) m := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero,one_div,inv_one,one_smul,smul_eq_mul,mode,unitPhase_exp,fourier_coe_apply,
    Int.cast_neg,Complex.ofReal_one,div_one]

theorem mode_bessel (ht : Tame F) (g : Motion) (s : Finset ℤ) :
    ∑ m ∈ s, ‖mode F g m‖^2 ≤ ∫ x in (0:ℝ)..1, ‖horizontal F g x‖^2 := by
  have hc := continuous_horizontal ht.continuous g
  have hm : MemLp (horizontal F g) 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hh := hasSum_sq_fourierCoeffOn zero_lt_one hm
  simp only [sub_zero,inv_one,one_smul,←mode_eq] at hh
  exact hh.summable.sum_le_tsum s (fun _ _ => sq_nonneg _) |>.trans_eq hh.tsum_eq

lemma nonzero_mode (hm : Automorphic χ F) (ht : Tame F) (hf : F 1 ≠ F halfPoint) :
    ∃ m : ℤ, m ≠ 0 ∧ mode F 1 m ≠ 0 := by
  letI : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
  have h₀ : horizontal F 1 0 = horizontal F 1 1 := by
    simpa only [zero_add] using ((horizontal_period hm 1) 0).symm
  let f : C(AddCircle (1:ℝ), ℂ) := ⟨liftIco (1:ℝ) 0 (horizontal F 1),
    liftIco_zero_continuous h₀ (continuous_horizontal ht.continuous 1).continuousOn⟩
  have eq (m : ℤ) : fourierCoeff f m = mode F 1 m := by
    rw [mode_eq]
    change fourierCoeff (liftIco (1:ℝ) 0 (horizontal F 1)) m = _
    simpa only [zero_add] using fourierCoeff_liftIco_eq (T:=1) (a:=0) (horizontal F 1) m
  by_contra! H
  have h (m : ℤ) (h : m ≠ 0) : fourierCoeff f m = 0 := (eq m).trans (H m h)
  have hs : Summable (fourierCoeff f) := (hasSum_single (0:ℤ) h).summable
  have he (x : ℝ) (hx : x ∈ Set.Ico 0 (1:ℝ)) : horizontal F 1 x = fourierCoeff f 0 := by
    have e : f x = fourierCoeff f 0 • fourier 0 (x:AddCircle (1:ℝ)) :=
      (has_pointwise_sum_fourier_series_of_summable hs x).unique
        (hasSum_single 0 (fun m hm => by rw [h m hm,zero_smul]))
    rw [fourier_zero,smul_eq_mul,mul_one] at e
    exact (liftIco_zero_coe_apply (f:=horizontal F 1) hx).symm.trans e
  exact hf (by simpa only [horizontal,up_zero,mul_one,halfPoint] using
    (he 0 ⟨le_rfl,one_pos⟩).trans (he (1/2) (by constructor <;> norm_num)).symm)

end MovingPlane.Hecke.Stage
end

/-! ### StagePhase -/

/-! An integral frequency prime to p kills the expanding branch by translation through 1/p. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}
open scoped Real
open AddCircle

lemma unitPhase_add (m : ℤ) (x y : ℝ) :
    unitPhase m (x+y) = unitPhase m x * unitPhase m y := by
  rw [unitPhase_exp,unitPhase_exp,unitPhase_exp,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma unitPhase_int (m n : ℤ) : unitPhase m n = 1 := by
  rw [unitPhase_exp,Complex.ofReal_intCast]
  convert Complex.exp_int_mul_two_pi_mul_I (-m*n) using 2
  push_cast
  ring

lemma unitPhase_shift (m : ℤ) (x : ℝ) (n : ℕ) :
    unitPhase m (↑n+x) = unitPhase m x := by
  rw [unitPhase_add,←Int.cast_natCast,unitPhase_int,one_mul]

lemma unitPhase_part (m : ℤ) (x : ℝ) (n : ℕ) :
    unitPhase (m*p) (((1:ℝ)*n + x)/p) = unitPhase m x := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [one_mul,←unitPhase_shift m x n,unitPhase_exp,unitPhase_exp]
  congr 1
  push_cast
  field_simp

lemma unitPhase_fraction {m : ℤ} (hm : m ≠ 0) (hp : m.natAbs < p) :
    unitPhase m (1 / (p : ℝ)) ≠ 1 := by
  intro h
  rw [unitPhase_exp,Complex.exp_eq_one_iff] at h
  obtain ⟨k,hk⟩ := h
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have he : (-(m:ℂ)) / p = (k:ℂ) := by
    apply mul_right_cancel₀ hc
    convert hk using 1 <;> push_cast <;> ring
  have hd : (p:ℤ) ∣ -m := by
    have hh := (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne p))).mp he
    rw [mul_comm] at hh
    exact ⟨k,by exact_mod_cast hh⟩
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hm)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd))

lemma zero_dilate {f : ℝ → ℂ} (hf : Function.Periodic f 1)
    {m : ℤ} (hm : m ≠ 0) (hp : m.natAbs < p) :
    (∫ x in (0:ℝ)..1, unitPhase m x * f (p*x)) = 0 := by
  let H (x : ℝ) := unitPhase m x * f (p*x)
  have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hper : Function.Periodic f (p:ℝ) := by
    simpa only [nsmul_eq_mul,mul_one] using hf.nsmul p
  have hperiod : Function.Periodic H 1 := by
    intro x
    dsimp [H]
    rw [mul_add,mul_one,hper,add_comm x 1,
      show unitPhase m (1+x) = unitPhase m x by simpa using unitPhase_shift m x 1]
  have hshift (x : ℝ) : H (x+1/p) = H x * unitPhase m (1/p) := by
    dsimp [H]
    rw [mul_add,mul_one_div_cancel hp',hf,unitPhase_add]
    ring
  have hi : (∫ x in (0:ℝ)..1, H (x+1/p)) = ∫ x in (0:ℝ)..1, H x := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_comm (1:ℝ)] using hperiod.intervalIntegral_add_eq (1/p) 0
  simp_rw [hshift] at hi
  rw [intervalIntegral.integral_mul_const] at hi
  have hz : (∫ x in (0:ℝ)..1, H x) * (unitPhase m (1/p) - 1) = 0 := by
    rw [mul_sub,hi,mul_one,sub_self]
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (unitPhase_fraction hm hp))

end MovingPlane.Hecke.Stage
end

/-! ### StageExtract -/

/-! Extraction of Hecke eigenvalues from the prime multiples of a single frequency. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}
open scoped Real
open AddCircle

lemma mode_summands (h : AtPrime χ F p (a p)) (g : Motion) (m : ℤ) (x : ℝ) :
    (rad p : ℂ) * a p * (unitPhase m x * horizontal F g x) =
    χ p * (unitPhase m x * horizontal F ((tower p)⁻¹ * g) (p*x)) +
    ∑ b : ZMod p, (unitPhase (m*p) (((1:ℝ)*b.val+x)/p) *
      horizontal F (tower p * g) ((1*b.val+x)/p)) := by
  rw [horizontal,mul_left_comm,←h,Fintype.sum_option,mul_add,mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [badge_val,arm_none,←show tower p = stretch (rad p) (rad_pos p) from rfl,←mul_assoc (tower p)⁻¹,tower_high]
    change unitPhase m x * (χ p * F (up (p*x) * (tower p)⁻¹ * g)) = _
    rw [mul_assoc (up _),horizontal,mul_left_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [badge_val,arm_some,unitPhase_part]
  change unitPhase m x * (1 * F (tower p * up b.val * (up x * g))) = _
  rw [one_mul,mul_assoc (tower p),←mul_assoc (up _),up_mul,←mul_assoc,tower_low,
    mul_assoc,horizontal,one_mul]

theorem mode_eigen (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a) (hp : ¬p ∣ N)
    {m : ℤ} (hm₀ : m ≠ 0) (hp' : m.natAbs < p) (g : Motion) :
    a p * mode F g m = (rad p:ℂ) * mode F (tower p * g) (m*p) := by
  have ha := he p hp
  let d := (tower p)⁻¹ * g
  let f (x : ℝ) := unitPhase (m*p) x * horizontal F (tower p * g) x
  have hF := ht.continuous
  have hphase := continuous_unitPhase m
  have hd := continuous_horizontal hF d
  have hf : Continuous f := (continuous_unitPhase _).mul (continuous_horizontal hF _)
  have h₁ : Continuous (fun x : ℝ => χ p * (unitPhase m x * horizontal F d (p*x))) := by
    fun_prop
  have h₂ : Continuous (fun x : ℝ => ∑ b : ZMod p, f ((1*b.val+x)/p)) := by fun_prop
  apply mul_left_cancel₀ (rad_ne p)
  calc
    _ = ∫ x in (0:ℝ)..1, (rad p : ℂ) * a p * (unitPhase m x * horizontal F g x) := by
      rw [intervalIntegral.integral_const_mul,mul_assoc,mode]
    _ = ∫ x in (0:ℝ)..1, χ p * (unitPhase m x * horizontal F d (p*x)) +
        ∑ b : ZMod p, f ((1*b.val+x)/p) :=
      intervalIntegral.integral_congr (fun x _ => mode_summands ha g m x)
    _ = (p:ℂ) * mode F (tower p * g) (m*p) := by
      rw [intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
        intervalIntegral.integral_const_mul,zero_dilate (horizontal_period hm d) hm₀ hp',
        mul_zero,zero_add,period_sum hf]
      rfl
    _ = _ := by rw [←mul_assoc,←sq,show (rad p:ℂ)^2 = p by exact_mod_cast rad_sq p]

end MovingPlane.Hecke.Stage
end

/-! ### StageNet -/

/-! Continuity reduces a dyadic interval of primes to finitely many common evaluation heights. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}
open scoped Real
open AddCircle

lemma continuousAt_dil {t : ℝ} (ht : 0 < t) : ContinuousAt dil t := by
  have h : ContinuousOn dil (Set.Ioi (0:ℝ)) := by
    apply continuousOn_iff_continuous_restrict.mpr
    have he : (Set.Ioi (0:ℝ)).domRestrict dil = fun x : Set.Ioi (0:ℝ) =>
        stretch x.1 x.2 := funext fun x => dil_eq x.2
    rw [he]
    apply continuous_of_entries
    · exact continuous_const.div continuous_subtype_val (fun x => (show (0:ℝ) < x.1 from x.2).ne')
    · exact continuous_const
    · exact continuous_const
    · exact continuous_subtype_val
  exact h.continuousAt (lt_mem_nhds ht)

lemma continuous_mode (ht : Tame F) (m : ℤ) : Continuous (fun g => mode F g m) := by
  have h := ht.continuous
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun g x => unitPhase m x * horizontal F g x)
  have hu := cont_up
  have hm := continuous_unitPhase m
  unfold Function.uncurry horizontal
  fun_prop

lemma frequency_net (ht : Tame F) {m : ℤ} (h : mode F 1 m ≠ 0) :
    ∃ (S : Finset ℝ) (c : ℝ), 0 < c ∧ (∀ s ∈ S, s ∈ Set.Icc (1:ℝ) 2) ∧
    ∀ t ∈ Set.Icc (1:ℝ) 2, ∃ s ∈ S, c ≤ ‖mode F (dil (s/t)) m‖^2 := by
  let c := ‖mode F 1 m‖^2 / 2
  have hc : 0 < ‖mode F 1 m‖^2 := by have := norm_pos_iff.mpr h; positivity
  let U (s : ℝ) := {t : ℝ | c < ‖mode F (dil (s/t)) m‖^2}
  have hu (s : ℝ) (hs : s ∈ Set.Icc (1:ℝ) 2) : U s ∈ 𝓝 s := by
    have hsp := zero_lt_one.trans_le hs.1
    have he : 0 < s/s := by positivity
    have h₁ : ContinuousAt (fun t : ℝ => dil (s/t)) s :=
      (continuousAt_dil he).comp (continuousAt_const.div continuousAt_id hsp.ne')
    have h₂ : ContinuousAt (fun t : ℝ => ‖mode F (dil (s/t)) m‖^2) s :=
      (((continuous_mode ht m).continuousAt.comp h₁).norm.pow 2)
    apply h₂ (lt_mem_nhds _)
    change c < ‖mode F (dil (s/s)) m‖^2
    rw [div_self hsp.ne',dil_one]
    exact half_lt_self hc
  obtain ⟨S,hS,H⟩ := isCompact_Icc.elim_nhds_subcover U hu
  refine ⟨S,c,half_pos hc,hS,fun t h₀ => ?_⟩
  obtain ⟨s,h₁,h₂⟩ := Set.mem_iUnion₂.mp (H h₀)
  exact ⟨s,h₁,le_of_lt h₂⟩

end MovingPlane.Hecke.Stage
end

/-! ### StagePrime -/

/-! Prime eigenvalues are estimated by disjoint frequency channels at a fixed height. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}
open scoped Real
open AddCircle

variable {Y q : ℕ} {m : ℤ}

/-- A bound for the mean square on expanding horocycles. -/
def Low (F : Motion → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    (∫ x in (0:ℝ)..1, ‖horizontal F (dil t) x‖^2) ≤ C * (t^2)^ε

lemma class_ratio (hy : 0 < Y) (hq : q ∈ Ico Y (2*Y)) :
    rad q / rad Y ∈ Set.Icc (1:ℝ) 2 := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hq
  have hY : 0 < rad Y := by unfold rad; positivity
  constructor
  · exact (one_le_div hY).mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr hl))
  apply (div_le_iff₀ hY).mpr
  have h : (q:ℝ) < 2*Y := by exact_mod_cast hr
  have ht : 0 ≤ rad q := Real.sqrt_nonneg _
  nlinarith [rad_sq q,rad_sq Y]

lemma mode_at_prime (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hy : 0 < Y) (h₀ : m ≠ 0) (hq : q ∈ Cluster N m.natAbs Y)
    {s c : ℝ} (hs : s ∈ Set.Icc (1:ℝ) 2)
    (hc : c ≤ ‖mode F (dil (s/(rad q / rad Y))) m‖^2) :
    c * ‖a q‖^2 ≤ (2*Y:ℝ) * ‖mode F (dil (s*rad Y)) (m*q)‖^2 := by
  obtain ⟨hq',h₁,h₂,h₃⟩ := mem_filter.mp hq
  letI : Fact q.Prime := ⟨h₂⟩
  have hY : 0 < rad Y := by unfold rad; positivity
  have hQ := rad_pos q
  have hp := zero_lt_one.trans_le hs.1
  have h := mode_eigen hm ht he (prime_good _ h₃) h₀ h₁ (dil (s/(rad q/rad Y)))
  rw [tower_dil,dil_mul hQ (by positivity),show rad q*(s/(rad q/rad Y)) = s*rad Y by field_simp] at h
  have heq := congrArg (fun z : ℂ => ‖z‖^2) h
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQ,mul_pow,rad_sq] at heq
  rw [mul_comm c]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
    (heq.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_Ico.mp hq').2.le : (q:ℝ) ≤ 2*Y) (sq_nonneg _)))

lemma prime_bessel (ht : Tame F) (h₀ : m ≠ 0) (s : ℝ) :
    ∑ q ∈ Cluster N m.natAbs Y, ‖mode F (dil s) (m*q)‖^2 ≤
      ∫ x in (0:ℝ)..1, ‖horizontal F (dil s) x‖^2 := by
  let j (q : ℕ) : ℤ := m*q
  have h : Function.Injective j := by
    intro q r e
    exact_mod_cast (mul_left_cancel₀ h₀ e : (q:ℤ) = r)
  have he := mode_bessel ht (dil s) ((Cluster N m.natAbs Y).image j)
  rw [sum_image h.injOn] at he
  exact he

end MovingPlane.Hecke.Stage
end

/-! ### StageMoment -/

/-! The mean square at the infinite place gives the dyadic second moment at primes. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}
open scoped Real
open AddCircle

variable {Y : ℕ} {m : ℤ} {c ε C : ℝ}

lemma prime_net (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (h₀ : m ≠ 0) (hy : 0 < Y)
    (S : Finset ℝ) (hs : ∀ s ∈ S, s ∈ Set.Icc (1:ℝ) 2)
    (h : ∀ t ∈ Set.Icc (1:ℝ) 2, ∃ s ∈ S, c ≤ ‖mode F (dil (s/t)) m‖^2) :
    c * (∑ q ∈ Cluster N m.natAbs Y, ‖a q‖^2) ≤
      (2*Y:ℝ) * ∑ s ∈ S, (∫ x in (0:ℝ)..1, ‖horizontal F (dil (s*rad Y)) x‖^2) := by
  rw [mul_sum]
  apply le_trans (b:=∑ q ∈ Cluster N m.natAbs Y, (2*Y:ℝ) *
    ∑ s ∈ S, ‖mode F (dil (s*rad Y)) (m*q)‖^2)
  · refine sum_le_sum fun q hq => ?_
    obtain ⟨s,h₁,h₂⟩ := h _ (class_ratio hy (mem_filter.mp hq).1)
    exact (mode_at_prime hm ht he hy h₀ hq (hs s h₁) h₂).trans
      (mul_le_mul_of_nonneg_left (single_le_sum (f:=fun s => ‖mode F (dil (s*rad Y)) (m*q)‖^2)
        (fun _ _ => sq_nonneg _) h₁) (by positivity))
  rw [←mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun _ _ => prime_bessel ht h₀ _)) (by positivity)

lemma low_uniform (hy : 0 < Y) (he : 0 < ε) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 1 ≤ t → (∫ x in (0:ℝ)..1, ‖horizontal F (dil t) x‖^2) ≤ C * (t^2)^ε)
    {s : ℝ} (hs : s ∈ Set.Icc (1:ℝ) 2) :
    (∫ x in (0:ℝ)..1, ‖horizontal F (dil (s*rad Y)) x‖^2) ≤ C * 4^ε * (Y:ℝ)^ε := by
  have hY : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hr : 1 ≤ rad Y := by
    have : 0 ≤ rad Y := Real.sqrt_nonneg _
    nlinarith [rad_sq Y]
  refine (h _ (one_le_mul_of_one_le_of_one_le hs.1 hr)).trans ?_
  rw [mul_pow,rad_sq,mul_assoc,←Real.mul_rpow (by norm_num) (by positivity)]
  have h₂ : s^2 ≤ 4 := by nlinarith [hs.1,hs.2]
  gcongr

theorem second_moment (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hf : F 1 ≠ F halfPoint) (hl : Low F) : SecondMoment N a := by
  obtain ⟨m,h₀,h₁⟩ := nonzero_mode hm ht hf
  obtain ⟨S,c,hc,hS,h⟩ := frequency_net ht h₁
  refine ⟨m.natAbs,fun ε hε => ?_⟩
  obtain ⟨C,hC,H⟩ := hl ε hε
  refine ⟨2*S.card*C*4^ε/c,by positivity,fun Y hy => ?_⟩
  apply le_of_mul_le_mul_left _ hc
  calc
    _ ≤ _ := prime_net hm ht he h₀ hy S hS h
    _ ≤ (2*Y:ℝ) * ∑ _s ∈ S, C * 4^ε * (Y:ℝ)^ε :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => low_uniform hy hε hC H (hS s hs))
        (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      field_simp

end MovingPlane.Hecke.Stage
end
