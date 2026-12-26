import Conjectures.TriangleLogSaving.Br01.Z02Absorb
import Conjectures.TriangleLogSaving.Br01.Z09Lp
import Mathlib

section PartCoef
noncomputable section
namespace Osc
open Complex Finset
open scoped ComplexConjugate

def tune (u : ℝ) (n : ℕ) := if val2 n = 2 then u else 0
def spike (u : ℝ) (a : ℕ) := if a=2 then u else 0
def rho (d : ℝ) := cis d / (Real.sqrt 2:ℂ)
def mix (u d : ℝ) (a : ℕ) := rho d ^ a * cis (spike u a)
def coef (u d : ℝ) := (1 - rho d)⁻¹ + (cis u - 1) * rho d ^ 2

lemma rho_size (d : ℝ) : ‖rho d‖ = (Real.sqrt 2)⁻¹ := by
  rw [rho,norm_div,cis_norm,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),one_div]
lemma rho_ratio_le : (Real.sqrt 2)⁻¹ ≤ 3/4 := by
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [Real.le_sqrt_of_sq_le (x := (4/3:ℝ)) (y := 2) (by norm_num)]
lemma rho_le (d : ℝ) : ‖rho d‖ ≤ 3/4 := (rho_size d).trans_le rho_ratio_le
lemma rho_gap (d : ℝ) : 1/4 ≤ ‖1-rho d‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (rho d);rw [norm_one] at hh
  linarith [rho_le d]
lemma rho_ne (d : ℝ) : 1-rho d ≠ 0 := norm_pos_iff.mp (by linarith [rho_gap d])
lemma geom_le (d : ℝ) : ‖(1-rho d)⁻¹‖ ≤ 4 := by
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (rho_ne d))]
  linarith [rho_gap d]
lemma mix_size (u d : ℝ) (a : ℕ) : ‖mix u d a‖ = (Real.sqrt 2)⁻¹ ^ a := by
  rw [mix,norm_mul,cis_norm,mul_one,norm_pow,rho_size]
lemma coef_le (u d : ℝ) : ‖coef u d‖ ≤ 6 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow]
  have hh := norm_sub_le (cis u) 1
  rw [norm_one,cis_norm] at hh
  apply (add_le_add (geom_le d) (mul_le_mul hh (pow_le_one₀ (norm_nonneg _)
    (show ‖rho d‖ ≤ 1 by linarith [rho_le d]) (n := 2)) (sq_nonneg _) (by norm_num))).trans
  norm_num

lemma sum_depth (A : Finset ℕ) :
    (∑ a ∈ A, (a:ℝ) * (Real.sqrt 2)⁻¹ ^ a) ≤ 16 := by
  have hp : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have he := hasSum_coe_mul_geometric_of_norm_lt_one (r := (Real.sqrt 2)⁻¹)
    (by rw [Real.norm_eq_abs,abs_of_pos hp];linarith [rho_ratio_le])
  apply (he.summable.sum_le_tsum A (fun i hi => by positivity)).trans
  rw [he.tsum_eq,div_le_iff₀ (by have := rho_ratio_le;exact sq_pos_of_pos (by linarith))]
  nlinarith [rho_ratio_le,sq_nonneg ((Real.sqrt 2)⁻¹ - 3/4)]
end Osc
end
end PartCoef

section PartDepth
noncomputable section
namespace Osc
open Complex Finset

lemma power_range {K r : ℕ} (hr : 0 < r) (hk : r ≤ K) :
    ∃ n : ℕ, powers K r = range n ∧ K < r*2^n := by
  let n := (Nat.log 2 (K/r)).succ
  have hp : K/r ≠ 0 := (Nat.div_pos hk hr).ne'
  have he : powers K r = range n := by
    ext1 a
    rw [powers_mem hr,mem_range]
    exact (by rw [mul_comm r,Nat.le_div_iff_mul_le hr] :
      r*2^a ≤ K ↔ 2^a ≤ K/r).trans
      ((Nat.le_log_iff_pow_le Nat.one_lt_two hp).symm.trans Nat.lt_succ_iff.symm)
  refine ⟨n,he,lt_of_not_ge fun h => ?_⟩
  exact (notMem_range_self ((he ▸ (show n ∈ powers K r from (powers_mem hr).mpr h)) : n ∈ range n))

lemma mix_sum (u d : ℝ) {n : ℕ} (hn : 2 < n) :
    (∑ a ∈ range n, mix u d a) - coef u d = -rho d ^ n * (1 - rho d)⁻¹ := by
  have ha (a : ℕ) : mix u d a = rho d^a + if 2=a then (cis u-1)*rho d^2 else 0 := by
    by_cases he : a=2
    · rw [he]; simp [mix,spike];ring
    simp [mix,spike,he,Ne.symm he,cis_zero]
  simp only [ha,sum_add_distrib,sum_ite_eq,mem_range,hn,↓reduceIte,coef,add_sub_add_right_eq_sub]
  have hq : rho d ≠ 1 := (sub_ne_zero.mp (rho_ne d)).symm
  rw [geom_sum_eq hq,show rho d - 1 = -(1-rho d) by ring,div_neg,div_eq_mul_inv]
  ring

lemma mix_tail {r K : ℕ} (u d : ℝ) (hr : 0 < r) (hk : r*4 ≤ K) :
    ‖(∑ a ∈ powers K r, mix u d a) - coef u d‖ ≤ 4*(Real.sqrt (K/r:ℝ))⁻¹ := by
  obtain ⟨n,he,hn⟩ := power_range hr (by omega : r ≤ K)
  have ha : 2 < n := mem_range.mp (he ▸ (show 2 ∈ powers K r from (powers_mem hr).mpr hk))
  rw [he,mix_sum u d ha,norm_mul,norm_neg,norm_pow,rho_size,inv_pow,← sqrt_powers,mul_comm]
  have hp : (0:ℝ) < K/r := by have : 0 < K := by omega
                              positivity
  apply mul_le_mul (geom_le _) (inv_le_inv₀ (by positivity) (Real.sqrt_pos.mpr hp) |>.mpr (Real.sqrt_le_sqrt ?_)) (by positivity) (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast hn.le
end Osc
end
end PartDepth

section PartRadius
noncomputable section
namespace Osc
open Complex
variable {d e : ℝ}

lemma rho_low (d : ℝ) : 7/10 ≤ ‖rho d‖ := by
  rw [rho_size,← one_div,le_div_iff₀ (by positivity)]
  have hh := Real.sqrt_le_iff.mpr (by norm_num : (0:ℝ) ≤ 10/7 ∧ 2 ≤ (10/7:ℝ)^2)
  linarith

lemma rho_lip (d e : ℝ) : ‖rho d-rho e‖ ≤ |d-e| := by
  rw [rho,rho,← sub_div,norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (norm_nonneg _) (Real.le_sqrt_of_sq_le (by norm_num))).trans (cis_lip _ _)

lemma cis_lower {a : ℝ} (he : |a| ≤ 1/1000) : |a| ≤ 2*‖cis a-1‖ := by
  have hl := norm_sub_norm_le ((a:ℂ)*I) (cis a - 1)
  rw [norm_sub_rev ((a:ℂ)*I),norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] at hl
  have ht := cis_two a
  linarith only [hl,ht,mul_le_mul_of_nonneg_left he (abs_nonneg a),abs_nonneg a]

lemma cis_offset (d e : ℝ) : ‖cis (d-e)-1‖ = ‖cis d-cis e‖ := by
  have hh : (cis (d-e)-1)*cis e = cis d-cis e := by
    rw [sub_mul,← cis_add,sub_add_cancel,one_mul]
  conv => rhs; rw [← hh,norm_mul,cis_norm,mul_one]

lemma rho_back (he : |d-e| ≤ 1/1000) : |d-e| ≤ 4*‖rho d-rho e‖ := by
  apply (cis_lower he).trans
  rw [cis_offset,rho,rho,← sub_div,norm_div,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh := Real.sqrt_le_iff.mpr (by norm_num : (0:ℝ) ≤ 2 ∧ 2 ≤ (2:ℝ)^2)
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg (cis d-cis e))]

lemma coef_lip (u d e : ℝ) : ‖coef u d - coef u e‖ ≤ 20*|d-e| := by
  have he : coef u d - coef u e = (rho d-rho e) *
      ((1-rho d)⁻¹ * (1-rho e)⁻¹ + (cis u-1)*(rho d+rho e)) := by
    have hd := rho_ne d;have he := rho_ne e
    unfold coef
    field_simp
    ring
  rw [he,norm_mul,mul_comm]
  apply mul_le_mul _ (rho_lip d e) (norm_nonneg _) (by norm_num)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have hh := norm_sub_le (cis u) 1
  rw [norm_one,cis_norm] at hh
  have hx := (norm_add_le _ _).trans (add_le_add (rho_le d) (rho_le e))
  exact (add_le_add (mul_le_mul (geom_le d) (geom_le e) (norm_nonneg _) (by norm_num))
    (mul_le_mul hh hx (norm_nonneg _) (by norm_num))).trans (by norm_num)
end Osc
end
end PartRadius

section PartCubic
noncomputable section
namespace Osc
open Complex

def cubic (a : ℂ) := a^2*(1-a)
def quotient (a b : ℂ) := a+b-a^2-a*b-b^2

lemma cubic_diff (a b : ℂ) : cubic a-cubic b = (a-b)*quotient a b := by
  unfold cubic quotient;ring

lemma cubic_back {a b : ℂ} (ha : 7/10 ≤ ‖a‖) (ha' : ‖a‖ ≤ 3/4) (hb : ‖b‖ ≤ 3/4)
    (h : ‖a-b‖ ≤ 1/1000) : ‖a-b‖ ≤ 20*‖cubic a-cubic b‖ := by
  have ht : 1/10 ≤ ‖2-3*a‖ := by
    have hh := norm_sub_norm_le (3*a) 2
    rw [norm_sub_rev,norm_mul,show ‖(3:ℂ)‖=3 by norm_num,show ‖(2:ℂ)‖=2 by norm_num] at hh
    linarith
  have hk : ‖1-a-a-b‖ ≤ 4 := by
    have h₁ := norm_sub_le (1:ℂ) a
    rw [norm_one] at h₁
    linarith [norm_sub_le (1-a) a,norm_sub_le (1-a-a) b]
  have hh := norm_sub_norm_le (a*(2-3*a)) (quotient a b)
  rw [show a*(2-3*a)-quotient a b = (a-b)*(1-a-a-b) by unfold quotient;ring,norm_mul,norm_mul] at hh
  have he : 1/20 ≤ ‖quotient a b‖ := by
    linarith [mul_le_mul ha ht (by norm_num) (norm_nonneg _),
      mul_le_mul h hk (norm_nonneg _) (by norm_num)]
  rw [cubic_diff,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left he (norm_nonneg (a-b))]

lemma cubic_le (d : ℝ) : ‖cubic (rho d)‖ ≤ 2 := by
  rw [cubic,norm_mul,norm_pow]
  have hh := norm_sub_le (1:ℂ) (rho d)
  rw [norm_one] at hh
  exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (show ‖rho d‖ ≤ 1 by linarith [rho_le d]))
    hh (norm_nonneg _) (by norm_num)).trans (by linarith [rho_le d])

lemma cubic_coef (u d : ℝ) :
    coef u d * (1-rho d) = 1+(cis u - 1)*cubic (rho d) := by
  rw [coef,add_mul,inv_mul_cancel₀ (rho_ne d),mul_assoc,cubic]

lemma sublevel {u d e δ : ℝ} (he : |d-e| ≤ 1/1000)
    (hd : ‖coef u d‖ ≤ δ) (hf : ‖coef u e‖ ≤ δ) : |d-e| ≤ 640*δ := by
  have hw (d e : ℝ) (h : ‖coef u d‖ ≤ δ) :
      ‖coef u d*(1-rho d)*cubic (rho e)‖ ≤ 4*δ := by
    have hh := norm_sub_le (1:ℂ) (rho d)
    rw [norm_one] at hh
    rw [norm_mul,norm_mul]
    have hn := (norm_nonneg _).trans h
    exact (mul_le_mul (mul_le_mul h (show ‖1-rho d‖ ≤ 2 by linarith [rho_le d])
      (norm_nonneg _) hn) (cubic_le e) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hh := (norm_sub_le _ _).trans (add_le_add (hw e d hf) (hw d e hd))
  rw [cubic_coef,cubic_coef] at hh
  have hq : ‖cubic (rho d)-cubic (rho e)‖ ≤ 4*δ + 4*δ := by
    convert hh using 2
    ring
  linarith only [rho_back he,cubic_back (rho_low d) (rho_le d) (rho_le e) ((rho_lip d e).trans he), hq]
end Osc
end
end PartCubic

section PartBell
noncomputable section
namespace Osc
open Filter Topology Real

def bell (x : ℝ) := if |x| < 1 then cos (π*x/2)^2 else 0
def trim (x : ℝ) := max (-1) (min 1 x)
def edge (x : ℝ) := -(π/2)*sin (π*trim x)

lemma trim_lip (x y : ℝ) : |trim x - trim y| ≤ |x-y| := by
  unfold trim
  have he : -(x-y) ≤ |x-y| := neg_le_abs _
  have hm := le_abs_self (x-y)
  apply abs_le.mpr
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (x-y)]

lemma trim_eq {x : ℝ} (hx : |x| ≤ 1) : trim x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  rw [trim,min_eq_right h₂,max_eq_right h₁]

lemma bell_raw {x : ℝ} (hx : |x| ≤ 1) : bell x = cos (π*x/2)^2 := by
  rcases hx.eq_or_lt with h|h
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl|rfl <;>
      norm_num [bell,neg_div,Real.cos_pi_div_two]
  exact ite_eq_left h

lemma trim_sat {x : ℝ} (hx : 1 ≤ |x|) : trim x = -1 ∨ trim x = 1 := by
  obtain hx|hx := le_abs.mp hx
  · exact Or.inr (by rw [trim,min_eq_left hx,max_eq_right (by norm_num)])
  exact Or.inl (max_eq_left ((min_le_right _ _).trans (by linarith)))

lemma bell_trim (x : ℝ) : bell x = cos (π*trim x/2)^2 := by
  rcases le_total |x| 1 with h|h
  · rw [trim_eq h,bell_raw h]
  rw [bell, ite_eq_right (not_lt.mpr h)]
  rcases trim_sat h with h|h <;> norm_num [h,neg_div,Real.cos_pi_div_two]

lemma edge_zero {x : ℝ} (hx : 1 ≤ |x|) : edge x = 0 := by
  rcases trim_sat hx with h|h <;> simp [edge,h]

lemma raw_der (x : ℝ) :
    HasDerivAt (fun y => cos (π*y/2)^2) (-(π/2)*sin (π*x)) x := by
  have hd := ((((hasDerivAt_id' x).const_mul π).div_const 2).cos).pow 2
  refine hd.congr_deriv ?_
  rw [show sin (π*x) = 2*sin (π*x/2)*cos (π*x/2) by
    rw [← sin_two_mul,show 2*(π*x/2)=π*x by ring]]
  norm_num
  ring

lemma bell_der (x : ℝ) : HasDerivAt bell (edge x) x := by
  rcases lt_trichotomy |x| 1 with h|h|h
  · rw [edge,trim_eq h.le]
    apply (raw_der x).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact ite_eq_left hy
  · have hr := raw_der x
    have h₀ : bell x = 0 := ite_eq_right (not_lt.mpr h.ge)
    have hs : -(π/2)*sin (π*x) = 0 := by
      simpa [edge,trim_eq h.le] using edge_zero h.ge
    rw [hs,hasDerivAt_iff_isLittleO] at hr
    rw [edge_zero h.ge,hasDerivAt_iff_isLittleO]
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    filter_upwards [hr.def hε] with y hy
    by_cases he : |y| < 1
    · simpa only [← bell_raw h.le, ← bell_raw he.le] using hy
    have h₁ : bell y = 0 := ite_eq_right he
    simp only [h₀,h₁,smul_zero,sub_zero,norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)
  rw [edge_zero h.le]
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact ite_eq_right (not_lt.mpr (le_of_lt hy))

lemma bell_smooth : ContDiff ℝ 1 bell := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (bell_der x).differentiableAt, ?_⟩
  rw [show deriv bell = edge from funext fun x => (bell_der x).deriv]
  unfold edge trim
  fun_prop
end Osc
end
end PartBell
