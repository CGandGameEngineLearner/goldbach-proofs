import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage08
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Analysis.Calculus.ParametricIntegral

section ArchiveRadialCovariance
section PartCenterFlat

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

theorem primitive_flat (hs : s ≤ 1/2) : primitive s = primitive 0 := by
  have he : (∫ t in (0:ℝ)..s, Radial.rate t) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_) (by simp)
    intro t ht
    have hu := ht.2.trans (max_le (by norm_num) hs)
    rw [Radial.rate,cutoff_zero hu,zero_div]
  unfold primitive
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (rate_smooth.continuous.intervalIntegrable _ (0:ℝ))
    (rate_smooth.continuous.intervalIntegrable _ _),he,add_zero]

theorem primitive_mono : Monotone primitive := by
  refine monotone_of_deriv_nonneg (primitive_smooth.differentiable (by simp)) ?_
  intro t
  rw [(primitive_der t).deriv,Radial.rate]
  by_cases h : t ≤ 1/2
  · rw [cutoff_zero h,zero_div]
  · exact div_nonneg (Real.smoothTransition.nonneg _) (by linarith)

theorem highest (r : ℝ) (z : ℂ) : Radial.profile r z ≤ Radial.profile r 0 := by
  have h := primitive_mono (div_nonneg (sq_nonneg ‖z‖) (sq_nonneg r))
  simp only [Radial.profile,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div]
  exact div_le_div_of_nonneg_right (neg_le_neg (add_le_add_left h _))
    (mul_pos (by norm_num) mass_pos).le

theorem flat (hr : 0 < r) (hz : ‖z‖^2 ≤ r^2/2) :
    Radial.profile r z = Radial.profile r 0 := by
  have he : ‖z‖^2 / r^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  simp [Radial.profile,primitive_flat he]

theorem empty_core (hr : 0 < r) (hz : scaled density x r z ≠ 0) :
    r^2 / 2 ≤ ‖z-x‖^2 := by
  by_contra! h
  have ht : ‖z-x‖^2 / r^2 < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have he : cutoff =ᶠ[𝓝 (‖z-x‖^2 / r^2)] fun _ => 0 := by
    filter_upwards [gt_mem_nhds ht] with u hu
    exact cutoff_zero (le_of_lt hu)
  exact hz (by rw [scaled_eq hr,((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq he).deriv,
    zero_div,zero_div])

def walkStep := Real.log 2 / (2*Radial.mass)
def offsetAt (c : Bool) := -Real.log (factor c ^ 2) / (4*Radial.mass)

theorem walkStep_pos : 0 < walkStep := div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) mass_pos)
theorem offsetAt_zero : offsetAt false = 0 := by simp [offsetAt,factor]
theorem offsetAt_pos : 0 < offsetAt true := by
  have he : Real.log (factor true ^ 2) < 0 := Real.log_neg (by norm_num [factor])
    (by norm_num [factor])
  exact div_pos (neg_pos.mpr he) (mul_pos (by norm_num) mass_pos)

theorem profile_center (N j : ℕ) (c : Bool) :
    Radial.profile (width N (j,c)) 0 - Radial.profile (stepSize N) 0 =
      walkStep * j + offsetAt c := by
  have hp := factor_pos c
  have hj := step_pos j
  have hn := step_pos N
  simp only [Radial.profile,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div,width,walkStep,offsetAt,mul_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  have he : Real.log (stepSize j ^ 2) = -2 * j * Real.log 2 := by
    rw [Real.log_pow,stepSize,Real.log_pow,one_div,Real.log_inv]
    push_cast
    ring
  rw [he]
  ring

end Center
end PeresOne.Lattice
end
end PartCenterFlat

section PartCenterRows

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

theorem symmetric {F U : Profile B} (hf : Interior b a F) (hu : Interior b a U) :
    Sine.green ((b:ℝ)+1) F.mean U.mean = Sine.green ((b:ℝ)+1) U.mean F.mean := by
  obtain ⟨r,hr,h₁,h₂⟩ :=
    (eventually_mem_nhdsWithin.and (hf.small.and hu.small)).exists
  have he (n : ℕ) : Sine.probe F b n U.mean = Sine.probe U b n F.mean :=
    congrArg (fun z : ℝ => z/(4+(gap n)^4))
      ((graph (size b n) (gap n)).reciprocity (safe _ (gap_pos n))
        (F.weights_nn _) (U.weights_nn _))
  apply tendsto_nhds_unique (Sine.probe_limit h₁ h₂ hr)
  exact (Sine.probe_limit h₂ h₁ hr).congr' (Eventually.of_forall fun n => (he n).symm)

def gram (b N : ℕ) (i p : Tag) (x y : ℂ) :=
  Sine.green ((b:ℝ)+1) (scaled density x (width N i)) (scaled density y (width N p))

theorem gram_eq (h : Kernel density B) (b N : ℕ) (i p : Tag) (x y : ℂ) :
    gram b N i p x y = Sine.green ((b:ℝ)+1) (single h N i x).mean (single h N p y).mean := by
  rw [single_mean,single_mean]
  rfl

theorem gram_comm (g : Geometry 4 b N 1) (i p : Tag) (x y : Domain 4) :
    gram b N i p x.val y.val = gram b N p i y.val x.val := by
  obtain ⟨_,h⟩ := density_kernel
  rw [gram_eq h,gram_eq h]
  exact symmetric (single_int g h _ _) (single_int g h _ _)

def pot (r : ℝ) (x z : ℂ) := Radial.profile r (z-x)
def gapPot (r s : ℝ) (x z : ℂ) := pot r x z - pot s x z

theorem pot_c (r : ℝ) (x : ℂ) : ContDiff ℝ 2 (pot r x) :=
  ((profile_smooth r).of_le (by simp)).comp (contDiff_id.sub contDiff_const)

theorem pot_eq (hr : 0 < r) (x z : ℂ) :
    -lap (pot r x) z = scaled density x r z := by
  simpa only [deriv_id,norm_one,one_pow,one_mul,id_eq] using!
    pullback_lap (F := id) differentiable_id hr x z

theorem gap_zero (hr : 0 < r) (hs : 0 < s) (h₁ : r ≤ ‖z-x‖) (h₂ : s ≤ ‖z-x‖) :
    gapPot r s x z = 0 := by
  rw [gapPot,pot,pot,outside hr h₁,outside hs h₂,sub_self]

theorem solved (g : Geometry 4 b N 1) (h : Kernel density B) (i p : Tag) (x : Domain 4) :
    Solves b (gapPot (width N i) (width N p) x.val)
      (single h N i x.val).mean (single h N p x.val).mean := by
  rw [single_mean,single_mean]
  refine ⟨(pot_c _ _).sub (pot_c _ _),fun z hz => ?_,fun z => ?_⟩
  · have hx := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add x.property.1 x.property.2)
    have hm := g.margin
    norm_num at hm hx
    by_contra! hgt
    have hu := norm_sub_norm_le z x.val
    exact hz (gap_zero (width_pos _ _) (width_pos _ _)
      (by linarith only [hu,hgt,hx,hm,width_le N i,step_small g])
      (by linarith only [hu,hgt,hx,hm,width_le N p,step_small g]))
  · unfold gapPot
    rw [←pot_eq (width_pos _ _),←pot_eq (width_pos _ _),
      lap_sub (pot_c _ _) (pot_c _ _)]
    ring

theorem gram_gap (g : Geometry 4 b N 1) (i p t : Tag) (x y : Domain 4) :
    gram b N i t x.val y.val - gram b N p t x.val y.val =
      ∫ z, gapPot (width N i) (width N p) x.val z * scaled density y.val (width N t) z := by
  obtain ⟨_,h⟩ := density_kernel
  rw [gram_eq h,gram_eq h,(solved g h i p x).interior_response
     (single_int g h _ _) (single_int g h _ _) (single_int g h _ _),single_mean]

end Center
end PeresOne.Lattice
end
end PartCenterRows

section PartCenterOff

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

def start : Tag := (0,false)
def one : Tag := (1,false)

theorem start_size (N : ℕ) : width N start = stepSize N := by
  simp [width,start,stepSize,factor]

theorem smaller (N : ℕ) {i t : Tag} (h : i.1 < t.1) :
    width N t ^ 2 ≤ width N i ^ 2 / 2 := by
  let R := stepSize i.1 * stepSize N
  have hp : 0 < R := mul_pos (step_pos _) (step_pos _)
  have he : stepSize t.1 ≤ stepSize i.1 / 2 :=
    (step_anti (show i.1+1 ≤ t.1 from h)).trans_eq (by unfold stepSize; rw [pow_succ]; ring)
  have hl : R * (3/4) ≤ width N i := by
    rw [width,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (factor_range _).1 hp.le
  have hu : width N t ≤ R/2 := by
    rw [width,←mul_assoc]
    refine (mul_le_of_le_one_right (mul_pos (step_pos _) (step_pos _)).le
      (factor_range _).2).trans ?_
    exact (mul_le_mul_of_nonneg_right he (step_pos _).le).trans_eq (by unfold R; ring)
  nlinarith only [pow_le_pow_left₀ (width_pos N t).le hu 2,
    pow_le_pow_left₀ (by positivity) hl 2,sq_nonneg R]

theorem reference_const (g : Geometry 4 b N 1) (x : Domain 4) {t : Tag} (ht : 0 < t.1) :
    gram b N start t x.val x.val = gram b N start one x.val x.val := by
  rw [gram_comm g start t,gram_comm g start one]
  apply sub_eq_zero.mp
  rw [gram_gap g]
  have he (z : ℂ) : gapPot (width N t) (width N one) x.val z *
      scaled density x.val (width N start) z = 0 := by
    by_cases hz : scaled density x.val (width N start) z = 0
    · exact mul_eq_zero_of_right _ hz
    have hu := empty_core (width_pos _ _) hz
    have hv (r : Tag) (hr : 0 < r.1) : width N r ≤ ‖z-x.val‖ := by
      have hh := (smaller N (i := start) (t := r) hr).trans hu
      exact le_of_sq_le_sq hh (norm_nonneg _)
    exact mul_eq_zero_of_left (gap_zero (width_pos _ _) (width_pos _ _) (hv t ht)
      (hv one (by decide))) _
  simp only [he,integral_zero]

def intercept (b N : ℕ) (x : ℂ) := gram b N start one x x

theorem in_disk {i t : Tag} (h : i.1 < t.1) (hz : scaled density x (width N t) z ≠ 0) :
    pot (width N i) x z = Radial.profile (width N i) 0 := by
  obtain ⟨_,hk⟩ := density_kernel
  have he := hk.scaled_support _ (width_pos _ _) _ hz
  rw [dist_comm,dist_eq_norm] at he
  exact flat (width_pos _ _) ((pow_le_pow_left₀ (norm_nonneg _) he 2).trans (smaller N h))

theorem off (g : Geometry 4 b N 1) (x : Domain 4) {i t : Tag} (h : i.1 < t.1) :
    gram b N i t x.val x.val = intercept b N x.val + walkStep * i.1 + offsetAt i.2 := by
  obtain ⟨_,hk⟩ := density_kernel
  have ht := Nat.zero_lt_of_lt h
  have hd := gram_gap g i start t x x
  rw [reference_const g x ht] at hd
  have he (z : ℂ) : gapPot (width N i) (width N start) x.val z *
      scaled density x.val (width N t) z =
      (walkStep * i.1 + offsetAt i.2) * scaled density x.val (width N t) z := by
    by_cases hz : scaled density x.val (width N t) z = 0
    · simp [hz]
    rw [gapPot,in_disk h hz,in_disk (i := start) ht hz,start_size,profile_center]
  simp only [he,integral_const_mul,hk.scaled_mass _ (width_pos _ _),mul_one] at hd
  unfold intercept
  linarith only [hd]

end Center
end PeresOne.Lattice
end
end PartCenterOff

section PartCenterDiag

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

def errorKernel (r s : ℝ) (x z : ℂ) :=
  (pot r x z - Radial.profile r 0) * scaled density x s z

def deficit (N : ℕ) (c d : Bool) :=
  ∫ z, errorKernel (width N (0,c)) (width N (0,d)) 0 z

theorem deficit_le (N : ℕ) (c d : Bool) : deficit N c d ≤ 0 := by
  obtain ⟨_,hk⟩ := density_kernel
  apply integral_nonpos
  intro z
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (highest _ _))
    (div_nonneg (hk.nn _) (sq_nonneg _))

theorem error_at (N j : ℕ) (c d : Bool) (x z : ℂ) :
    errorKernel (width N (j,c)) (width N (j,d)) x (place j x z) =
    errorKernel (width N (0,c)) (width N (0,d)) 0 z / stepSize j ^ 2 := by
  have hw (a : Bool) : width N (j,a) = stepSize j * width N (0,a) := by
    simp [width,stepSize]
  have hs : scaled density x (stepSize j * width N (0,d)) (place j x z) =
      scaled density 0 (width N (0,d)) z / stepSize j ^ 2 := by
    simpa only [show place j x 0 = x by simp [place]] using
      scaled_at density j x 0 z (width N (0,d))
  have hz : Radial.profile (stepSize j * width N (0,c)) 0 =
      Radial.profile (width N (0,c)) 0 - charge j := by
    simpa only [smul_zero] using profile_at j (width_pos N (0,c)) 0
  rw [errorKernel,errorKernel,hw,hw,hs,pot,pot,sub_zero,
    show place j x z - x = stepSize j • z by simp [place],
    profile_at j (width_pos N (0,c)),hz,sub_sub_sub_cancel_right,mul_div_assoc]

theorem error_integrable (hr : 0 < s) (x : ℂ) (r : ℝ) :
    Integrable (errorKernel r s x) := by
  obtain ⟨_,h⟩ := density_kernel
  have hc : Continuous (scaled density x s) :=
    (h.cont.comp (by fun_prop)).div_const _
  have ht : HasCompactSupport (scaled density x s) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x s) fun z hz =>
      Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le (h.scaled_support _ hr _ hz))
  exact (((pot_c r x).continuous.sub continuous_const).mul hc).integrable_of_hasCompactSupport
    (ht.mul_left)

theorem diag (g : Geometry 4 b N 1) (x : Domain 4) (hj : 0 < j) (c d : Bool) :
    gram b N (j,c) (j,d) x.val x.val =
      intercept b N x.val + walkStep * j + offsetAt c + deficit N c d := by
  obtain ⟨_,hk⟩ := density_kernel
  have hd := gram_gap g (j,c) start (j,d) x x
  rw [reference_const g x hj] at hd
  let f := scaled density x.val (width N (j,d))
  let v := errorKernel (width N (j,c)) (width N (j,d)) x.val
  let A := walkStep * j + offsetAt c
  have he (z : ℂ) : gapPot (width N (j,c)) (width N start) x.val z * f z =
      v z + A * f z := by
    by_cases hz : f z = 0
    · simp [v,errorKernel,hz]
      exact Or.inr hz
    dsimp only [v,A]
    rw [gapPot,in_disk (i := start) (t := (j,d)) hj hz,start_size,
      ←profile_center N j c,errorKernel]
    unfold f
    ring
  have hf : Integrable f := by
    by_contra ht
    exact zero_ne_one ((integral_undef ht).symm.trans (hk.scaled_mass _ (width_pos _ _)))
  have hv : Integrable v := error_integrable (width_pos _ _) _ _
  have ha : (∫ z, v z) = deficit N c d := change_area j x.val (error_at N j c d x.val)
  change _ - intercept b N x.val = ∫ z, gapPot _ _ _ z * f z at hd
  simp only [he,integral_add hv (hf.const_mul A),integral_const_mul,ha] at hd
  have hmass : (∫ z, f z) = 1 := hk.scaled_mass _ (width_pos _ _)
  rw [hmass,mul_one] at hd
  unfold A at hd
  linarith only [hd]

end Center
end PeresOne.Lattice
end
end PartCenterDiag
end ArchiveRadialCovariance

section ArchiveRadialBalance
section PartCenterStrict

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

theorem gram_psd {J : Type} [Fintype J] (g : Geometry 4 b N 1)
    (x : Domain 4) (e : J → Tag) (v : J → ℝ) :
    0 ≤ quadratic (fun i j => gram b N (e i) (e j) x.val x.val) v := by
  obtain ⟨_,h⟩ := density_kernel
  obtain ⟨ν,hν,_⟩ := joint_exists h.positive zero_lt_one (tests_interior g h)
  let a (i : J) : Total N := Sum.inr (e i,x)
  obtain ⟨hn,_⟩ := hν.apply a (v,0)
  have he : greenMatrix b (testsAt h g.start ∘ a) =
      fun i j => gram b N (e i) (e j) x.val x.val := by
    funext i j
    rw [gram_eq h]
    rfl
  rw [he] at hn
  simpa only [twinQuad,quadratic,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,add_zero] using hn

def leading (N : ℕ) :=
  deficit N true true - deficit N true false - deficit N false true + deficit N false false

def three : Fin 3 → Tag := ![(1,true),(1,false),(2,false)]

theorem three_test (g : Geometry 4 b N 1) (x : Domain 4) (t : ℝ) :
    0 ≤ leading N * t^2 + 2 * t * offsetAt true + gram b N (2,false) (2,false) x.val x.val := by
  have he := gram_psd g x three ![t,-t,1]
  have hw (c : Bool) := off g x (i := (1,c)) (t := (2,false)) (by norm_num)
  have hd (c d : Bool) := diag g x (show 0 < 1 by decide) c d
  have hr (c : Bool) := gram_comm g (2,false) (1,c) x x
  simp only [quadratic,Fin.sum_univ_succ,three,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.sum_empty,Finset.univ_eq_empty,add_zero] at he
  simp only [hd,hr,hw,offsetAt_zero] at he
  unfold leading
  linarith only [he]

theorem leading_pos (g : Geometry 4 b N 1) : 0 < leading N := by
  let x := clip 4 0
  let V := gram b N (2,false) (2,false) x.val x.val
  let t := -(V+1)/(2*offsetAt true)
  have he : 2*t*offsetAt true = -(V+1) := by
    have hp := offsetAt_pos
    unfold t
    field_simp
  have ht := three_test g x t
  change 0 ≤ leading N * t ^ 2 + 2 * t * offsetAt true + V at ht
  by_contra! h
  linarith only [ht,he,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)]

end Center
end PeresOne.Lattice
end
end PartCenterStrict

section PartCenterBalance

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

def weights (u : ℝ) (c : Bool) : ℝ := if c then u else 1-u
def deviation (N : ℕ) (u : ℝ) := quadratic (deficit N) (weights u)

theorem root_exists (g : Geometry 4 b N 1) : ∃ u : ℝ, deviation N u = 0 := by
  let f := deviation N
  have hc : Continuous f := by
    change Continuous (fun t => deviation N t)
    simp only [deviation,quadratic,Fintype.sum_bool,weights,ite_true,Bool.false_eq_true,ite_false]
    fun_prop
  have he : f 0 ≤ 0 := by
    simpa [f,deviation,quadratic,weights] using deficit_le N false false
  let q := leading N
  have hq : 0 < q := leading_pos g
  let t := 1 - f 0 / q
  have ht : 1 ≤ t := by unfold t; linarith only [div_nonpos_of_nonpos_of_nonneg he hq.le]
  have ht' : 0 < q*t^2+f 0 := by
    have hu : q*t = q-f 0 := by unfold t; field_simp
    nlinarith only [hu,hq,mul_le_mul_of_nonneg_left (show t ≤ t^2 by nlinarith only [ht]) hq.le]
  have hs : f t + f (-t) = 2*(q*t^2+f 0) := by
    simp only [f,q,leading,deviation,quadratic,Fintype.sum_bool,weights,ite_true,
      Bool.false_eq_true,ite_false]
    ring
  obtain ⟨v,hv⟩ : ∃ v, 0 ≤ f v := by
    by_cases h : 0 ≤ f t
    · exact ⟨t,h⟩
    · exact ⟨-t,by linarith only [ht',hs,h]⟩
  exact intermediate_value_univ 0 v hc ⟨he,hv⟩

def adjusted (b N : ℕ) (u : ℝ) (j k : ℕ) (x : ℂ) :=
  ∑ c, ∑ d, weights u c * weights u d * gram b N (j,c) (k,d) x x

theorem adjusted_cov (g : Geometry 4 b N 1) {u : ℝ} (hu : deviation N u = 0)
    (x : Domain 4) (hj : 0 < j) (hk : j ≤ k) :
    adjusted b N u j k x.val = (intercept b N x.val + u * offsetAt true) + walkStep * j := by
  rcases hk.eq_or_lt with rfl | h
  · have hh (c d : Bool) := diag g x hj c d
    unfold adjusted
    simp only [deviation,quadratic,Fintype.sum_bool,weights,ite_true,Bool.false_eq_true,
      ite_false,hh,offsetAt_zero] at hu ⊢
    linarith only [hu]
  · have hh (c d : Bool) := off g x (i := (j,c)) (t := (k,d)) h
    simp only [adjusted,Fintype.sum_bool,weights,ite_true,Bool.false_eq_true,ite_false,
      hh,offsetAt_zero]
    ring

end Center
end PeresOne.Lattice
end
end PartCenterBalance
end ArchiveRadialBalance

section ArchiveCenterProcess
section PartCenterJoint

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

structure Realizes (μ : Measure Ω) [IsProbabilityMeasure μ] (b : ℕ) (F : I → Profile B)
    (X : Ω → Sample I) : Prop where
  meas : Measurable X
  joint : Joint b F (ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω) X)

def pick (X : Ω → Sample I) (i : I) (c : Bool) (u : Ω) := Window.select c (X u i)

omit [IsProbabilityMeasure μ] in
theorem pick_meas (hm : Measurable X) (i : I) (c : Bool) : Measurable (pick X i c) := by
  unfold pick Window.select
  split <;> fun_prop

variable (hj : Realizes μ b F X)

include hj in
theorem sum_law [Fintype J] (e : J → I) (c : J → Bool) (v : J → ℝ) :
    ∃ r : ℝ≥0, (r:ℝ) = twinQuad (greenMatrix b (F ∘ e)) (Shift.divide c v) ∧
      μ.map (fun u => ∑ i, pick X (e i) (c i) u * v i) = gaussianReal 0 r := by
  obtain ⟨hp,he⟩ := hj.joint.apply e (Shift.divide c v)
  change ((μ.map X).map (ScaleProcess.eval e)).map (projection (Shift.divide c v)) = _ at he
  rw [Measure.map_map (eval_meas _) hj.meas,
    Measure.map_map (projection_continuous _).measurable ((eval_meas _).comp hj.meas)] at he
  refine ⟨⟨_,hp⟩,rfl,?_⟩
  refine Eq.trans (congrArg (fun f => μ.map f) ?_) he
  ext u
  simp only [Function.comp_apply,projection,pair,ScaleProcess.eval,Shift.divide,
    ←sum_add_distrib,pick,Window.select]
  refine sum_congr rfl fun i _ => ?_
  cases c i <;> simp

include hj in
theorem finite_pick [Fintype J] (e : J → I) (c : J → Bool) :
    HasGaussianLaw (fun u i => pick X (e i) (c i) u) μ := by
  have hm := measurable_pi_iff.mpr fun i => pick_meas hj.meas (e i) (c i)
  refine ⟨hm.aemeasurable,isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  obtain ⟨v,hv⟩ := Shift.linear_form L
  obtain ⟨r,_,hr⟩ := sum_law hj e c v
  refine ⟨0,r,?_⟩
  rw [Measure.map_map L.continuous.measurable hm]
  simpa only [Function.comp_def,hv] using! hr

include hj in
theorem atom_process : IsGaussianProcess (fun p : I × Bool => pick X p.1 p.2) μ := by
  constructor
  intro s
  exact finite_pick hj (fun i : s => i.val.1) fun i => i.val.2

include hj in
theorem pick_centered (i : I) (c : Bool) : (∫ u, pick X i c u ∂μ) = 0 := by
  obtain ⟨r,_,he⟩ := sum_law hj (fun _ : Unit => i) (fun _ => c) 1
  simp only [Pi.one_apply,mul_one,Fintype.sum_unique] at he
  have ht := integral_map (μ := μ) (pick_meas hj.meas i c).aemeasurable
    (f := id) measurable_id.aestronglyMeasurable
  rw [he] at ht
  exact ht.symm.trans integral_id_gaussianReal

include hj in
theorem sum_variance [Fintype J] (e : J → I) (c : J → Bool) (v : J → ℝ) :
    Var[fun u => ∑ i, pick X (e i) (c i) u * v i; μ] =
      twinQuad (greenMatrix b (F ∘ e)) (Shift.divide c v) := by
  obtain ⟨r,hr,he⟩ := sum_law hj e c v
  have hm : Measurable (fun u => ∑ i, pick X (e i) (c i) u * v i) :=
    Finset.measurable_fun_sum _ fun i _ => (pick_meas hj.meas _ _).mul measurable_const
  have hu := variance_map (X := id) measurable_id.aemeasurable (hm.aemeasurable (μ := μ))
  rw [he,variance_id_gaussianReal,hr] at hu
  exact hu.symm

end Center
end PeresOne.Lattice
end
end PartCenterJoint

section PartCenterAtom

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

theorem atom_cov_two (hj : Realizes μ b F X) (e : Bool → I) (c : Bool → Bool)
    (hs : greenMatrix b F (e true) (e false) = greenMatrix b F (e false) (e true)) :
    cov[pick X (e true) (c true),pick X (e false) (c false); μ] =
      if c true = c false then greenMatrix b F (e true) (e false) else 0 := by
  have hp := sum_variance hj e c 1
  have hm := sum_variance hj e c Shift.flipWeight
  have hg (i : Bool) : MemLp (pick X (e i) (c i)) 2 μ :=
    ((atom_process hj).hasGaussianLaw_eval (e i,c i)).memLp_two
  simp only [Fintype.sum_bool,Pi.one_apply,Shift.flipWeight,ite_true,Bool.false_eq_true,
    ite_false,mul_one,mul_neg_one,←sub_eq_add_neg] at hp hm
  rw [variance_fun_add (hg _) (hg _)] at hp
  rw [variance_fun_sub (hg _) (hg _)] at hm
  have he : greenMatrix b (F ∘ e) = fun i j => greenMatrix b F (e i) (e j) := rfl
  rw [he] at hp hm
  cases h₁ : c true <;> cases h₂ : c false <;>
    simp [twinQuad,quadratic,Shift.divide,h₁,h₂,Shift.flipWeight] at hp hm ⊢ <;>
    linarith only [hs,hp,hm]

theorem atom_cov (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i)) (i j : I)
    (c d : Bool) :
    cov[pick X i c,pick X j d; μ] = if c = d then greenMatrix b F i j else 0 :=
  atom_cov_two hj (fun t => if t then i else j) (fun t => if t then c else d)
    (symmetric (hi i) (hi j))

theorem all_law {P : ProbabilityMeasure (World N)} {h : Kernel φ B} {hN : 0 < N}
    (hj : Full b h hN P) : Realizes (P : Measure (World N)) b (testsAt h hN) allRead :=
  ⟨all_meas,hj⟩

theorem Realizes.pull {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hj : Realizes μ b F X) {f : Ξ → Ω} (hf : Measurable f) (he : ν.map f = μ) :
    Realizes ν b F (X ∘ f) := by
  refine ⟨hj.meas.comp hf,?_⟩
  let W := (⟨ν,inferInstance⟩ : ProbabilityMeasure Ξ)
  let V := (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω)
  have ht : ProbabilityMeasure.map W (X ∘ f) = ProbabilityMeasure.map V X := by
    apply Subtype.ext
    change ν.map (X ∘ f) = μ.map X
    rw [←Measure.map_map hj.meas hf,he]
  rw [ht]
  exact hj.joint

omit [IsProbabilityMeasure μ] in
theorem gaussian_combination [Fintype J] {Z : I → Ω → ℝ} (hz : IsGaussianProcess Z μ)
    (e : R → J → I) (v : R → J → ℝ) :
    IsGaussianProcess (fun r u => ∑ i, v r i * Z (e r i) u) μ := by
  classical
  apply hz.of_isGaussianProcess
  intro r
  let s := univ.image (e r)
  let p (i : J) : s := ⟨e r i,mem_image_of_mem _ (mem_univ _)⟩
  let L : (s → ℝ) →L[ℝ] ℝ := ∑ i, (v r i) • ContinuousLinearMap.proj (p i)
  refine ⟨s,L,fun u => ?_⟩
  simp only [L,sum_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  rfl

end Center
end PeresOne.Lattice
end
end PartCenterAtom

section PartCenterLinear

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

variable [Fintype J] [Fintype R]

def linear (X : Ω → Sample I) (e : J → I) (v : J → ℝ) (c : Bool) (u : Ω) :=
  ∑ i, v i * pick X (e i) c u

theorem linear_meas (hm : Measurable X) (e : J → I) (v : J → ℝ) (c : Bool) :
    Measurable (linear X e v c) :=
  measurable_fun_sum _ fun _ _ => measurable_const.mul (pick_meas hm _ c)

theorem linear_process {S : Type} (hj : Realizes μ b F X) (e : S → J → I)
    (v : S → J → ℝ) (c : S → Bool) :
    IsGaussianProcess (fun s => linear X (e s) (v s) (c s)) μ :=
  gaussian_combination (atom_process hj) (fun s i => (e s i,c s)) v

theorem pick_lp (hj : Realizes μ b F X) (i : I) (c : Bool) :
    MemLp (pick X i c) 2 μ :=
  ((atom_process hj).hasGaussianLaw_eval (i,c)).memLp_two

theorem linear_mean (hj : Realizes μ b F X) (e : J → I) (v : J → ℝ) (c : Bool) :
    (∫ u, linear X e v c u ∂μ) = 0 := by
  unfold linear
  rw [integral_finsetSum _ (fun i _ =>
    ((pick_lp hj (e i) c).const_mul (v i)).integrable (by norm_num))]
  simp only [integral_const_mul,pick_centered hj,mul_zero,sum_const_zero]

theorem linear_cov (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i))
    (e : J → I) (v : J → ℝ) (f : R → I) (w : R → ℝ) (c d : Bool) :
    cov[linear X e v c,linear X f w d; μ] =
      if c = d then ∑ i, ∑ j, v i * w j * greenMatrix b F (e i) (f j) else 0 := by
  have he (k : Type) [Fintype k] (e : k → I) (v : k → ℝ) (c : Bool) :
      linear X e v c = ∑ i, fun u => v i * pick X (e i) c u := by
    ext u
    simp [linear,Finset.sum_apply]
  rw [he J,he R,covariance_sum_sum (fun i => (pick_lp hj _ _).const_mul _)
    (fun j => (pick_lp hj _ _).const_mul _)]
  by_cases h : c = d
  · simp only [covariance_const_mul_left,covariance_const_mul_right,atom_cov hj hi,h,
      ite_true,mul_assoc,mul_left_comm]
  · simp [covariance_const_mul_left,covariance_const_mul_right,atom_cov hj hi,h]

end Center
end PeresOne.Lattice
end
end PartCenterLinear

section PartCenterValue

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

def whereAt (x : Domain 4) (j : ℕ) (d : Bool) : Total N := Sum.inr ((j,d),x)

def observe (Z : Ω → Sample (Total N)) (u : ℝ) (c : Bool) (x : Domain 4) (j : ℕ) :=
  linear Z (whereAt x j) (weights u) c

theorem observe_meas (hm : Measurable Z) (u : ℝ) (c : Bool) (x : Domain 4) (j : ℕ) :
    Measurable (observe Z u c x j) := linear_meas hm _ _ _

theorem observe_joint (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) (u : ℝ) :
    IsGaussianProcess (fun p : (Domain 4 × ℕ) × Bool =>
      observe Z u p.2 p.1.1 p.1.2) μ :=
  linear_process hj (fun p : (Domain 4 × ℕ) × Bool => whereAt p.1.1 p.1.2) (fun _ => weights u) Prod.snd

theorem observe_mean (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) (u : ℝ) (c : Bool) (x : Domain 4) (j : ℕ) :
    (∫ t, observe Z u c x j t ∂μ) = 0 := linear_mean hj _ _ _

theorem observe_cont (u : ℝ) (c : Bool) (j : ℕ) :
    Continuous (fun p : World N × Domain 4 => observe allRead u c p.2 j p.1) := by
  have hc (d : Bool) : Continuous (fun p : World N × Domain 4 => p.1.2 (j,d) p.2) := by
    fun_prop
  unfold observe linear
  apply continuous_finsetSum
  intro d _
  refine continuous_const.mul ?_
  cases c
  · exact (hc d).snd
  · exact (hc d).fst

def mixed (b N : ℕ) (u : ℝ) (j k : ℕ) (x y : Domain 4) :=
  ∑ r, ∑ s, weights u r * weights u s * gram b N (j,r) (k,s) x.val y.val

theorem observe_cov (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) (u : ℝ) (c d : Bool)
    (x y : Domain 4) (j k : ℕ) :
    cov[observe Z u c x j,observe Z u d y k; μ] =
      if c = d then mixed b N u j k x y else 0 := by
  unfold observe
  rw [linear_cov hj (tests_interior g h)]
  have he (r s : Bool) : greenMatrix b (testsAt h g.start)
      (whereAt x j r) (whereAt y k s) = gram b N (j,r) (k,s) x.val y.val := by
    rw [gram_eq h]
    rfl
  simp only [he,mixed]

theorem random_walk_cov (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) (hu : deviation N u = 0)
    (x : Domain 4) (c : Bool) (hi : 0 < j) (hk : j ≤ k) :
    cov[observe Z u c x j,observe Z u c x k; μ] =
      (intercept b N x.val + u * offsetAt true) + walkStep * j := by
  rw [observe_cov g h hj,ite_eq_left rfl]
  exact adjusted_cov g hu x hi hk

theorem random_walk_pair (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) (u : ℝ) (x : Domain 4) :
    IsGaussianProcess (Sum.elim (observe Z u true x) (observe Z u false x)) μ := by
  let e : ℕ ⊕ ℕ → (Domain 4 × ℕ) × Bool := Sum.elim (fun j => ((x,j),true)) (fun j => ((x,j),false))
  convert (observe_joint g h hj u).comp_right e using 1
  funext i
  cases i <;> rfl

end Center
end PeresOne.Lattice
end
end PartCenterValue
end ArchiveCenterProcess

section ArchiveGaussianSymmetry
section PartMirrorLaws
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

theorem law_eq (hx : IsGaussianProcess X μ) (hy : IsGaussianProcess Y μ)
    (mx : ∀ i, Measurable (X i)) (my : ∀ i, Measurable (Y i))
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = ∫ ω, Y i ω ∂μ)
    (hc : ∀ i j, cov[X i,X j;μ] = cov[Y i,Y j;μ]) :
    μ.map (fun ω i => X i ω) = μ.map (fun ω i => Y i ω) := by
  let R (Z : I → Ω → ℝ) (s : Finset I) := fun ω => s.restrict (fun i => Z i ω)
  let P (s : Finset I) := μ.map (R X s)
  have he (s : Finset I) : μ.map (R X s) = μ.map (R Y s) := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [HasGaussianLaw.charFunDual_map_eq L (hx.hasGaussianLaw s),
      HasGaussianLaw.charFunDual_map_eq L (hy.hasGaussianLaw s)]
    obtain ⟨v,hv⟩ := Local.Shift.linear_form L
    let W (Z : I → Ω → ℝ) (i : s) := v i • Z i.val
    have eq (Z : I → Ω → ℝ) : L ∘ R Z s = ∑ i, W Z i := by
      funext ω
      rw [Function.comp_apply,hv]
      exact (sum_congr rfl fun i _ => mul_comm (R Z s ω i) (v i)).trans
        (Finset.sum_apply ω univ (W Z)).symm
    have lp (Z : I → Ω → ℝ) (h : IsGaussianProcess Z μ) (i : s) : MemLp (W Z i) 2 μ :=
      (h.hasGaussianLaw_eval i.val).memLp_two.const_smul _
    have ex (Z : I → Ω → ℝ) (h : IsGaussianProcess Z μ) :
        (∫ ω, (∑ i, W Z i) ω ∂μ) = ∑ i : s, v i * ∫ ω, Z i.val ω ∂μ := by
      have e : (∑ i, W Z i) = fun ω => ∑ i, W Z i ω := funext fun ω => Finset.sum_apply ω _ _
      rw [e]
      rw [integral_finsetSum _ (fun i _ => (lp Z h i).integrable (by norm_num))]
      exact sum_congr rfl fun i _ => integral_const_mul (v i) (Z i.val)
    change Complex.exp (↑(∫ ω, (L ∘ R X s) ω ∂μ) * Complex.I - ↑Var[L ∘ R X s;μ] / 2) =
      Complex.exp (↑(∫ ω, (L ∘ R Y s) ω ∂μ) * Complex.I - ↑Var[L ∘ R Y s;μ] / 2)
    rw [eq X,eq Y,variance_sum (lp X hx),variance_sum (lp Y hy),ex X hx,ex Y hy]
    simp only [W,covariance_smul_left,covariance_smul_right,hc,hm]
  have h₁ : IsProjectiveLimit (α := fun _ => ℝ) (μ.map (fun ω i => X i ω)) P := by
    intro s
    rw [Measure.map_map s.measurable_restrict (measurable_pi_iff.mpr mx)]
    rfl
  apply h₁.unique
  intro s
  rw [Measure.map_map s.measurable_restrict (measurable_pi_iff.mpr my)]
  exact (he s).symm

end PeresOne.Lattice.Mirror
end
end PartMirrorLaws

section PartMirrorSign
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

def line (X V : I → Ω → ℝ) (t : ℝ) (i : I) := X i + t • V i

structure Skew (μ : Measure Ω) (X V : I → Ω → ℝ) : Prop where
  joint : IsGaussianProcess (Sum.elim X V) μ
  meas : ∀ i, Measurable (X i)
  move : ∀ i, Measurable (V i)
  zero : ∀ i, (∫ ω, V i ω ∂μ) = 0
  cross : ∀ i j, cov[V i,X j;μ] + cov[X i,V j;μ] = 0

namespace Skew
variable (h : Skew μ X V)

include h

omit [IsProbabilityMeasure μ] in
theorem lp (i : I) : MemLp (X i) 2 μ ∧ MemLp (V i) 2 μ :=
  ⟨(h.joint.hasGaussianLaw_eval (.inl i)).memLp_two,
    (h.joint.hasGaussianLaw_eval (.inr i)).memLp_two⟩

omit [IsProbabilityMeasure μ] in
theorem gaussian (t : ℝ) : IsGaussianProcess (line X V t) μ := by
  let e (i : I) (b : Bool) : I ⊕ I := if b then .inl i else .inr i
  let v (_ : I) (b : Bool) := if b then 1 else t
  convert Center.gaussian_combination h.joint e v using 1
  funext i ω
  simp [line,e,v]

omit [IsProbabilityMeasure μ] in
theorem measurable (t : ℝ) (i : I) : Measurable (line X V t i) :=
  (h.meas i).add (measurable_const.mul (h.move i))

theorem expectation (t : ℝ) (i : I) :
    (∫ ω, line X V t i ω ∂μ) = ∫ ω, X i ω ∂μ := by
  have a := (h.lp i).1.integrable (by norm_num)
  have b := (h.lp i).2.integrable (by norm_num)
  simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_add a (b.const_mul _),integral_const_mul,h.zero,mul_zero,add_zero]

theorem covariance (t : ℝ) (i j : I) :
    cov[line X V t i,line X V t j;μ] =
      cov[X i,X j;μ] + t^2 * cov[V i,V j;μ] := by
  obtain ⟨a,b⟩ := h.lp i
  obtain ⟨c,d⟩ := h.lp j
  unfold line
  rw [covariance_add_left a (b.const_smul _) (c.add (d.const_smul _)),
    covariance_add_right a c (d.const_smul _),covariance_smul_left,
    covariance_add_right b c (d.const_smul _),covariance_smul_right,covariance_smul_right]
  linear_combination t * h.cross i j

theorem even (t : ℝ) :
    μ.map (fun ω i => line X V t i ω) = μ.map (fun ω i => line X V (-t) i ω) := by
  apply law_eq (h.gaussian _) (h.gaussian _) (h.measurable _) (h.measurable _)
  · intro i
    rw [h.expectation,h.expectation]
  · intro i j
    rw [h.covariance,h.covariance,neg_sq]

end Skew
end PeresOne.Lattice.Mirror
end
end PartMirrorSign

section PartMirrorForms
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

def Combo (X : I → Ω → ℝ) (f : Ω → ℝ) : Prop :=
  ∃ (s : Finset I) (L : (s → ℝ) →L[ℝ] ℝ), ∀ ω, f ω = L (s.restrict fun i => X i ω)

namespace Combo
variable {f g : Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem atom (X : I → Ω → ℝ) (i : I) : Combo X (X i) :=
  ⟨{i},ContinuousLinearMap.proj ⟨i,mem_singleton_self _⟩,fun _ => rfl⟩

omit [MeasurableSpace Ω] in
theorem zero (X : I → Ω → ℝ) : Combo X 0 := ⟨∅,0,fun _ => rfl⟩

omit [MeasurableSpace Ω] in
theorem smul (h : Combo X f) (t : ℝ) : Combo X (t • f) := by
  obtain ⟨s,L,he⟩ := h
  exact ⟨s,t • L,fun ω => congrArg (t • ·) (he ω)⟩

omit [MeasurableSpace Ω] in
theorem add (h : Combo X f) (k : Combo X g) : Combo X (f+g) := by
  classical
  obtain ⟨s,L,he⟩ := h
  obtain ⟨t,M,hk⟩ := k
  let a : ((s ∪ t : Finset I) → ℝ) →L[ℝ] (s → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i.val,mem_union_left _ i.property⟩
  let b : ((s ∪ t : Finset I) → ℝ) →L[ℝ] (t → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i.val,mem_union_right _ i.property⟩
  exact ⟨s ∪ t,L.comp a + M.comp b,fun ω => congrArg₂ (·+·) (he ω) (hk ω)⟩

omit [MeasurableSpace Ω] in
theorem sub (h : Combo X f) (k : Combo X g) : Combo X (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

omit [MeasurableSpace Ω] in
theorem sum (s : Finset J) {F : J → Ω → ℝ} (h : ∀ i ∈ s, Combo X (F i)) :
    Combo X (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero X
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [IsProbabilityMeasure μ] in
theorem gaussian {F : J → Ω → ℝ} (hx : IsGaussianProcess X μ) (h : ∀ j, Combo X (F j)) :
    IsGaussianProcess F μ := hx.of_isGaussianProcess h

omit [IsProbabilityMeasure μ] in
theorem lp (h : Combo X f) (hx : IsGaussianProcess X μ) : MemLp f 2 μ :=
  ((gaussian hx (fun _ : Unit => h)).hasGaussianLaw_eval ()).memLp_two

theorem measurable (h : Combo X f) (hx : ∀ i, Measurable (X i)) : Measurable f := by
  obtain ⟨s,L,he⟩ := h
  rw [funext he]
  exact L.continuous.measurable.comp (measurable_pi_iff.mpr fun i => hx i.val)

end Combo
end PeresOne.Lattice.Mirror
end
end PartMirrorForms

section PartMirrorTable
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

variable {K : Type} {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ}

structure Pairings (μ : Measure Ω) (Z : K → Ω → ℝ) (U : J → Ω → ℝ)
    (x a r : Bool × I → Ω → ℝ) (C : I → I → ℝ) : Prop where
  joint : IsGaussianProcess Z μ
  meas : ∀ i, Measurable (Z i)
  zero : ∀ i, (∫ ω, Z i ω ∂μ) = 0
  ext : ∀ j, Combo Z (U j)
  field : ∀ i, Combo Z (x i)
  act : ∀ i, Combo Z (a i)
  comm : ∀ i, Combo Z (r i)
  exterior_a : ∀ i j, cov[a i,U j;μ] = 0
  exterior_r : ∀ i j, cov[r i,U j;μ] = 0
  eval_a : ∀ b c i j, cov[a (b,i),x (c,j);μ] = if b = c then C i j else 0
  eval_r : ∀ b c i j, cov[r (b,i),x (c,j);μ] = if b = c then C j i - C i j else 0

theorem Combo.centered {f : Ω → ℝ} (h : Combo X f) (hg : IsGaussianProcess X μ)
    (hz : ∀ i, (∫ ω, X i ω ∂μ) = 0) : (∫ ω, f ω ∂μ) = 0 := by
  obtain ⟨s,L,he⟩ := h
  obtain ⟨v,hv⟩ := Local.Shift.linear_form L
  have eq : f = fun ω => ∑ i : s, X i.val ω * v i :=
    funext fun ω => (he ω).trans (hv _)
  rw [eq,integral_finsetSum _ (f := fun i : s => fun ω => X i.val ω * v i)
    (fun i _ => ((hg.hasGaussianLaw_eval i.val).memLp_two.integrable (by norm_num)).mul_const _)]
  simp only [integral_mul_const,hz,zero_mul,sum_const_zero]

def mix (r : Bool × I → Ω → ℝ) (d : ℝ) (i : I) := r (true,i) + d • r (false,i)

def velocity (a r : Bool × I → Ω → ℝ) (d : ℝ) (p : Bool × I) : Ω → ℝ :=
  if p.1 then a (false,p.2) + (d/(1+d^2)) • mix r d p.2
  else (-1:ℝ) • a (true,p.2) + (-1/(1+d^2)) • mix r d p.2

def rest (J : Type) (a r : Bool × I → Ω → ℝ) (d : ℝ) : J ⊕ Bool × I → Ω → ℝ :=
  Sum.elim (fun _ => 0) (velocity a r d)

namespace Pairings

variable (h : Pairings μ Z U x a r C)

include h

omit [IsProbabilityMeasure μ] in
theorem vel (d : ℝ) (p : Bool × I) : Combo Z (velocity a r d p) := by
  have hm : Combo Z (mix r d p.2) := (h.comm _).add ((h.comm _).smul d)
  unfold velocity
  split
  · exact (h.act _).add (hm.smul _)
  · exact ((h.act _).smul (-1)).add (hm.smul _)

omit [IsProbabilityMeasure μ] in
theorem displacement (d : ℝ) (q : J ⊕ Bool × I) : Combo Z (rest J a r d q) := by
  cases q with
  | inl => exact Combo.zero Z
  | inr p => exact h.vel d p

omit [IsProbabilityMeasure μ] in
theorem old (q : J ⊕ Bool × I) : Combo Z (Sum.elim U x q) := by
  cases q with
  | inl j => exact h.ext j
  | inr p => exact h.field p

end Pairings
end PeresOne.Lattice.Mirror
end
end PartMirrorTable

section PartMirrorPair
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

variable {K : Type} {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ}

namespace Pairings
variable (h : Pairings μ Z U x a r C)

include h

theorem vel_cov (d : ℝ) (b : Bool) (i : I) {Y : Ω → ℝ} (hy : MemLp Y 2 μ) :
    cov[velocity a r d (b,i),Y;μ] =
      (if b then cov[a (false,i),Y;μ] else -cov[a (true,i),Y;μ]) +
      ((if b then d else -1)/(1+d^2)) *
        (cov[r (true,i),Y;μ] + d * cov[r (false,i),Y;μ]) := by
  have ha (c) := (h.act (c,i)).lp h.joint
  have hr (c) := (h.comm (c,i)).lp h.joint
  have hm : MemLp (mix r d i) 2 μ := (hr true).add ((hr false).const_smul _)
  have he : cov[mix r d i,Y;μ] = cov[r (true,i),Y;μ] + d * cov[r (false,i),Y;μ] := by
    unfold mix
    rw [covariance_add_left (hr _) ((hr _).const_smul _) hy,covariance_smul_left]
  cases b
  · simp only [velocity,Bool.false_eq_true,↓reduceIte]
    rw [covariance_add_left ((ha _).const_smul _) (hm.const_smul _) hy,
      covariance_smul_left,covariance_smul_left,he,neg_one_mul]
  · simp only [velocity,↓reduceIte]
    rw [covariance_add_left (ha _) (hm.const_smul _) hy,covariance_smul_left,he]

theorem fixed_cov (d : ℝ) (p : Bool × I) (j : J) : cov[velocity a r d p,U j;μ] = 0 := by
  rcases p with ⟨b,i⟩
  rw [h.vel_cov _ _ _ ((h.ext j).lp h.joint)]
  simp [h.exterior_a,h.exterior_r]

theorem cross_cov (d : ℝ) (p q : Bool × I) :
    cov[velocity a r d p,x q;μ] + cov[x p,velocity a r d q;μ] = 0 := by
  rcases p with ⟨b,i⟩
  rcases q with ⟨c,j⟩
  rw [covariance_comm (X := x _),h.vel_cov _ _ _ ((h.field _).lp h.joint),
    h.vel_cov _ _ _ ((h.field _).lp h.joint)]
  have hp : 0 < 1+d^2 := by positivity
  cases b <;> cases c <;> simp [h.eval_a,h.eval_r] <;> field_simp <;> ring

theorem skew (d : ℝ) : Skew μ (Sum.elim U x) (rest J a r d) where
  joint := by
    apply Combo.gaussian h.joint
    intro q
    cases q with
    | inl p => exact h.old p
    | inr p => exact h.displacement d p
  meas p := (h.old p).measurable h.meas
  move p := (h.displacement d p).measurable h.meas
  zero p := (h.displacement d p).centered h.joint h.zero
  cross p q := by
    cases p <;> cases q
    · simp [rest]
    · simp [rest,covariance_comm (X := U _),h.fixed_cov]
    · simp [rest,h.fixed_cov]
    · exact h.cross_cov d _ _

end Pairings
end PeresOne.Lattice.Mirror
end
end PartMirrorPair

section PartMirrorIntegral
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

variable {K : Type} {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ}

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

def side (U : J → Ω → ℝ) (z : Ω × ℝ) : (J → ℝ) × ℝ := ((fun j => U j z.1),z.2)

abbrev info (U : J → Ω → ℝ) := MeasurableSpace.comap (side U) inferInstance

def grid (x a r : Bool × I → Ω → ℝ) (d t : ℝ) (z : Ω × ℝ) (i : Bool × I) :=
  x i z.1 + t * velocity a r d i z.1

namespace Pairings
variable (h : Pairings μ Z U x a r C)

include h
omit [IsProbabilityMeasure μ] in
theorem info_le : info U ≤ (inferInstance : MeasurableSpace (Ω × ℝ)) :=
  (show Measurable (side U) from
    (measurable_pi_iff.mpr fun j => ((h.ext j).measurable h.meas).comp measurable_fst).prodMk
      measurable_snd).comap_le

omit [IsProbabilityMeasure μ] in
theorem grid_meas (d t : ℝ) : Measurable (grid x a r d t) :=
  measurable_pi_iff.mpr fun i => (((h.field i).measurable h.meas).comp measurable_fst).add
    (measurable_const.mul (((h.vel d i).measurable h.meas).comp measurable_fst))

theorem test_even (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (d t : ℝ)
    {Y : Ω × ℝ → ℝ} (hy : Measurable[info U] Y)
    {F : ℝ × (Bool × I → ℝ) → ℝ} (hF : Measurable F) :
    (∫ z, Y z * F (z.2,grid x a r d t z) ∂μ.prod ρ) =
      ∫ z, Y z * F (z.2,grid x a r d (-t) z) ∂μ.prod ρ := by
  obtain ⟨y,hy',rfl⟩ := Measurable.exists_eq_measurable_comp (f := side U) hy
  let D := h.skew d
  let B (t : ℝ) (ω : Ω) (q : J ⊕ Bool × I) := line (Sum.elim U x) (rest J a r d) t q ω
  let f (z : (J ⊕ Bool × I → ℝ) × ℝ) :=
    y ((fun j => z.1 (.inl j)),z.2) * F (z.2,fun i => z.1 (.inr i))
  have hf : Measurable f := by unfold f; fun_prop
  have he (s : ℝ) : (∫ z, (y ∘ side U) z * F (z.2,grid x a r d s z) ∂μ.prod ρ) =
      ∫ z, f z ∂(μ.map (B s)).prod ρ := by
    have hm : Measurable (B s) := measurable_pi_iff.mpr (D.measurable s)
    have hm' := Measure.map_prod_map μ ρ hm measurable_id
    rw [Measure.map_id] at hm'
    rw [hm',integral_map (hm.prodMap measurable_id).aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    have hz : (fun j => B s z.1 (.inl j)) = fun j => U j z.1 := by
      ext j
      simp [B,line,rest]
    change _ = y ((fun j => B s z.1 (.inl j)),z.2) * F (z.2,grid x a r d s z)
    rw [hz]
    rfl
  rw [he t,he (-t),show μ.map (B t) = μ.map (B (-t)) from D.even t]

end Pairings
end PeresOne.Lattice.Mirror
end
end PartMirrorIntegral

section PartMirrorDerivative
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

open scoped NNReal

theorem odd_slope {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0)
    (he : ∀ t, f t = f (-t)) : a = 0 := by
  have hn := HasDerivAt.comp (h := fun t : ℝ => -t) (h₂ := f) (0 : ℝ)
    (show HasDerivAt f a (-0) from by simpa using hd) (hasDerivAt_id' (0:ℝ)).neg
  have hf : f ∘ (fun t : ℝ => -t) = f := funext fun t => (he t).symm
  rw [hf] at hn
  linarith only [hd.unique hn]

omit [IsProbabilityMeasure μ] in
theorem variation {F : ℝ → Ω → ℝ} {D : Ω → ℝ} {B : Ω → ℝ≥0}
    (hm : ∀ t, Measurable (F t)) (hi : Integrable (F 0) μ)
    (he : ∀ t, (∫ ω, F t ω ∂μ) = ∫ ω, F (-t) ω ∂μ)
    (hb : Integrable (fun ω => (B ω : ℝ)) μ)
    (hl : ∀ᵐ ω ∂μ, LipschitzWith (B ω) (fun t => F t ω))
    (hD : ∀ᵐ ω ∂μ, HasDerivAt (fun t => F t ω) (D ω) 0) :
    Integrable D μ ∧ (∫ ω, D ω ∂μ) = 0 := by
  have hd : AEStronglyMeasurable D μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (f := fun t ω => t⁻¹ • (F (0 + t) ω - F 0 ω)) (fun t => ?_)
      (hD.mono fun _ hx => hx.tendsto_slope_zero)
    exact ((measurable_const (a := t⁻¹)).smul ((hm (0+t)).sub (hm 0))).aestronglyMeasurable
  obtain ⟨hi',hd'⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (F' := D) (s := Set.univ) (x₀ := (0 : ℝ)) Filter.univ_mem
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) hi hd
    (hl.mono fun ω hω => by rw [Real.nnabs_coe]; exact hω.lipschitzOnWith) hb hD
  exact ⟨hi',odd_slope hd' he⟩

end PeresOne.Lattice.Mirror
end
end PartMirrorDerivative

section PartMirrorVariation
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

variable {K : Type} {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ}

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

open scoped NNReal

theorem scalar_lip {L : ℝ≥0} {y : ℝ} {M : ℝ≥0} (hy : |y| ≤ (M:ℝ))
    {f : ℝ → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith (M*L) (fun t => y * f t) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  rw [Real.dist_eq,←mul_sub,abs_mul,NNReal.coe_mul,mul_assoc]
  exact mul_le_mul hy (by rw [←Real.dist_eq]; exact hf.dist_le_mul _ _) (abs_nonneg _) M.2

theorem vector_lip [Fintype I] (x v : I → ℝ) :
    LipschitzWith ‖v‖₊ (fun t : ℝ => fun i => x i + t * v i) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  rw [dist_eq_norm,Real.dist_eq]
  change ‖(x + t • v) - (x + u • v)‖ ≤ ‖v‖ * |t-u|
  rw [add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]

theorem Pairings.variation (h : Pairings μ Z U x a r C)
    (d : ℝ) {Y : Ω × ℝ → ℝ} (hy : Measurable[info U] Y) {M : ℝ≥0}
    (hY : ∀ z, |Y z| ≤ (M:ℝ)) {F : ℝ × (Bool × I → ℝ) → ℝ} (hF : Measurable F)
    {K : ℝ} (hk : ∀ v, |F v| ≤ K) {D : Ω × ℝ → ℝ} {B : Ω × ℝ → ℝ≥0}
    (hb : Integrable (fun z => (B z : ℝ)) (μ.prod ρ))
    (hl : ∀ᵐ z ∂μ.prod ρ, LipschitzWith (B z) (fun t => F (z.2,grid x a r d t z)))
    (hd : ∀ᵐ z ∂μ.prod ρ, HasDerivAt (fun t => F (z.2,grid x a r d t z)) (D z) 0) :
    Integrable (fun z => Y z * D z) (μ.prod ρ) ∧ (∫ z, Y z * D z ∂μ.prod ρ) = 0 := by
  have hm (t : ℝ) : Measurable (fun z => Y z * F (z.2,grid x a r d t z)) :=
    (hy.mono h.info_le le_rfl).mul (hF.comp (measurable_snd.prodMk (h.grid_meas d t)))
  apply Mirror.variation (F := fun t z => Y z * F (z.2,grid x a r d t z))
    (B := fun z => M * B z) hm _ (fun t => h.test_even ρ d t hy hF)
  · exact hb.const_mul _
  · exact hl.mono fun z hz => scalar_lip (hY z) hz
  · exact hd.mono fun z hz => hz.const_mul (Y z)
  · apply Integrable.of_bound (hm 0).aestronglyMeasurable ((M:ℝ)*K)
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hY z) (hk _) (abs_nonneg _) M.2

end PeresOne.Lattice.Mirror
end
end PartMirrorVariation
end ArchiveGaussianSymmetry

section ArchiveScalarTranslation
section PartRankRest

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {U : Ω → ℝ} {Y : I → Ω → ℝ}

def strip (U : Ω → ℝ) (Y : I → Ω → ℝ) (r : I → ℝ) (i : I) (ω : Ω) :=
  Y i ω - r i * U ω

omit [IsProbabilityMeasure μ] in
theorem strip_gaussian
    (hg : IsGaussianProcess (Sum.elim (fun _ : Unit => U) Y) μ) (r : I → ℝ) :
    IsGaussianProcess (Sum.elim (fun _ : Unit => U) (strip U Y r)) μ := by
  let e : (Unit ⊕ I) → Bool → (Unit ⊕ I) := fun i d => if d then i else Sum.inl ()
  let v : (Unit ⊕ I) → Bool → ℝ :=
    fun i d => if d then 1 else Sum.elim (fun _ => 0) (fun j => -r j) i
  convert gaussian_combination hg e v using 1
  funext i ω
  cases i <;> simp [e,v,strip,sub_eq_add_neg]

theorem strip_independent (hg : IsGaussianProcess (Sum.elim (fun _ : Unit => U) Y) μ)
    (hv : Var[U;μ] ≠ 0) :
    IndepFun U (fun ω i => strip U Y (fun j => cov[U,Y j;μ] / Var[U;μ]) i ω) μ := by
  let r (i : I) := cov[U,Y i;μ] / Var[U;μ]
  have hr := strip_gaussian hg r
  have hc (i : I) : cov[U,strip U Y r i; μ] = 0 := by
    have hu : MemLp U 2 μ := (hg.hasGaussianLaw_eval (.inl ())).memLp_two
    have hy : MemLp (Y i) 2 μ := (hg.hasGaussianLaw_eval (.inr i)).memLp_two
    change cov[U,Y i - (fun ω => r i * U ω); μ] = 0
    rw [covariance_sub_right hu hy (hu.const_mul _),covariance_const_mul_right,
      covariance_self hu.aestronglyMeasurable.aemeasurable]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
  have hi := hr.indepFun_of_covariance_eq_zero (fun _ => hg.aemeasurable (.inl ()))
    (fun i => hr.aemeasurable (.inr i)) (fun _ i => hc i)
  exact hi.comp (measurable_pi_apply ()) measurable_id

theorem zero_cov (hg : IsGaussianProcess (Sum.elim (fun _ : Unit => U) Y) μ)
    (hv : Var[U;μ] = 0) (i : I) : cov[U,Y i;μ] = 0 := by
  have hu : MemLp U 2 μ := (hg.hasGaussianLaw_eval (.inl ())).memLp_two
  have hy : MemLp (Y i) 2 μ := (hg.hasGaussianLaw_eval (.inr i)).memLp_two
  rw [covariance_eq_sub hu hy,←integral_const_mul,sub_eq_zero]
  apply integral_congr_ae
  filter_upwards [ae_eq_integral_of_variance_eq_zero hu hv] with ω hω
  exact congrArg (fun t => t * Y i ω) hω

end Push

end Center
end PeresOne.Lattice
end
end PartRankRest

section PartRankSlide

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {U : Ω → ℝ} {Y : I → Ω → ℝ}

def slide (r : I → ℝ) (c : ℝ) (z : I → ℝ) (i : I) := z i + c * r i

theorem slide_meas (r : I → ℝ) (c : ℝ) : Measurable (slide r c) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add measurable_const

theorem translate_scalar {m : ℝ} {w : ℝ≥0} (hw : w ≠ 0) (c : ℝ)
    (ρ : Measure (I → ℝ)) [IsProbabilityMeasure ρ] :
    ((gaussianReal m w).prod ρ).map (fun z => (z.1+c,z.2)) ≪ (gaussianReal m w).prod ρ := by
  have he : (gaussianReal m w).map (fun z => z+c) ≪ gaussianReal m w := by
    rw [gaussianReal_map_add_const]
    exact (gaussianReal_absolutelyContinuous _ hw).trans (gaussianReal_absolutelyContinuous' _ hw)
  have ht := he.prod (Measure.AbsolutelyContinuous.rfl (μ := ρ))
  have hh := Measure.map_prod_map (gaussianReal m w) ρ
    (show Measurable (fun z : ℝ => z+c) by fun_prop) measurable_id
  rw [Measure.map_id] at hh
  rw [hh] at ht
  exact ht

theorem slide_product {m : ℝ} {w : ℝ≥0} (hw : w ≠ 0)
    (ρ : Measure (I → ℝ)) [IsProbabilityMeasure ρ] (r : I → ℝ) (c : ℝ) :
    let T := fun z : ℝ × (I → ℝ) => slide r z.1 z.2
    (((gaussianReal m w).prod ρ).map T).map (slide r c) ≪ ((gaussianReal m w).prod ρ).map T := by
  intro T
  have hm : Measurable T := by unfold T slide; fun_prop
  have he := (translate_scalar hw c ρ (m := m)).map hm
  rw [Measure.map_map hm (by fun_prop)] at he
  rw [Measure.map_map (slide_meas r c) hm]
  have ht : slide r c ∘ T = T ∘ (fun z => (z.1+c,z.2)) := by
    funext z i
    simp only [Function.comp_apply,T,slide]
    ring
  rw [ht]
  exact he

end Push

end Center
end PeresOne.Lattice
end
end PartRankSlide

section PartRankAC

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {U : Ω → ℝ} {Y : I → Ω → ℝ}

theorem strip_meas (hu : Measurable U) (hy : ∀ i, Measurable (Y i)) (r : I → ℝ) :
    Measurable (fun ω i => strip U Y r i ω) :=
  measurable_pi_iff.mpr fun i => (hy i).sub (measurable_const.mul hu)

theorem scalar_ac (hu : Measurable U) (hy : ∀ i, Measurable (Y i))
    (hg : IsGaussianProcess (Sum.elim (fun _ : Unit => U) Y) μ)
    (c : ℝ) :
    let ρ := μ.map (fun ω i => Y i ω)
    ρ.map (slide (fun i => cov[U,Y i;μ]) c) ≪ ρ := by
  intro ρ
  by_cases hv : Var[U;μ] = 0
  · have hh : slide (fun i => cov[U,Y i;μ]) c = id := by
      ext z i
      simp only [slide,zero_cov hg hv,mul_zero,add_zero,id_eq]
    rw [hh,Measure.map_id]
  let r (i : I) := cov[U,Y i;μ] / Var[U;μ]
  let W := fun ω i => strip U Y r i ω
  let η := μ.map W
  let m := ∫ ω, U ω ∂μ
  let w := Var[U;μ].toNNReal
  have hw : w ≠ 0 := by
    exact (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv))).ne'
  have hm : Measurable W := strip_meas hu hy _
  have hx : HasLaw U (gaussianReal m w) μ :=
    ⟨hu.aemeasurable,(show HasGaussianLaw U μ from hg.hasGaussianLaw_eval
      (.inl ())).map_eq_gaussianReal⟩
  have hW : HasLaw W η μ := ⟨hm.aemeasurable,rfl⟩
  let _ : IsProbabilityMeasure η := hW.isProbabilityMeasure_iff.mp inferInstance
  have hp := IndepFun.hasLaw_prod hx hW (strip_independent hg hv)
  let T (z : ℝ × (I → ℝ)) := slide r z.1 z.2
  have ht : Measurable T := by unfold T slide; fun_prop
  have he : T ∘ (fun ω => (U ω,W ω)) = (fun ω i => Y i ω) := by
    funext ω i
    simp only [Function.comp_apply,T,slide,W,strip]
    ring
  have hl : ((gaussianReal m w).prod η).map T = ρ := by
    rw [←hp.map_eq,Measure.map_map ht (hu.prodMk hm),he]
  have hs : slide (fun i => cov[U,Y i;μ]) c = slide r (c * Var[U;μ]) := by
    funext z i
    simp only [slide,r]
    field_simp
  rw [←hl,hs]
  exact slide_product hw η r _

end Push

end Center
end PeresOne.Lattice
end
end PartRankAC
end ArchiveScalarTranslation

section ArchiveSmoothDirections
section PartShiftBump

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

structure Bump (f : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  vanish : ∀ z, 10 < ‖z‖ → f z = 0

theorem Bump.compact (hf : Bump f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 10) fun z hz =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_not_gt fun h => hz (hf.vanish z h))

theorem same_dir {z : ℂ} (h : f =ᶠ[𝓝 z] v) (w : ℂ) : dir w f =ᶠ[𝓝 z] dir w v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L w) hx

theorem Bump.lap_zero (hf : Bump f) (z : ℂ) (hz : 10 < ‖z‖) : lap f z = 0 := by
  have he : f =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with x hx
    exact hf.vanish _ hx
  have hd (w : ℂ) := (same_dir (same_dir he w) w).eq_of_nhds
  unfold lap
  rw [hd,hd]
  have hzero (w : ℂ) : dir w (fun _ => 0) = fun _ => 0 := by ext; simp [dir]
  simp only [hzero,add_zero]

def part (f : ℂ → ℝ) (s : Bool) (z : ℂ) : ℝ :=
  if s then max (-lap f z) 0 else max (lap f z) 0

theorem part_diff (f : ℂ → ℝ) (z : ℂ) : part f true z - part f false z = -lap f z := by
  simp only [part,ite_true,Bool.false_eq_true,ite_false]
  cases le_total 0 (lap f z) <;> simp [max_def] <;> split_ifs <;> linarith

theorem part_nonneg (f : ℂ → ℝ) (s : Bool) (z : ℂ) : 0 ≤ part f s z := by
  unfold part
  split <;> exact le_max_right _ _

theorem part_le (f : ℂ → ℝ) (s : Bool) (z : ℂ) : part f s z ≤ ‖lap f z‖ := by
  rw [Real.norm_eq_abs]
  unfold part
  split
  · exact max_le (neg_le_abs _) (abs_nonneg _)
  · exact max_le (le_abs_self _) (abs_nonneg _)

theorem part_cont (hf : Bump f) (s : Bool) : Continuous (part f s) := by
  cases s
  · exact (lap_cont hf.smooth).max continuous_const
  · exact (lap_cont hf.smooth).neg.max continuous_const

theorem part_support (hf : Bump f) (s : Bool) (z : ℂ) (hz : part f s z ≠ 0) :
    ‖z‖ ≤ 10 := by
  by_contra! h
  exact hz (by simp [part,hf.lap_zero z h])

theorem divide_area (D d : ℝ) (v : ℂ → ℝ) :
    area D (fun z => v z / d) = area D v / d := by
  simp only [area,Quadrature.plane,Function.comp_apply,intervalIntegral.integral_div]

end Push

end Center
end PeresOne.Lattice
end
end PartShiftBump

section PartShiftParts

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

structure ScaleOK (b : ℕ) (B : ℝ) (f : ℂ → ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  height : ∀ s z, part f s z / D ≤ B / 10^2
  area_le : ∀ s, area ((b:ℝ)+1) (fun z => part f s z / D) ≤ 1

theorem scaling (hf : Bump f) (b : ℕ) (hB : 0 < B) : ∃ D, ScaleOK b B f D := by
  obtain ⟨C,hC⟩ := (lap_compact hf.compact).exists_bound_of_continuous (lap_cont hf.smooth)
  have he : ∀ᶠ D in atTop, ∀ s : Bool, area ((b:ℝ)+1) (part f s) ≤ D :=
    Filter.eventually_all.mpr fun s => eventually_ge_atTop _
  obtain ⟨D,hD,ha,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (he.and (eventually_ge_atTop (C / (B/10^2))))).exists
  refine ⟨D,hD,fun s z => (div_le_iff₀ hD).mpr ?_,fun s => ?_⟩
  · have hh := (div_le_iff₀ (by positivity : 0 < B/10^2)).mp hk
    exact (part_le _ _ _).trans ((hC z).trans (hh.trans_eq (mul_comm _ _)))
  · rw [divide_area,div_le_iff₀ hD,one_mul]
    exact ha s

def probe (hf : Bump f) (hs : ScaleOK b B f D) (s : Bool) : Profile B where
  n := 1
  hn := one_pos
  center := 0
  tol := 1
  R := fun i => 10 * stepSize i
  pos := fun i => mul_pos (by norm_num) (step_pos _)
  half := fun i => by rw [stepSize,stepSize,pow_succ]; ring
  f := fun _ z => part f s z / D
  cont := fun _ _ => (part_cont hf s).div_const _
  nn := fun _ _ z => div_nonneg (part_nonneg _ _ _) hs.pos.le
  height := by
    intro i hi z
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    simpa [stepSize] using hs.height s z
  support := by
    intro i hi z hz
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    have h := part_support hf s z (fun he => hz (by rw [he,zero_div]))
    simpa [stepSize] using h

theorem probe_mean (hf : Bump f) (hs : ScaleOK b B f D) (s : Bool) :
    (probe hf hs s).mean = fun z => part f s z / D := by
  ext z
  simp [Profile.mean,probe]

theorem probe_inside (hb : 40 ≤ b) (hf : Bump f) (hs : ScaleOK b B f D) (s : Bool) :
    Interior b 120 (probe hf hs s) := by
  have hd : (40:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨1,one_pos,le_rfl,?_,?_,?_,fun _ _ => hs.area_le s⟩
  · intro i hi
    have hi' : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    norm_num [probe,hi',stepSize]
  · intro i hi
    have hi' : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    norm_num [probe,hi',stepSize]
  · simp only [probe,norm_zero]
    linarith only [hd]

theorem probe_solves (hb : 40 ≤ b) (hf : Bump f) (hs : ScaleOK b B f D) :
    Solves b (fun z => f z / D) (probe hf hs true).mean (probe hf hs false).mean := by
  refine ⟨hf.smooth.div_const _,?_,?_⟩
  · intro z hz
    have hh : ‖z‖ ≤ 10 := le_of_not_gt fun h => hz (by rw [hf.vanish z h,zero_div])
    linarith only [hh,show (40:ℝ) ≤ b by exact_mod_cast hb]
  · intro z
    rw [probe_mean,probe_mean,lap_div hf.smooth,←sub_div,part_diff,neg_div]

end Push

end Center
end PeresOne.Lattice
end
end PartShiftParts

section PartShiftFamily

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

theorem enlarged (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (i : Total N) : Interior b 120 (testsAt h g.start i) := by
  let V := testsAt h g.start i
  have hc : ‖V.center‖ ≤ 8 := by
    rcases i with ⟨j,s,x⟩ | ⟨q,x⟩
    all_goals
      change ‖x.val‖ ≤ 8
      exact (Complex.norm_le_abs_re_add_abs_im _).trans
        ((add_le_add x.property.1 x.property.2).trans_eq (by norm_num))
  obtain ⟨r,hr,hf⟩ := tests_interior g h i
  refine ⟨r,hr,hf.near,hf.offset,fun j hj => (hf.extent j hj).trans (by norm_num),?_,hf.normal⟩
  have ht : 2 * V.tol ≤ 1/12 := (hf.offset 0 V.hn).trans (hf.extent 0 V.hn)
  change ‖V.center‖ + 2 * V.tol + 120/4 ≤ (b:ℝ)
  linarith only [hc,ht,show (40:ℝ) ≤ b by exact_mod_cast hb]

abbrev Extra (I : Type) := Sample (I ⊕ Bool)

def join (F : I → Profile B) (hf : Bump f) (hs : ScaleOK b B f D) :
    I ⊕ Bool → Profile B := Sum.elim F (probe hf hs)

theorem join_inside (hi : ∀ i, Interior b 120 (F i)) (hb : 40 ≤ b) (hf : Bump f)
    (hs : ScaleOK b B f D) (p : I ⊕ Bool) : Interior b 120 (join F hf hs p) := by
  cases p with
  | inl i => exact hi i
  | inr i => exact probe_inside hb hf hs i

def forget (z : Extra I) : Sample I := restrictData Sum.inl z

theorem forget_meas : Measurable (forget (I := I)) := restrict_meas _

theorem extend (hi : ∀ i, Interior b 120 (F i)) (hB : 0 < B) (hb : 40 ≤ b)
    (hf : Bump f) (hs : ScaleOK b B f D)
    {ν : ProbabilityMeasure (Sample I)} (hj : Joint b F ν) :
    ∃ ξ : ProbabilityMeasure (Extra I),
      Realizes (ξ : Measure (Extra I)) b (join F hf hs) id ∧
      HasLaw forget (ν : Measure (Sample I)) (ξ : Measure (Extra I)) := by
  obtain ⟨ξ,hx,_⟩ := joint_exists hB (by norm_num : (0:ℝ) < 120) (join_inside hi hb hf hs)
  have he : ξ.map forget = ν :=
    (joint_exists hB (by norm_num : (0:ℝ) < 120) hi).unique
      (pull_joint hx Sum.inl) hj
  refine ⟨ξ,⟨measurable_id,?_⟩,forget_meas.aemeasurable,?_⟩
  · have hm : ξ.map id = ξ := by
      apply Subtype.ext
      exact (ProbabilityMeasure.toMeasure_map _).trans Measure.map_id
    change Joint b (join F hf hs) (ξ.map id)
    rw [hm]
    exact hx
  · rw [←he,ProbabilityMeasure.toMeasure_map]

end Push

end Center
end PeresOne.Lattice
end
end PartShiftFamily

section PartShiftDrive

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

def feed (i : I × Bool) (z : Extra I) := pick forget i.1 i.2 z

def drive (D : ℝ) (z : Extra I) :=
  D * (pick id (Sum.inr true) true z - pick id (Sum.inr false) true z)

def effect (f : ℂ → ℝ) (V : Profile B) := ∫ z, f z * V.mean z

def signal (f : ℂ → ℝ) (F : I → Profile B) (i : I × Bool) :=
  if i.2 then effect f (F i.1) else 0

variable {ξ : ProbabilityMeasure (Extra I)} {hf : Bump f} {hs : ScaleOK b B f D}

theorem feed_meas : Measurable (fun z : Extra I => fun i => feed i z) :=
  measurable_pi_iff.mpr fun i => pick_meas forget_meas i.1 i.2

theorem drive_meas (D : ℝ) : Measurable (drive (I := I) D) := by
  unfold drive pick Window.select
  simp only [ite_true,id_eq]
  fun_prop

theorem drive_mean (ht : Realizes (ξ : Measure (Extra I)) b (join F hf hs) id) :
    (∫ z, drive D z ∂(ξ : Measure (Extra I))) = 0 := by
  unfold drive
  rw [integral_const_mul,integral_sub ((pick_lp ht _ _).integrable (by norm_num))
    ((pick_lp ht _ _).integrable (by norm_num)),pick_centered ht,pick_centered ht]
  ring

theorem drive_joint (ht : Realizes (ξ : Measure (Extra I)) b (join F hf hs) id) :
    IsGaussianProcess (Sum.elim (fun _ : Unit => drive (I := I) D) feed)
      (ξ : Measure (Extra I)) := by
  let e : (Unit ⊕ (I × Bool)) → Bool → (I ⊕ Bool) × Bool :=
    Sum.elim (fun _ s => (Sum.inr s,true)) (fun i _ => (Sum.inl i.1,i.2))
  let v : (Unit ⊕ (I × Bool)) → Bool → ℝ :=
    Sum.elim (fun _ s => if s then D else -D) (fun _ s => if s then 1 else 0)
  convert gaussian_combination (atom_process ht) e v using 1
  funext i z
  cases i with
  | inl t =>
    simp [e,v,drive]
    ring
  | inr i =>
    simp [e,v]
    rfl

theorem effect_formula (hi : ∀ i, Interior b 120 (F i)) (hb : 40 ≤ b)
    (hf : Bump f) (hs : ScaleOK b B f D) (i : I) :
    D * (greenMatrix b (join F hf hs) (Sum.inr true) (Sum.inl i) -
      greenMatrix b (join F hf hs) (Sum.inr false) (Sum.inl i)) = effect f (F i) := by
  have hh := (probe_solves hb hf hs).interior_response
    (probe_inside hb hf hs true) (probe_inside hb hf hs false) (hi i)
  have he : D * (∫ z, (f z / D) * (F i).mean z) = effect f (F i) := by
    rw [←integral_const_mul,effect]
    apply integral_congr_ae
    filter_upwards with z
    rw [←mul_assoc,mul_div_cancel₀ _ hs.pos.ne']
  exact (congrArg (fun t => D * t) hh).trans he

theorem drive_cov_form (hi : ∀ i, Interior b 120 (F i)) (hb : 40 ≤ b)
    (ht : Realizes (ξ : Measure (Extra I)) b (join F hf hs) id) (i : I) (c : Bool) :
    cov[drive D,feed (i,c); (ξ : Measure (Extra I))] =
      D * ((if true = c then greenMatrix b (join F hf hs) (.inr true) (.inl i) else 0) -
           (if true = c then greenMatrix b (join F hf hs) (.inr false) (.inl i) else 0)) := by
  have he := join_inside hi hb hf hs
  have hl (s : Bool) := pick_lp ht (.inr s) true
  have hy := pick_lp ht (.inl i) c
  have hu : drive (I := I) D = fun ω => D *
      ((pick (I := I ⊕ Bool) id (Sum.inr true) true - pick (I := I ⊕ Bool) id (Sum.inr false) true) ω) := rfl
  have hx : feed (i,c) = pick id (Sum.inl (β := Bool) i) c := rfl
  rw [hu,hx,covariance_const_mul_left,covariance_sub_left (hl true) (hl false) hy,
    atom_cov ht he,atom_cov ht he]

theorem drive_cov (hi : ∀ i, Interior b 120 (F i)) (hb : 40 ≤ b)
    (ht : Realizes (ξ : Measure (Extra I)) b (join F hf hs) id) (i : I × Bool) :
    cov[drive D,feed i; (ξ : Measure (Extra I))] = signal f F i := by
  rcases i with ⟨i,c⟩
  rw [drive_cov_form hi hb ht,signal]
  cases c
  · simp
  · exact effect_formula hi hb hf hs i

end Push

end Center
end PeresOne.Lattice
end
end PartShiftDrive
end ArchiveSmoothDirections
