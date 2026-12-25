import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage12
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage10

section ArchiveGridNoise
section PartRowNorm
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable {ε : ℝ} [Fintype J]

set_option maxHeartbeats 560000 in
theorem mixed_row (hi : ∀ i, Interior b a (F i))
    (e : J → I) (v : J → ℝ) (hε : 0 ≤ ε)
    (he : ∀ z ∈ solid ((b:ℝ)+1), |∑ j, v j * (F (e j)).mean z| ≤ ε) (i : I) :
    |∑ j, v j * greenMatrix b F i (e j)| ≤ ε * (2*limitBound b) := by
  have ht : Tendsto (fun n => ∑ j, v j * Sine.probe (F i) b n (F (e j)).mean)
      atTop (𝓝 (∑ j, v j * greenMatrix b F i (e j))) :=
    tendsto_finsetSum _ fun j _ => (probe_converges (hi i) (hi (e j))).const_mul (v j)
  obtain ⟨r,hr,hf⟩ := (eventually_mem_nhdsWithin.and (hi i).small).exists
  refine le_of_tendsto ht.abs ?_
  filter_upwards [probe_bound hf hr] with n hn
  have h := hn hε (∑ j, v j • (F (e j)).mean)
    (fun z hz => by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he z hz)
  simpa only [map_sum,map_smul,smul_eq_mul] using h

set_option maxHeartbeats 560000 in
theorem mixed_variance (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i))
    (e : J → I) (v : J → ℝ) (hε : 0 ≤ ε)
    (he : ∀ z ∈ solid ((b:ℝ)+1), |∑ j, v j * (F (e j)).mean z| ≤ ε) (c : Bool) :
    Var[linear X e v c;μ] ≤ (∑ j, |v j|) * (ε * (2*limitBound b)) := by
  rw [←covariance_self (linear_meas hj.meas e v c).aemeasurable,linear_cov hj hi,ite_eq_left rfl,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mul_assoc,←Finset.mul_sum]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (mixed_row hi e v hε he (e i)) (abs_nonneg _)

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowNorm

section PartRowPoint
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem cell_bound (q : I) (y : ℂ) (hy : y ∈ cell n (positions loc) q) :
    ‖y‖ ≤ 9 := by
  have hx := (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (loc q).property.1 (loc q).property.2)
  norm_num at hx
  change dist y (loc q).val ≤ stepSize n at hy
  rw [dist_eq_norm] at hy
  have h1 := step_anti (Nat.zero_le n)
  rw [show stepSize 0 = 1 by simp [stepSize]] at h1
  linarith only [norm_sub_norm_le y (loc q).val,hy,hx,h1]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def cap (y : ℂ) : ℂ := if ‖y‖ ≤ 9 then y else 0

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem cap_bound (y : ℂ) : ‖cap y‖ ≤ 9 := by
  unfold cap
  split
  · assumption
  · norm_num

include g hb in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem single_inside (t : Tag) (y : ℂ) :
    Interior b 120 (single h N t (cap y)) := by
  have hu := (width_le N t).trans (step_small g)
  refine ⟨width N t / 2,half_pos (width_pos _ _),le_rfl,?_,?_,?_,
    fun k _ => h.area_le _ (mul_pos (width_pos _ _) (step_pos k)) (by positivity)⟩
  · intro l hl
    have hl' : l = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
    simp [single,stepSize,hl']
    linarith
  · intro l _
    exact (mul_le_of_le_one_right (width_pos _ _).le
      ((step_anti (Nat.zero_le l)).trans_eq (by simp [stepSize]))).trans
        (hu.trans (by norm_num))
  · change ‖cap y‖ + 2 * (width N t / 2) + 120/4 ≤ (b:ℝ)
    linarith only [hu,cap_bound y,show (40:ℝ) ≤ b by exact_mod_cast hb]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def sensorKey (hb : 40 ≤ b) (t : Tag) (y : ℂ) : Rich.Keys N b B :=
  .inr ⟨_,single_inside g h hb t y⟩

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
abbrev sampleAt (hb : 40 ≤ b) (T : Rich.Universe b h g.start P)
    (t : Tag) (y : ℂ) (c : Bool) :=
  Rich.value T (sensorKey g h hb t y) c

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def fast (N n : ℕ) : Tag := (21*n-N,false)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem fast_size (hn : N ≤ n) : width N (fast N n) = scale n := by
  unfold width fast scale
  simp only [factor,Bool.false_eq_true,ite_false,mul_one,stepSize,←pow_add]
  rw [Nat.sub_add_cancel (by omega : N ≤ 21*n)]

include hb in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem sensor_mean (t : Tag) (y : ℂ) :
    (Rich.probeAt h g.start b (sensorKey g h hb t y)).mean =
    scaled density (cap y) (width N t) :=
  single_mean h N _ _

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowPoint

section PartRowNoise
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable (D : Matched h (g.start.trans_le hn) (positions loc) W M (solid ((b:ℝ)+1)))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def errKey (hb : 40 ≤ b) (q : I) : Option (Fin (D.rows q).size) → Rich.Keys N b B
  | none => .inl (entry loc hn q)
  | some t => sensorKey g h hb (fast N n) ((D.rows q).node t)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def coeff {S : Set ℂ} (A : Formula S) : Option (Fin A.size) → ℝ
  | none => -1
  | some t => A.weight t

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem coeff_norm {S : Set ℂ} (A : Formula S) : (∑ t, |coeff A t|) = 2 := by
  rw [Fintype.sum_option]
  simp only [coeff,abs_neg,abs_one,abs_of_nonneg (A.pos _),A.unit]
  norm_num

include hb in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem err_density (q : I) (z : ℂ) (hz : z ∈ solid ((b:ℝ)+1)) :
    |∑ t, coeff (D.rows q) t * (Rich.probeAt h g.start b (errKey g h loc hn D hb q t)).mean z|
      ≤ rate M n := by
  rw [Fintype.sum_option]
  have hs (t : Fin (D.rows q).size) :
      (Rich.probeAt h g.start b (errKey g h loc hn D hb q (some t))).mean z =
      mollifier (scale n) z ((D.rows q).node t) := by
    rw [errKey,sensor_mean,fast_size hn,cap,ite_eq_left
      (cell_bound loc q _ ((D.rows q).mem t))]
    rfl
  have he : (Rich.probeAt h g.start b (errKey g h loc hn D hb q none)).mean z =
      (profileAt h (g.start.trans_le hn) (positions loc) q).mean z :=
    congrFun (plain_eq h g.start hn (loc q)) z
  simp only [coeff,he,neg_one_mul,hs,neg_add_eq_sub]
  exact D.smooth q z hz

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def noise (hb : 40 ≤ b) (T : Rich.Universe b h g.start P) (c : Bool) (q : I)
    (v : Rich.Space N) :=
  (D.rows q).avg (fun y => sampleAt g h hb T (fast N n) y c v) -
    pick (Rich.originalRead N) (entry loc hn q) c v

include hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem noise_eq (c : Bool) (q : I) :
    noise g h loc hn D hb T c q =
      linear (Rich.combine T.decode) (errKey g h loc hn D hb q) (coeff (D.rows q)) c := by
  funext v
  rw [linear,Fintype.sum_option]
  simp only [coeff,neg_one_mul,neg_add_eq_sub]
  rfl

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem noise_variance (hM : 0 < M) (c : Bool) (q : I) :
    Var[noise g h loc hn D hb T c q;Rich.Law T] ≤ 4 * limitBound b * rate M n := by
  have hp : 0 ≤ rate M n := (mul_pos (by linarith : 0 < M+1) (step_pos _)).le
  rw [noise_eq]
  refine (mixed_variance T.process (Rich.interior g h hb) _ _ hp
    (err_density g h hb loc hn D q) c).trans_eq ?_
  rw [coeff_norm]
  ring

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem noise_mean (c : Bool) (q : I) :
    (∫ v, noise g h loc hn D hb T c q v ∂Rich.Law T) = 0 := by
  rw [noise_eq]
  exact linear_mean T.process _ _ _

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem noise_lp (c : Bool) (q : I) :
    MemLp (noise g h loc hn D hb T c q) 2 (Rich.Law T) := by
  rw [noise_eq]
  exact ((linear_process T.process (fun _ : Unit => errKey g h loc hn D hb q)
    (fun _ => coeff (D.rows q)) (fun _ => c)).hasGaussianLaw_eval ()).memLp_two

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowNoise

section PartExpPeak
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror.Envelope
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {a L d v : ℝ} {Y : I → Ω → ℝ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def charge (a x : ℝ) := Real.exp (a⁻¹ * x) + Real.exp ((-a⁻¹) * x)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem charge_pos (a x : ℝ) : 0 ≤ charge a x := by unfold charge; positivity

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem single (ha : 0 < a) (d x : ℝ) :
    |x| ≤ a * (d + charge a x / Real.exp d) := by
  rw [←div_le_iff₀' ha,div_eq_inv_mul]
  have h : Real.exp (a⁻¹ * |x|) ≤ charge a x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx,mul_neg,←neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have he := Real.add_one_le_exp (a⁻¹ * |x|-d)
  rw [Real.exp_sub] at he
  linarith only [he,div_le_div_of_nonneg_right h (Real.exp_pos d).le]

omit [IsProbabilityMeasure μ] in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem exp_integral (hg : HasGaussianLaw X μ) (hc : (∫ z, X z ∂μ) = 0) (t : ℝ) :
    Integrable (fun z => Real.exp (t * X z)) μ ∧
    (∫ z, Real.exp (t * X z) ∂μ) = Real.exp (Var[X;μ] * t^2 / 2) := by
  have he := mgf_gaussianReal (HasLaw.mk hg.aemeasurable hg.map_eq_gaussianReal) t
  rw [hc,zero_mul,zero_add,Real.coe_toNNReal _ (variance_nonneg _ _)] at he
  refine ⟨?_,he⟩
  by_contra ht
  exact (Real.exp_pos _).ne ((integral_undef ht).symm.trans he)

omit [IsProbabilityMeasure μ] in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem charge_integral (ha : 0 < a) (hg : HasGaussianLaw X μ)
    (hc : (∫ z, X z ∂μ) = 0) (hv : Var[X;μ] ≤ a^2) :
    Integrable (fun z => charge a (X z)) μ ∧
    (∫ z, charge a (X z) ∂μ) ≤ 2 * Real.exp (1/2) := by
  obtain ⟨hi,he⟩ := exp_integral hg hc a⁻¹
  obtain ⟨hj,hf⟩ := exp_integral hg hc (-a⁻¹)
  refine ⟨hi.add hj,?_⟩
  unfold charge
  rw [integral_add hi hj,he,hf,neg_sq,←two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [inv_pow,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by simpa using hv)) (by norm_num)

end PeresOne.Lattice.Mirror.Envelope
end
end PartExpPeak

section PartExpSum
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror.Envelope
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {a L d v : ℝ} {Y : I → Ω → ℝ}

variable [Fintype I]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def price (Y : I → Ω → ℝ) (a d : ℝ) (z : Ω) :=
  a * (d + (∑ i, charge a (Y i z)) / Real.exp d)

omit [MeasurableSpace Ω] in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem price_pos (ha : 0 ≤ a) (hd : 0 ≤ d) (Y : I → Ω → ℝ) (z : Ω) :
    0 ≤ price Y a d z := mul_nonneg ha (add_nonneg hd
      (div_nonneg (sum_nonneg fun _ _ => charge_pos _ _) (Real.exp_pos _).le))

omit [MeasurableSpace Ω] in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem price_bound (ha : 0 < a) (d : ℝ) (Y : I → Ω → ℝ) (z : Ω) (i : I) :
    |Y i z| ≤ price Y a d z :=
  (single ha d _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun i => charge a (Y i z))
        (fun _ _ => charge_pos _ _) (mem_univ i)) (Real.exp_pos d).le)) ha.le)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem expected (ha : 0 < a) (hd : (Fintype.card I : ℝ) ≤ Real.exp d)
    (hg : ∀ i, HasGaussianLaw (Y i) μ) (hc : ∀ i, (∫ z, Y i z ∂μ) = 0)
    (hv : ∀ i, Var[Y i;μ] ≤ a^2) :
    Integrable (price Y a d) μ ∧ (∫ z, price Y a d z ∂μ) ≤ a * (d + 2 * Real.exp (1/2)) := by
  have he (i) := charge_integral ha (hg i) (hc i) (hv i)
  have hi : Integrable (fun z => ∑ i, charge a (Y i z)) μ :=
    integrable_finsetSum _ (fun i _ => (he i).1)
  refine ⟨((integrable_const d).add (hi.div_const (Real.exp d))).const_mul a,?_⟩
  unfold price
  rw [integral_const_mul,integral_add (integrable_const d) (hi.div_const _),integral_div,
    integral_finsetSum _ (fun i _ => (he i).1)]
  simp only [integral_const,probReal_univ,one_smul]
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply add_le_add le_rfl
  rw [div_le_iff₀ (Real.exp_pos d)]
  refine (Finset.sum_le_sum (fun i _ => (he i).2)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm (2 * _)]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

end PeresOne.Lattice.Mirror.Envelope
end
end PartExpSum

section PartExpLimit
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror.Envelope
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {a L d v : ℝ} {Y : I → Ω → ℝ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def level (C D : ℝ) (n : ℕ) := Real.log C + n * Real.log D
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def ceiling (L C D r : ℝ) (n : ℕ) := L * r^n * (level C D n + 2 * Real.exp (1/2))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem level_nonneg {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (n : ℕ) :
    0 ≤ level C D n := add_nonneg (Real.log_nonneg hC) (mul_nonneg (by positivity) (Real.log_nonneg hD))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem level_exp {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (n : ℕ) :
    Real.exp (level C D n) = C * D^n := by
  rw [level,Real.exp_add,Real.exp_log (by linarith : 0 < C),Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < D)]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem decay (L C D : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (ceiling L C D r) atTop (𝓝 0) := by
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul
    (L * (Real.log C + 2 * Real.exp (1/2)))
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr').const_mul
    (L * Real.log D)
  simpa only [mul_zero,add_zero] using (he.add ht).congr
    (f₂ := ceiling L C D r) fun n => by unfold ceiling level; ring

variable [Fintype I] {C D r : ℝ} {n : ℕ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
structure Bound (μ : Measure Ω) (Y : I → Ω → ℝ) (a : ℝ) where
  cost : Ω → ℝ
  int : Integrable cost μ
  pos : ∀ z, 0 ≤ cost z
  le : ∀ z i, |Y i z| ≤ cost z
  bill : (∫ z, cost z ∂μ) ≤ a

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def maximum (hL : 0 < L) (hC : 1 ≤ C) (hD : 1 ≤ D) (hr : 0 < r)
    (hs : (Fintype.card I : ℝ) ≤ C * D^n)
    (hg : ∀ i, HasGaussianLaw (Y i) μ) (hc : ∀ i, (∫ z, Y i z ∂μ) = 0)
    (hv : ∀ i, Var[Y i;μ] ≤ (L * r^n)^2) :
    Bound μ Y (ceiling L C D r n) :=
  let ht := expected (by positivity : 0 < L*r^n) (hs.trans_eq (level_exp hC hD n).symm)
    hg hc hv
  ⟨_,ht.1,price_pos (by positivity) (level_nonneg hC hD n) _,
    price_bound (by positivity) _ _,ht.2⟩

end PeresOne.Lattice.Mirror.Envelope
end
end PartExpLimit

section PartNoiseMax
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable (D : Matched h (g.start.trans_le hn) (positions loc) W M (solid ((b:ℝ)+1)))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def amplitude (b : ℕ) (M : ℝ) := 4 * limitBound b * (M+1) + 1
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def ratio := (1/2:ℝ)^6

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem amplitude_pos (b : ℕ) (hM : 0 < M) : 0 < amplitude b M := by
  unfold amplitude limitBound
  positivity

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem rate_bound (b : ℕ) (hM : 0 < M) (n : ℕ) :
    4 * limitBound b * rate M n ≤ (amplitude b M * ratio ^ n)^2 := by
  let L := 4 * limitBound b * (M+1)
  have he : stepSize (12*n) = (ratio^n)^2 := by
    unfold stepSize ratio
    rw [←pow_mul,←pow_mul,show 6*(n*2) = 12*n by omega]
  have hl : 0 ≤ L := by unfold L limitBound; positivity
  have ht : L ≤ (L+1)^2 := by nlinarith [sq_nonneg L]
  rw [rate,he,←mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem decay (b : ℕ) (M C K : ℝ) :
    Tendsto (Envelope.ceiling (amplitude b M) C K ratio) atTop (𝓝 0) :=
  Envelope.decay _ _ _ (by norm_num [ratio]) (by norm_num [ratio])

include hb in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem noise_gaussian (c : Bool) (q : I) :
    HasGaussianLaw (noise g h loc hn D hb T c q) (Rich.Law T) := by
  rw [noise_eq]
  exact (linear_process T.process (fun _ : Unit => errKey g h loc hn D hb q)
    (fun _ => coeff (D.rows q)) (fun _ => c)).hasGaussianLaw_eval ()

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def noise_bound [Fintype I] {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hsize : (Fintype.card I : ℝ) ≤ C * K^n) (hM : 0 < M) (c : Bool) :
    Envelope.Bound (Rich.Law T) (noise g h loc hn D hb T c)
      (Envelope.ceiling (amplitude b M) C K ratio n) :=
  Envelope.maximum (amplitude_pos b hM) hC hK (by norm_num [ratio]) hsize
    (noise_gaussian g h hb T loc hn D c) (noise_mean g h hb T loc hn D c)
      (fun i => (noise_variance g h hb T loc hn D hM c i).trans (rate_bound b hM n))

end Averaging
end Center
end PeresOne.Lattice
end
end PartNoiseMax
end ArchiveGridNoise

section ArchiveMultiplicationError
section PartRowUniqueness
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem orthogonal (hg : IsGaussianProcess V μ) (h₁ : MemLp Y₁ 2 μ)
    (h₂ : Combo V Y₂) (he : ∀ i, cov[Y₁,V i;μ] = 0) : cov[Y₁,Y₂;μ] = 0 := by
  obtain ⟨s,L,hs⟩ := h₂
  obtain ⟨v,hv⟩ := Local.Shift.linear_form L
  have eq : Y₂ = ∑ i : s, v i • V i.val := by
    funext z
    rw [hs,hv]
    simp [Finset.sum_apply,mul_comm]
  rw [eq,covariance_sum_right
    (fun i => (hg.hasGaussianLaw_eval i.val).memLp_two.const_smul (v i)) h₁]
  exact sum_eq_zero fun i _ => by rw [covariance_smul_right,he,mul_zero]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem determined (hg : IsGaussianProcess V μ) (hz : ∀ i, (∫ z, V i z ∂μ) = 0)
    (h₁ : Combo V Y₁) (h₂ : Combo V Y₂)
    (he : ∀ i, cov[Y₁,V i;μ] = cov[Y₂,V i;μ]) : Y₁ =ᵐ[μ] Y₂ := by
  have hm := h₁.sub h₂
  have hl := hm.lp hg
  have h0 : Var[Y₁-Y₂;μ] = 0 := by
    rw [←covariance_self hl.aemeasurable]
    apply orthogonal hg hl hm
    intro i
    rw [covariance_sub_left (h₁.lp hg) (h₂.lp hg) (hg.hasGaussianLaw_eval i).memLp_two,
      he,sub_self]
  filter_upwards [ae_eq_integral_of_variance_eq_zero hl h0] with z h
  exact sub_eq_zero.mp (h.trans (hm.centered hg hz))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem same (y₁ y₂ : Rich.Space N → ℝ)
    (h₁ : Combo (Rich.raw g h T) y₁) (h₂ : Combo (Rich.raw g h T) y₂)
    (he : ∀ p d, cov[y₁,Rich.value T p d;Rich.Law T] =
      cov[y₂,Rich.value T p d;Rich.Law T]) :
    y₁ =ᵐ[Rich.Law T] y₂ :=
  determined (atom_process T.process) (fun _ => pick_centered T.process _ _)
    h₁ h₂ (fun i => he i.1 i.2)

include hb in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem sample_cov (c d : Bool) (t : Tag) (y : ℂ) (p : Rich.Keys N b B) :
    cov[sampleAt g h hb T t y c,Rich.value T p d;Rich.Law T] =
    if c = d then Sine.green ((b:ℝ)+1) (scaled density (cap y) (width N t))
      (Rich.probeAt h g.start b p).mean else 0 := by
  rw [sampleAt,Rich.cov g h hb,greenMatrix,sensor_mean]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem value_combo (p : Rich.Keys N b B) (d : Bool) :
    Combo (Rich.raw g h T) (Rich.value T p d) := Combo.atom (Rich.raw g h T) (p,d)

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowUniqueness

section PartRowGap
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem domain_cap (x : Domain 4) : cap x.val = x.val := by
  have hx := (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add x.property.1 x.property.2)
  norm_num at hx
  exact ite_eq_left (hx.trans (by norm_num : (8:ℝ) ≤ 9))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem gap_solved (i l : Tag) (y : ℂ)
    (hf : Bump (gapPot (width N i) (width N l) y)) (hb : 40 ≤ b) :
    Solves b (gapPot (width N i) (width N l) y) (scaled density y (width N i))
      (scaled density y (width N l)) := by
  refine ⟨hf.smooth,fun z hz => ?_,fun z => ?_⟩
  · have hh : ‖z‖ ≤ 10 := le_of_not_gt fun h => hz (hf.vanish z h)
    linarith only [hh,show (40:ℝ) ≤ b by exact_mod_cast hb]
  · unfold gapPot
    rw [←pot_eq (width_pos _ _),←pot_eq (width_pos _ _),
      lap_sub (pot_c _ _) (pot_c _ _)]
    ring

include hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem read_eq (x : Domain 4) (t : Tag) (c : Bool) :
    sampleAt g h hb T t x.val c =ᵐ[Rich.Law T] point (Rich.originalRead N) c x t := by
  let k : Rich.Keys N b B := Sum.inl (Sum.inr (t,x))
  apply same g h T _ _ (value_combo g h T _ _) (value_combo g h T k c)
  intro p d
  rw [sample_cov,domain_cap,Rich.cov g h hb,greenMatrix]
  have he : (Rich.probeAt h g.start b k).mean = scaled density x.val (width N t) :=
    single_mean h N _ _
  rw [he]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem sample_difference (c : Bool) (i l : Tag) (y : ℂ) (hy : ‖y‖ ≤ 9)
    (hf : Bump (gapPot (width N i) (width N l) y)) :
    Rich.force g h hb T (gapPot (width N i) (width N l) y) c =ᵐ[Rich.Law T]
      sampleAt g h hb T i y c - sampleAt g h hb T l y c := by
  have he (t : Tag) : (Rich.probeAt h g.start b (sensorKey g h hb t y)).mean =
      scaled density y (width N t) := by rw [sensor_mean,cap,ite_eq_left hy]
  have hh (t : Tag) := value_combo g h T (sensorKey g h hb t y) c
  apply same g h T _ _ (Rich.force_combo g h hb T _ _) ((hh i).sub (hh l))
  intro p d
  rw [Rich.force_cov g h hb T p hf,covariance_sub_left
    ((hh i).lp (atom_process T.process)) ((hh l).lp (atom_process T.process))
    (pick_lp T.process _ _),Rich.cov g h hb,Rich.cov g h hb]
  split
  · have ht := gap_solved i l y hf hb
    rw [←he i,←he l] at ht
    exact (ht.interior_response (Rich.interior g h hb _) (Rich.interior g h hb _)
      (Rich.interior g h hb _)).symm
  · exact (sub_self _).symm

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem sample_solved (i l : Tag) (y : ℂ) :
    Solves b (gapPot (width N i) (width N l) (cap y))
      (Rich.probeAt h g.start b (sensorKey g h hb i y)).mean
      (Rich.probeAt h g.start b (sensorKey g h hb l y)).mean := by
  rw [sensor_mean,sensor_mean]
  refine gap_solved _ _ _ ⟨gap_smooth _ _ _,?_⟩ hb
  intro z hz
  have hu := norm_sub_norm_le z (cap y)
  exact gap_zero (width_pos _ _) (width_pos _ _)
    (by linarith only [hu,hz,cap_bound y,width_le N i,step_small g])
    (by linarith only [hu,hz,cap_bound y,width_le N l,step_small g])

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowGap

section PartRowHeights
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def baseline (b N : ℕ) (B : ℝ) := B / (stepSize N)^2 * limitBound b
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def high (b N : ℕ) (B : ℝ) := baseline b N B + walkStep * 21

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem high_pos (b N : ℕ) (hB : 0 < B) : 0 < high b N B := by
  have := walkStep_pos
  have := step_pos N
  unfold high baseline limitBound
  positivity

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem gap_le_height {t : Tag} (ht : 0 < t.1) (x z : ℂ)
    (hz : scaled density x (width N t) z ≠ 0) :
    gapPot (width N t) (width N start) x z ≤ walkStep * t.1 + offsetAt t.2 := by
  rw [gapPot,in_disk (i := start) ht hz,start_size,←profile_center]
  exact sub_le_sub (highest _ _) le_rfl

include hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem coarse_bound (t : Tag) (y : ℂ) :
    let V := Rich.probeAt h g.start b (sensorKey g h hb t y)
    let U := Rich.probeAt h g.start b (sensorKey g h hb start y)
    Sine.green ((b:ℝ)+1) U.mean V.mean ≤ baseline b N B := by
  intro V U
  have hi := Rich.interior g h hb (sensorKey g h hb t y)
  have hj := Rich.interior g h hb (sensorKey g h hb start y)
  have he (z : ℂ) : |U.mean z| ≤ B / stepSize N ^ 2 := by
    rw [abs_of_nonneg (U.mean_nonneg z)]
    unfold U
    rw [sensor_mean,start_size,scaled]
    exact div_le_div_of_nonneg_right (h.height _) (sq_nonneg _)
  have hm : (∫ z, V.mean z) = 1 := by
    unfold V
    rw [sensor_mean,h.scaled_mass _ (width_pos _ _)]
  rw [symmetric hj hi]
  have hB := h.positive
  exact (le_abs_self _).trans ((Rich.green_mass hi hj (by positivity) he).trans_eq
    (by rw [hm,mul_one]; rfl))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem sample_variance (t : Tag) (ht : 0 < t.1) (y : ℂ) (c : Bool) :
    Var[sampleAt g h hb T t y c;Rich.Law T] ≤
      baseline b N B + (walkStep * t.1 + offsetAt t.2) := by
  let k := sensorKey g h hb t y
  let l := sensorKey g h hb start y
  let V := Rich.probeAt h g.start b k
  let C := walkStep * t.1 + offsetAt t.2
  let f := gapPot (width N t) (width N start) (cap y)
  have hi := Rich.interior g h hb k
  have hu := Rich.interior g h hb l
  have hn : (∫ z, V.mean z) = 1 := by
    unfold V k
    rw [sensor_mean,h.scaled_mass _ (width_pos _ _)]
  have he : (∫ z, f z * V.mean z) ≤ C := by
    have hm (z : ℂ) : f z * V.mean z ≤ C * V.mean z := by
      by_cases hz : V.mean z = 0
      · simp [hz]
      have hv := V.mean_nonneg z
      unfold V k at hz
      rw [sensor_mean] at hz
      exact mul_le_mul_of_nonneg_right (gap_le_height ht _ _ hz) hv
    refine (integral_mono (integrable_effect hi (gap_smooth _ _ _).continuous)
      ((int_of_one hn).const_mul C) hm).trans_eq ?_
    rw [integral_const_mul,hn,mul_one]
  have hh := (sample_solved g h hb t start y).interior_response hi hu hi
  rw [←covariance_self (pick_lp T.process k c).aemeasurable,Rich.cov g h hb,
    ite_eq_left rfl,greenMatrix]
  exact (sub_le_iff_le_add'.mp (hh.trans_le he)).trans
    (add_le_add (coarse_bound g h hb t y) le_rfl)

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowHeights

section PartRowMotion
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def movePrice (b N : ℕ) (M : ℝ) (t : Tag) :=
  M / (width N t)^3 * (4 * limitBound b)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem move_nonneg (b N : ℕ) (hM : 0 < M) (t : Tag) :
    0 ≤ movePrice b N M t := by
  have ht := width_pos N t
  unfold movePrice limitBound
  positivity

include hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem fast_variance (hn : N ≤ n) (y : ℂ) (c : Bool) :
    Var[sampleAt g h hb T (fast N n) y c;Rich.Law T] ≤ high b N B * n := by
  have hn' := g.start.trans_le hn
  have ht : 0 < (fast N n).1 := by unfold fast; omega
  refine (sample_variance g h hb T _ ht y c).trans ?_
  have hB := h.positive
  have hv : 0 ≤ baseline b N B := by unfold baseline limitBound; positivity
  have hm := le_mul_of_one_le_right hv (show 1 ≤ (n:ℝ) by exact_mod_cast hn')
  have hk : ((fast N n).1:ℝ) ≤ 21*(n:ℝ) := by
    exact_mod_cast (show (fast N n).1 ≤ 21*n by unfold fast; omega)
  have he := mul_le_mul_of_nonneg_left hk walkStep_pos.le
  rw [show (fast N n).2 = false from rfl,offsetAt_zero,high]
  linarith only [hm,he]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem motion_variance (hl : Regular density M) (t : Tag) (c : Bool)
    (x : Domain 4) (y : ℂ) (hy : ‖y‖ ≤ 9) :
    Var[sampleAt g h hb T t y c - sampleAt g h hb T t x.val c;Rich.Law T] ≤
      movePrice b N M t * dist y x.val := by
  let k := sensorKey g h hb t y
  let l := sensorKey g h hb t x.val
  let F := Rich.probeAt h g.start b
  have hp := width_pos N t
  have hm := hl.1
  have he : dist (Rich.restricted b (F k)) (Rich.restricted b (F l)) ≤
      M * dist y x.val / (width N t)^3 := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro z
    change dist ((F k).mean z.val) ((F l).mean z.val) ≤ _
    unfold F k l
    rw [Real.dist_eq,sensor_mean,sensor_mean,domain_cap,cap,ite_eq_left hy]
    exact scaled_diff hl hp y x.val z.val
  refine (Rich.variance_bound T.process (Rich.interior g h hb) k l c).trans ?_
  refine (mul_le_mul_of_nonneg_right he (by unfold limitBound; positivity)).trans_eq ?_
  unfold movePrice
  ring

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowMotion

section PartRowAverages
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem plus_var (h₁ : MemLp Y₁ 2 μ) (h₂ : MemLp Y₂ 2 μ) :
    Var[Y₁ + Y₂;μ] ≤ 2 * Var[Y₁;μ] + 2 * Var[Y₂;μ] := by
  have he := variance_nonneg (Y₁ - Y₂) μ
  rw [variance_add h₁ h₂]
  rw [variance_sub h₁ h₂] at he
  linarith only [he]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem minus_var (h₁ : MemLp Y₁ 2 μ) (h₂ : MemLp Y₂ 2 μ) :
    Var[Y₁ - Y₂;μ] ≤ 2 * Var[Y₁;μ] + 2 * Var[Y₂;μ] := by
  have he := variance_nonneg (Y₁ + Y₂) μ
  rw [variance_sub h₁ h₂]
  rw [variance_add h₁ h₂] at he
  linarith only [he]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem cov_cap (h₁ : MemLp Y₁ 2 μ) (h₂ : MemLp Y₂ 2 μ)
    (hu : Var[Y₁;μ] ≤ ε) (hv : Var[Y₂;μ] ≤ ε) : cov[Y₁,Y₂;μ] ≤ ε := by
  have he := variance_nonneg (Y₁ - Y₂) μ
  rw [variance_sub h₁ h₂] at he
  linarith only [he,hu,hv]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def mixRow (D : Formula S) (Y : ℂ → Ω → ℝ) :=
  ∑ t, D.weight t • Y (D.node t)

omit [MeasurableSpace Ω] in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem mixRow_apply (D : Formula S) (Y : ℂ → Ω → ℝ) (z : Ω) :
    mixRow D Y z = D.avg (fun y => Y y z) := by
  simp only [mixRow,Formula.avg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit [MeasurableSpace Ω] in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem mix_combo (D : Formula S) {Y : ℂ → Ω → ℝ} (he : ∀ y ∈ S, Combo V (Y y)) :
    Combo V (mixRow D Y) :=
  Combo.sum _ fun t _ => (he _ (D.mem t)).smul _

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem mix_bound (D : Formula S) {Y : ℂ → Ω → ℝ}
    (hi : ∀ y ∈ S, MemLp (Y y) 2 μ) (hv : ∀ y ∈ S, Var[Y y;μ] ≤ ε) :
    Var[mixRow D Y;μ] ≤ ε := by
  rw [mixRow,variance_sum (fun t => (hi _ (D.mem t)).const_smul _)]
  calc
    _ ≤ ∑ t, ∑ u, D.weight t * (D.weight u * ε) := by
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => ?_
      rw [covariance_smul_left,covariance_smul_right]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (cov_cap (hi _ (D.mem t)) (hi _ (D.mem u)) (hv _ (D.mem t)) (hv _ (D.mem u)))
          (D.pos u)) (D.pos t)
    _ = ε := by simp only [←Finset.mul_sum,←Finset.sum_mul,D.unit,one_mul]

end Averaging
end Center
end PeresOne.Lattice
end
end PartRowAverages

section PartWeightRegular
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
variable {L : ℝ} {Z₀ : Rich.Space N → ℝ} {z : Domain 4}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
structure SmoothWeight (w : ℂ → ℝ) (L : ℝ) : Prop where
  lip : Regular w L
  bound : ∀ z, |w z| ≤ L

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem Weight.regular (hw : Weight N j x w) : ∃ L, SmoothWeight w L := by
  have hc : ContDiff ℝ 1 w := hw.smooth.of_le (by norm_num)
  have hs := hw.bump.compact
  obtain ⟨K,hK⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨M,hM⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  refine ⟨max (max 1 K) M,⟨lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans (le_max_left _ _)),fun x y => ?_⟩,fun z => ?_⟩
  · rw [←Real.norm_eq_abs,dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hc.differentiable one_ne_zero z) (fun z _ => (hM z).trans (le_max_right _ M))
      (convex_univ) (Set.mem_univ y) (Set.mem_univ x)
  · rw [←Real.norm_eq_abs]
    exact (hK z).trans ((le_max_right _ _).trans (le_max_left _ _))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem shrink (n : ℕ) : (n:ℝ) * stepSize n ≤ 1 := by
  have he : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact (mul_le_mul_of_nonneg_right he (step_pos n).le).trans_eq
    ((mul_comm _ _).trans (step_scale n))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem scaled_square {e C V : ℝ} (hC : 0 ≤ C)
    (hV : 0 ≤ V) (he : |e| ≤ L * stepSize n) (hv : V ≤ C * n) :
    e^2 * V ≤ L^2 * C * stepSize n := by
  have hh : e^2 ≤ (L * stepSize n)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have ht := mul_le_mul_of_nonneg_left (shrink n)
    (show 0 ≤ L^2 * C * stepSize n from mul_nonneg (mul_nonneg (sq_nonneg _) hC) (step_pos _).le)
  refine (mul_le_mul hh hv hV (sq_nonneg _)).trans ?_
  linarith only [ht]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def slowPrice (b N : ℕ) (B : ℝ) (t : Tag) :=
  baseline b N B + (walkStep * t.1 + offsetAt t.2)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem slow_pos (b N : ℕ) (hB : 0 < B) (t : Tag) : 0 ≤ slowPrice b N B t := by
  have he : 0 ≤ offsetAt t.2 := by
    cases t.2
    · exact offsetAt_zero.ge
    · exact offsetAt_pos.le
  have h₁ := walkStep_pos
  have h₂ := step_pos N
  unfold slowPrice baseline limitBound
  positivity

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def velocity (b N : ℕ) (B : ℝ) (t : Tag) (C : ℝ) :=
  4 * high b N B + 4 * slowPrice b N B t + 2 * C

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem velocity_nn (b N : ℕ) (hB : 0 < B) (t : Tag) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ velocity b N B t C := by
  unfold velocity
  have := high_pos b N hB
  have := slow_pos b N hB t
  positivity

end Averaging
end Center
end PeresOne.Lattice
end
end PartWeightRegular

section PartWeightMotion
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
variable {L : ℝ} {Z₀ : Rich.Space N → ℝ} {z : Domain 4}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def impulse (t : Tag) (n : ℕ) (Z₀ : Rich.Space N → ℝ) (c : Bool) (y : ℂ) :=
  sampleAt g h hb T (fast N n) y c - sampleAt g h hb T t y c + Z₀

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def drift (w : ℂ → ℝ) (t : Tag) (n : ℕ) (Z₀ : Rich.Space N → ℝ)
    (c : Bool) (z : Domain 4) (y : ℂ) :=
  (w y - w z.val) • impulse g h hb T t n Z₀ c y -
    w z.val • (sampleAt g h hb T t y c - sampleAt g h hb T t z.val c)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def driftCost (b N : ℕ) (B M L : ℝ) (t : Tag) (C : ℝ) :=
  2 * L^2 * velocity b N B t C + 2 * L^2 * movePrice b N M t

include hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem sensor_combo (t : Tag) (y : ℂ) (c : Bool) :
    Combo (Rich.raw g h T) (sampleAt g h hb T t y c) :=
  value_combo g h T _ _

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem sensor_lp (t : Tag) (y : ℂ) (c : Bool) :
    MemLp (sampleAt g h hb T t y c) 2 (Rich.Law T) :=
  pick_lp T.process _ _

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem impulse_combo (hZ : Combo (Rich.raw g h T) Z₀) (t : Tag) (n : ℕ) (c : Bool) (y : ℂ) :
    Combo (Rich.raw g h T) (impulse g h hb T t n Z₀ c y) :=
  ((sensor_combo g h hb T _ _ _).sub (sensor_combo g h hb T _ _ _)).add hZ

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem drift_combo (hZ : Combo (Rich.raw g h T) Z₀) (w : ℂ → ℝ)
    (t : Tag) (n : ℕ) (c : Bool) (z : Domain 4) (y : ℂ) :
    Combo (Rich.raw g h T) (drift g h hb T w t n Z₀ c z y) :=
  ((impulse_combo g h hb T hZ _ _ _ _).smul _).sub
    (((sensor_combo g h hb T _ _ _).sub (sensor_combo g h hb T _ _ _)).smul _)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem impulse_variance (hn : N ≤ n) (hZ : Combo (Rich.raw g h T) Z₀)
    (ht : 0 < t.1) (c : Bool) (y : ℂ) :
    Var[impulse g h hb T t n Z₀ c y;Rich.Law T] ≤
      velocity b N B t Var[Z₀;Rich.Law T] * n := by
  have hf := sensor_lp g h hb T (fast N n) y c
  have hs := sensor_lp g h hb T t y c
  have hv := hZ.lp (atom_process T.process)
  have he := plus_var (hf.sub hs) hv
  have hu := minus_var hf hs
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast g.start.trans_le hn
  have hl := (sample_variance g h hb T t ht y c).trans
    (le_mul_of_one_le_right (slow_pos b N h.positive t) hx)
  have hz := le_mul_of_one_le_right (variance_nonneg Z₀ (Rich.Law T)) hx
  unfold impulse velocity slowPrice
  linarith only [he,hu,hl,hz,fast_variance g h hb T hn y c]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem drift_variance (hn : N ≤ n) (hl : Regular density M) (hw : SmoothWeight w L)
    (hZ : Combo (Rich.raw g h T) Z₀) (ht : 0 < t.1) (c : Bool)
    (z : Domain 4) (y : ℂ) (hy : ‖y‖ ≤ 9) (hy' : dist y z.val ≤ stepSize n) :
    Var[drift g h hb T w t n Z₀ c z y;Rich.Law T] ≤
      driftCost b N B M L t Var[Z₀;Rich.Law T] * stepSize n := by
  have hi := (impulse_combo g h hb T hZ t n c y).lp (atom_process T.process)
  have hm := (sensor_lp g h hb T t y c).sub (sensor_lp g h hb T t z.val c)
  have h₁ := scaled_square (velocity_nn b N h.positive t (variance_nonneg Z₀ (Rich.Law T)))
    (variance_nonneg _ _) ((hw.lip.2 y z.val).trans (mul_le_mul_of_nonneg_left hy' hw.lip.1.le))
    (impulse_variance g h hb T hn hZ ht c y)
  have h₂ : w z.val ^ 2 ≤ L ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw.bound z.val) 2
  have h₃ := (motion_variance g h hb T hl t c z y hy).trans
    (mul_le_mul_of_nonneg_left hy' (move_nonneg b N hl.1 t))
  have h₄ := mul_le_mul h₂ h₃ (variance_nonneg _ _) (sq_nonneg _)
  unfold drift driftCost
  refine (minus_var (hi.const_smul _) (hm.const_smul _)).trans ?_
  rw [variance_smul,variance_smul]
  linarith only [h₁,h₄]

end Averaging
end Center
end PeresOne.Lattice
end
end PartWeightMotion

section PartWeightError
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
variable {L : ℝ} {Z₀ : Rich.Space N → ℝ} {z : Domain 4}

variable (D : Matched h (g.start.trans_le hn) (positions loc) W M (solid ((b:ℝ)+1)))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def mismatch (w : ℂ → ℝ) (t : Tag) (Z₀ : Rich.Space N → ℝ) (c : Bool) (q : I) :=
  w (loc q).val • noise g h loc hn D hb T c q +
    mixRow (D.rows q) (drift g h hb T w t n Z₀ c (loc q))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def errorCost (b N : ℕ) (B M L : ℝ) (t : Tag) (C : ℝ) :=
  2 * L^2 * (4 * limitBound b * (M+1)) + 2 * driftCost b N B M L t C

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem errorCost_pos (b N : ℕ) (hB : 0 < B) (hM : 0 < M) (L : ℝ) (t : Tag)
    {C : ℝ} (hC : 0 ≤ C) : 0 ≤ errorCost b N B M L t C := by
  have ht := velocity_nn b N hB t hC
  have hm := move_nonneg b N hM t
  unfold errorCost driftCost limitBound
  positivity

include hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem noise_combo (c : Bool) (q : I) :
    Combo (Rich.raw g h T) (noise g h loc hn D hb T c q) := by
  have he := mix_combo (Y := fun y => sampleAt g h hb T (fast N n) y c)
    (D.rows q) (fun y _ => sensor_combo g h hb T _ y c)
  have hc := he.sub (value_combo g h T (.inl (entry loc hn q)) c)
  convert hc using 1
  funext v
  rw [Pi.sub_apply,mixRow_apply]
  rfl

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem mismatch_combo (w : ℂ → ℝ) (t : Tag) (hZ : Combo (Rich.raw g h T) Z₀)
    (c : Bool) (q : I) :
    Combo (Rich.raw g h T) (mismatch g h hb T loc hn D w t Z₀ c q) :=
  ((noise_combo g h hb T loc hn D c q).smul _).add
    (mix_combo (D.rows q) (fun y _ => drift_combo g h hb T hZ _ _ _ _ _ y))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem mismatch_var (hl : Regular density M) (hw : SmoothWeight w L)
    (hZ : Combo (Rich.raw g h T) Z₀) (ht : 0 < t.1) (c : Bool) (q : I) :
    Var[mismatch g h hb T loc hn D w t Z₀ c q;Rich.Law T] ≤
      errorCost b N B M L t Var[Z₀;Rich.Law T] * stepSize n := by
  let f := drift g h hb T w t n Z₀ c (loc q)
  have he (y) : Combo (Rich.raw g h T) (f y) := drift_combo g h hb T hZ _ _ _ _ _ y
  have hg := atom_process T.process
  have hi := (mix_combo (D.rows q) (Y := f) fun y _ => he y).lp hg
  have h₁ := mix_bound (D.rows q) (Y := f) (fun y _ => (he y).lp hg)
    (fun y hy => drift_variance g h hb T hn hl hw hZ ht c (loc q) y
      (cell_bound loc q y hy) hy)
  have hz : w (loc q).val ^ 2 ≤ L ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw.bound (loc q).val) 2
  have hM := hl.1
  have h₂ := (noise_variance g h hb T loc hn D hM c q).trans
    (show 4 * limitBound b * rate M n ≤ 4 * limitBound b * (M+1) * stepSize n from by
      rw [rate,←mul_assoc]
      exact mul_le_mul_of_nonneg_left (step_anti (by omega)) (by unfold limitBound; positivity))
  have h₃ := mul_le_mul hz h₂ (variance_nonneg _ _) (sq_nonneg _)
  unfold mismatch errorCost
  refine (plus_var ((noise_lp g h hb T loc hn D c q).const_smul _) hi).trans ?_
  rw [variance_smul]
  linarith only [h₁,h₃]

end Averaging
end Center
end PeresOne.Lattice
end
end PartWeightError

section PartWeightLimit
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
variable {L : ℝ} {Z₀ : Rich.Space N → ℝ} {z : Domain 4}

variable (D : Matched h (g.start.trans_le hn) (positions loc) W M (solid ((b:ℝ)+1)))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def shrinkRatio := Real.sqrt (1/2)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem shrink_pos : 0 < shrinkRatio := by unfold shrinkRatio; positivity

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem shrink_lt : shrinkRatio < 1 := by
  have hh : shrinkRatio^2 = 1/2 := Real.sq_sqrt (by norm_num)
  nlinarith

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem shrink_sq (n : ℕ) : (shrinkRatio^n)^2 = stepSize n := by
  rw [←pow_mul,mul_comm n,pow_mul,shrinkRatio,Real.sq_sqrt (by norm_num)]
  rfl

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem maximum_cost {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    C * stepSize n ≤ ((C+1) * shrinkRatio ^ n)^2 := by
  rw [mul_pow,shrink_sq]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (step_pos n).le

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem small_error (F C K : ℝ) :
    Tendsto (Envelope.ceiling (F+1) C K shrinkRatio) atTop (𝓝 0) :=
  Envelope.decay _ _ _ shrink_pos.le shrink_lt

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def uniform_error [Fintype I] {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hsize : (Fintype.card I : ℝ) ≤ C * K^n) (hl : Regular density M)
    (hw : SmoothWeight w L) (hZ : Combo (Rich.raw g h T) Z₀) (ht : 0 < t.1) (c : Bool) :
    Envelope.Bound (Rich.Law T) (mismatch g h hb T loc hn D w t Z₀ c)
      (Envelope.ceiling (errorCost b N B M L t Var[Z₀;Rich.Law T] + 1) C K shrinkRatio n) := by
  have hc := errorCost_pos b N h.positive hl.1 L t (variance_nonneg Z₀ (Rich.Law T))
  have hg := atom_process T.process
  have he := mismatch_combo g h hb T loc hn D w t hZ c
  have hv := Combo.gaussian hg he
  exact Envelope.maximum (add_pos_of_nonneg_of_pos hc zero_lt_one) hC hK shrink_pos hsize
    (fun q => hv.hasGaussianLaw_eval q)
    (fun q => (he q).centered hg (fun _ => pick_centered T.process _ _))
    (fun q => (mismatch_var g h hb T loc hn D hl hw hZ ht c q).trans (maximum_cost hc n))

end Averaging
end Center
end PeresOne.Lattice
end
end PartWeightLimit

section PartWeightIdentity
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
variable {L : ℝ} {Z₀ : Rich.Space N → ℝ} {z : Domain 4}

variable (D : Matched h (g.start.trans_le hn) (positions loc) W M (solid ((b:ℝ)+1)))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem weight_identity (A : Formula S) (w X R : ℂ → ℝ) (u v t : ℝ) :
    A.avg (fun y => w y * (X y - R y + t)) =
      u * (A.avg X - v + t) +
        A.avg (fun y => (w y - u) * (X y - R y + t) - u * (R y - v)) := by
  have he (y : ℂ) : w y * (X y - R y + t) =
      u * X y + u * (t-v) + ((w y - u) * (X y - R y + t) - u * (R y - v)) := by ring
  have hs : ∑ i, A.weight i * (u * X (A.node i)) =
      u * ∑ i, A.weight i * X (A.node i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold Formula.avg
  simp_rw [he,mul_add (A.weight _),Finset.sum_add_distrib]
  rw [hs,←Finset.sum_mul,A.unit]
  ring

include hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem mismatch_eq (w : ℂ → ℝ) (t : Tag) (Z₀ : Rich.Space N → ℝ) (c : Bool) (q : I)
    (v : Rich.Space N) :
    mismatch g h hb T loc hn D w t Z₀ c q v =
      (D.rows q).avg (fun y => w y * impulse g h hb T t n Z₀ c y v) -
        w (loc q).val * (pick (Rich.originalRead N) (entry loc hn q) c v -
          sampleAt g h hb T t (loc q).val c v + Z₀ v) := by
  have hh := weight_identity (D.rows q) w
    (fun y => sampleAt g h hb T (fast N n) y c v) (fun y => sampleAt g h hb T t y c v)
    (w (loc q).val) (sampleAt g h hb T t (loc q).val c v) (Z₀ v)
  simp only [mismatch,Pi.add_apply,Pi.smul_apply,smul_eq_mul,noise,mixRow_apply,
    drift,impulse,Pi.sub_apply]
  rw [hh]
  ring

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem forward_eq (hn : N ≤ n) (hw : Weight N j x w)
    (hr : scale n ≤ Shell.radius N j / 4) (ht : width N t ≤ Shell.radius N j / 4)
    (a u : ℝ) (y : ℂ) (hy : ‖y‖ ≤ 9) (c : Bool) :
    forward g h hb T u x j w a (scale n) (width N t) y c =ᵐ[Rich.Law T]
      w y • impulse g h hb T t n (a • anchor (Rich.originalRead N) u c x j) c y := by
  by_cases hh : w y = 0
  · simp [forward,hh]
  have hi := local_gap (hw.near y hh) (width_pos N (fast N n)) (width_pos N t)
    ((fast_size hn).trans_le hr) ht
  have he := sample_difference g h hb T c (fast N n) t y hy
    (to_bump (gap_smooth _ _ _) hi)
  rw [fast_size hn] at he
  filter_upwards [he] with v hv
  simp only [forward,impulse,Pi.smul_apply,Pi.add_apply,hv]

end Averaging
end Center
end PeresOne.Lattice
end
end PartWeightIdentity

section PartWeightUniform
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

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
    (e : I → Total N)

variable (loc : I → Domain 4) (hn : N ≤ n)

variable {S : Set ℂ} {W : ℂ → ℂ → ℝ} {ε : ℝ} {t : Tag}
variable {K : Type} {V : K → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
variable {L : ℝ} {Z₀ : Rich.Space N → ℝ} {z : Domain 4}

variable (D : Diagram N b h g.start u x j w a (width N t) M loc hn)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
abbrev pin (N : ℕ) (u : ℝ) (x : Domain 4) (j : ℕ) (a : ℝ) (c : Bool) :=
  a • anchor (Rich.originalRead N) u c x j

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def rest (N : ℕ) (u : ℝ) (x : Domain 4) (j : ℕ) (a : ℝ) (t : Tag) (c : Bool)
    (z : Domain 4) := point (Rich.originalRead N) c z t - pin N u x j a c

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def entries (hb : 40 ≤ b) (T : Rich.Universe b h g.start P) :=
  operator D.rows (forward g h hb T u x j w a (scale n) (width N t))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def gapError (hb : 40 ≤ b) (T : Rich.Universe b h g.start P) (c : Bool) (q : I)
    (v : Rich.Space N) :=
  w (loc q).val * (pick (Rich.originalRead N) (entry loc hn q) c v -
    rest N u x j a t c (loc q) v) - entries g h loc hn D hb T (c,q) v

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem pin_combo (u : ℝ) (x : Domain 4) (j : ℕ) (a : ℝ) (c : Bool) :
    Combo (Rich.raw g h T) (pin N u x j a c) :=
  Rich.lift_combo g h T (((combo_pick _ _ _).sub (combo_obs _ _ _ _ _)).smul _)

include hb

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem error_eq (hw : Weight N j x w)
    (hr : scale n ≤ Shell.radius N j / 4) (ht : width N t ≤ Shell.radius N j / 4)
    (c : Bool) (q : I) :
    ∀ᵐ v ∂Rich.Law T, gapError g h loc hn D hb T c q v =
      -mismatch g h hb T loc hn D w t (pin N u x j a c) c q v := by
  let A := D.rows q
  have he : ∀ᵐ v ∂Rich.Law T, ∀ k : Fin A.size,
      forward g h hb T u x j w a (scale n) (width N t) (A.node k) c v =
        w (A.node k) * impulse g h hb T t n (pin N u x j a c) c (A.node k) v :=
    ae_all_iff.mpr fun k => forward_eq g h hb T hn hw hr ht a u _ (cell_bound loc q _ (A.mem k)) c
  filter_upwards [he,read_eq g h hb T (loc q) t c] with v hv hq
  have eq : entries g h loc hn D hb T (c,q) v =
      A.avg (fun y => w y * impulse g h hb T t n (pin N u x j a c) c y v) := by
    rw [entries,evaluate]
    exact Finset.sum_congr rfl fun k _ => congrArg (A.weight k * ·) (hv k)
  rw [gapError,mismatch_eq,eq,hq,rest,Pi.sub_apply]
  unfold A
  ring

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
def budget (u : ℝ) (x : Domain 4) (j : ℕ) (a : ℝ) (t : Tag) (c : Bool)
    (M L : ℝ) := errorCost b N B M L t Var[pin N u x j a c;Rich.Law T]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 1024 in
theorem uniform [Fintype I] {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hsize : (Fintype.card I : ℝ) ≤ C * K^n) (hl : Regular density M)
    (hw : Weight N j x w) (hL : SmoothWeight w L) (hi : 0 < t.1)
    (hr : scale n ≤ Shell.radius N j / 4) (ht : width N t ≤ Shell.radius N j / 4)
    (c : Bool) :
    ∃ H : Rich.Space N → ℝ, Integrable H (Rich.Law T) ∧ (∀ v, 0 ≤ H v) ∧
      (∀ᵐ v ∂Rich.Law T, ∀ q : I, |gapError g h loc hn D hb T c q v| ≤ H v) ∧
      (∫ v, H v ∂Rich.Law T) ≤
        Envelope.ceiling (budget g h T u x j a t c M L + 1) C K shrinkRatio n := by
  let R := uniform_error g h hb T loc hn D hC hK hsize hl hL
    (pin_combo g h T u x j a c) hi c
  refine ⟨R.cost,R.int,R.pos,ae_all_iff.mpr fun q => ?_,R.bill⟩
  filter_upwards [error_eq g h hb T loc hn D hw hr ht c q] with v hv
  rw [hv,abs_neg]
  exact R.le v q

end Averaging
end Center
end PeresOne.Lattice
end
end PartWeightUniform
end ArchiveMultiplicationError

section ArchiveOnePointLaw
section PartMirrorDiffuse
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

variable {n : ℕ}

theorem colors_equal (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i)) (i : I) :
    μ.map (pick X i true) = μ.map (pick X i false) := by
  have hc (c : Bool) : μ.map (pick X i c) =
      gaussianReal 0 (greenMatrix b F i i).toNNReal := by
    have hh : HasGaussianLaw (pick X i c) μ := (atom_process hj).hasGaussianLaw_eval (i,c)
    rw [hh.map_eq_gaussianReal,pick_centered hj,←covariance_self hh.aemeasurable,
      atom_cov hj hi,ite_eq_left rfl]
  rw [hc,hc]

theorem color_at (g : Geometry 4 b N 1) (h : Kernel φ B)
    (hj : Full b h g.start P) (hn : N ≤ n) (y : ℂ) :
    (P : Measure (World N)).map (fun v => (field (main v.1) n 0 y).1) =
      (P : Measure (World N)).map (fun v => (field (main v.1) n 0 y).2) := by
  have he (v : World N) (c) :
      Window.select c (field (main v.1) n 0 y) =
        pick allRead (Shell.windowAt (clip 4 y) hn) c v := by
    have hs : N ≤ n ∧ (0:ℤ) ∈ shifts n := (Pixel.zeroSlot hn).property
    simp only [field,dite_eq_left hs]
    rfl
  have hb (c) : (fun v : World N => Window.select c (field (main v.1) n 0 y)) =
      pick allRead (Shell.windowAt (clip 4 y) hn) c := funext fun v => he v c
  simpa only [←hb,Window.select,ite_true,ite_false,Bool.false_eq_true,↓reduceIte] using
    colors_equal (all_law hj) (tests_interior g h) (Shell.windowAt (clip 4 y) hn)

theorem one_diffuse (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hb : 40 ≤ b) (hj : Full b h g.start P) (hn : N ≤ n) (y : ℂ) :
    NullSingletonClass ((P : Measure (World N)).map (fun v => (field (main v.1) n 0 y).2)) := by
  rw [←color_at g h hj hn]
  apply diffuse_of_translate
    ((field_cont n 0).measurable.fst.comp ((main_meas.comp measurable_fst).prodMk measurable_const))
  intro t
  refine ⟨_,translate_meas h g.start shield t,translate_ac g h hl hb shield_bump hj t,?_⟩
  have he : effect shield (plain h (g.start.trans_le hn) (clip 4 y).val) = 1 := by
    apply constant_mean g h hn
    intro z hd
    apply shield_one
    have hu : ‖(clip 4 y).val‖ ≤ 8 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        ((add_le_add (clip 4 y).property.1 (clip 4 y).property.2).trans_eq (by norm_num))
    exact (norm_center _ _).trans ((add_le_add hu hd).trans (by norm_num))
  filter_upwards [field_shift g h hl hb shield_bump hj t] with v hv
  simpa only [he,mul_one,Function.comp_apply] using congrArg Prod.fst (hv n hn y)

end Push

end Center
end PeresOne.Lattice
end
end PartMirrorDiffuse
end ArchiveOnePointLaw
