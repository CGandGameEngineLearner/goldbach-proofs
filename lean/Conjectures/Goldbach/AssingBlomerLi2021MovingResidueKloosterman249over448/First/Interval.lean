import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Chart
-- SPDX-License-Identifier: Apache-2.0

/-! ### AvgInterval -/

/-! Additive interval coefficients in both chart orientations. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

structure Line where
  k : ℕ
  σ : ℤ
  M : ℝ
  kp : 0 < k
  nz : σ ≠ 0
  one : 1 ≤ M

structure Twist where
  r : ℤ
  u : ℝ

def Twist.reverse (x : Twist) : Twist := ⟨-x.r,-x.u⟩
def Twist.bump (x : Twist) (t : Tone) := Twist.mk x.r (x.u+t.w)
def Twist.facing (x : Twist) (t : Tone) (i : Bool) :=
  if i then (x.bump t).reverse else x.bump t

lemma Twist.reverse_abs (x : Twist) : |x.reverse.u| = |x.u| := abs_neg _

lemma Twist.facing_le (x : Twist) (t : Tone) (i : Bool) :
    1 + |(x.facing t i).u| ≤ (1+|x.u|)*(1+|t.w|) := by
  have he : |(x.facing t i).u| = |x.u+t.w| := by
    cases i
    · rfl
    exact abs_neg _
  rw [he]
  nlinarith only [abs_add_le x.u t.w,mul_nonneg (abs_nonneg x.u) (abs_nonneg t.w)]

namespace Line

variable (l : Line) (x : Twist)

instance : NeZero l.k := ⟨l.kp.ne'⟩

def A := l.σ.natAbs
def rate := (l.A:ℝ)*l.M
def freq (m : ℕ) := l.σ*(m:ℤ)
def tilt := (x.r:ℝ)/l.k + x.u/l.M
def coeff (m : ℕ) := osc (l.tilt x*m)
def edge (U : Strip) (h : 2*U.W ≤ U.P) : Edge :=
  ⟨U,h,block l.M,l.coeff x,l.σ,l.nz,l.M,zero_le_one.trans l.one,
    fun _ hm => mem_block.mp hm⟩

lemma mp : 0 < l.M := zero_lt_one.trans_le l.one
lemma ap : 0 < l.A := Int.natAbs_pos.mpr l.nz
lemma a_one : 1 ≤ (l.A:ℝ) := by exact_mod_cast l.ap
lemma rate_pos : 0 < l.rate := mul_pos (Nat.cast_pos.mpr l.ap) l.mp
lemma coeff_norm (m : ℕ) : ‖l.coeff x m‖ = 1 := osc_norm _
lemma coeff_reverse (m : ℕ) : l.coeff x.reverse m = conj (l.coeff x m) := by
  rw [coeff,coeff,osc_conj,tilt,tilt,Twist.reverse,Int.cast_neg]
  congr 1
  dsimp only
  ring

lemma energy_le (U : Strip) (h : 2*U.W ≤ U.P) :
    (l.edge x U h).energy ≤ l.M := by
  simp only [Edge.energy,edge,coeff_norm,one_pow,sum_const,nsmul_eq_mul,mul_one]
  simpa [block,Nat.card_Icc] using Nat.floor_le l.mp.le

lemma batch_le (U : Strip) (h : 2*U.W ≤ U.P) (t : Tone) (i : Bool) :
    (t.batch (l.edge x U h) i).power ≤ l.M := by
  rw [Tone.batch,Edge.batch_power,one_pow,mul_one]
  exact l.energy_le x U h

variable {U : Strip} (h : 2*U.W ≤ U.P) (t : Tone) (i : Bool)

def twistRow (y : Row) (z : ℝ) :=
  let b := t.base (l.edge x U h) i y + t.z*z
  if i then osc (-b) else osc b

lemma outside (m : ℕ) (y : Row) (z : ℝ) (hy : y ∉ U.face i) :
    (t.batch (l.edge x U h) i).F m y z = 0 := by
  change (l.edge x U h).amp i 1 (t.wave (l.edge x U h) i) m y z = 0
  simp [Edge.amp,Edge.plain,edge,hy]

lemma amp (m : ℕ) (y : Row) (z : ℝ) (hy : y ∈ U.face i) :
    (t.batch (l.edge x U h) i).F m y z =
      (roof z:ℂ) * l.twistRow x h t i y z * l.coeff (x.facing t i) m := by
  let e := l.edge x U h
  have hp : e.plain i 1 (t.wave e i) m y z =
      (roof z:ℂ) * osc (t.base e i y + t.z*z) * l.coeff (x.bump t) m := by
    rw [Edge.plain]
    by_cases hz : z ∈ Set.Icc (1:ℝ) 16
    · rw [ite_eq_left (show (y,z) ∈ e.U.face i ×ˢ Set.Icc 1 16 from ⟨hy,hz⟩),
        crop,ite_eq_left (t.bound e i _),Tone.wave]
      change l.coeff x m * ((roof z:ℂ) * osc (t.base e i y + t.z*z + t.w*((m:ℝ)/l.M))) = _
      rw [mul_left_comm, mul_assoc (roof z:ℂ) (osc _),coeff,coeff,←osc_add,←osc_add]
      congr 2
      simp only [tilt,Twist.bump]
      ring
    rw [ite_eq_right (show (y,z) ∉ e.U.face i ×ˢ Set.Icc 1 16 from fun ht => hz ht.2),
      roof_out hz]
    simp
  change e.amp i 1 (t.wave e i) m y z = _
  rw [Edge.amp,hp]
  cases i
  · rfl
  simp only [ite_true,Twist.facing,twistRow,coeff_reverse,map_mul,Complex.conj_ofReal,osc_conj]
  rfl

end Line

end MovingPlane.Average
end

/-! ### AvgSelf -/

/-! Explicit dependence of each self-correlation on the frame and denominator. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def square (U : Strip) (i : Bool) := U.face i ×ˢ U.face i
lemma square_meas (U : Strip) (i : Bool) : MeasurableSet (square U i) :=
  (U.face_meas i).prod (U.face_meas i)
lemma square_fin (U : Strip) (i : Bool) : volume (square U i) ≠ ⊤ := by
  change (volume.prod volume) _ ≠ _
  rw [square,Measure.prod_prod]
  exact ENNReal.mul_ne_top (U.face_fin i) (U.face_fin i)

def gate (w : ℕ) (y : Chart) := (roof (wedge y.1 y.2 / w):ℂ)^2
lemma gate_le (w : ℕ) (y : Chart) : ‖gate w y‖ ≤ 1 := by
  rw [gate,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (roof_unit _).1]
  exact pow_le_one₀ (roof_unit _).1 (roof_unit _).2

def veil (a : Edge) (t : Tone) (i : Bool) (y : Chart) :=
  let u := t.base a i y.2 - t.base a i y.1
  if i then osc (-u) else osc u

lemma veil_norm (a : Edge) (t : Tone) (i : Bool) (y : Chart) : ‖veil a t i y‖ = 1 := by
  cases i <;> exact osc_norm _

lemma veil_meas (a : Edge) (t : Tone) (i : Bool) :
    Measurable (veil a t i) := by
  cases i <;> unfold veil Tone.base wide thin <;> simp [osc,side,lead] <;>
    fun_prop

namespace Line
variable (l : Line) (x : Twist)
variable {U : Strip} (h : 2*U.W ≤ U.P) (t : Tone) (i : Bool)
  (w m n : ℕ) (y : Chart)

def perturbed :=
  l.coeff x m * conj (l.coeff x n) *
    osc (-(l.freq m:ℝ) * delta i w y - l.freq n * offset i w y)

lemma perturbed_norm : ‖l.perturbed x i w m n y‖ = 1 := by
  simp [perturbed,l.coeff_norm]

def inners :=
  ∑ m ∈ block l.M, ∑ n ∈ block l.M, (col l.k w).kloosterman (l.freq m) (l.freq n) *
    l.perturbed x i w m n y

def density :=
  ((((w:ℝ)^2)⁻¹:ℝ):ℂ) * (gate w y * l.inners x i w y)

lemma veiled (z : ℝ) :
    l.twistRow x h t i y.2 z * conj (l.twistRow x h t i y.1 z) =
      veil (l.edge x U h) t i y := by
  cases i <;> simp only [twistRow,veil,Bool.false_eq_true,ite_true,ite_false,osc_conj,
    ←osc_add] <;> congr 1 <;> ring

lemma smooth_eq (hc : (col l.k w).c = (w:ℝ)) :
    (col l.k w).smooth i i (l.freq m) (l.freq n)
      ((t.batch (l.edge x U h) i).F m) ((t.batch (l.edge x U h) i).F n) y =
    (square U i).indicator (fun y => veil (l.edge x U h) t i y *
      (gate w y * l.perturbed (x.facing t i) i w m n y)) y := by
  rw [Column.smooth,hc]
  by_cases hy : y ∈ square U i
  · rw [Set.indicator_of_mem hy,l.amp x h t i _ _ _ hy.2,l.amp x h t i _ _ _ hy.1]
    simp only [Column.index,hc,perturbed,map_mul,Complex.conj_ofReal,gate]
    rw [←l.veiled x h t i y (wedge y.1 y.2/w)]
    ring
  rw [Set.indicator_of_notMem hy]
  by_cases hh : y.1 ∈ U.face i
  · rw [l.outside x h t i _ _ _ (show y.2 ∉ U.face i from fun hg => hy ⟨hh,hg⟩),
      zero_mul,zero_mul]
  rw [l.outside x h t i _ _ _ hh,map_zero,mul_zero,zero_mul]

lemma integrable (a : Edge) :
    IntegrableOn (fun y => veil a t i y * (gate w y * l.perturbed x i w m n y)) (square U i) := by
  have hm : Measurable (gate w) := by
    have hh := roof_smooth.continuous.measurable
    unfold gate wedge
    fun_prop
  have hp : Measurable (l.perturbed x i w m n) := by unfold perturbed delta offset osc; have := (continuous_lead i).measurable; fun_prop
  refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (square_fin U i))
    ((veil_meas ..).mul (hm.mul hp)).aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
  rw [norm_mul,veil_norm,one_mul,norm_mul,perturbed_norm,mul_one]
  exact gate_le ..

end Line

end MovingPlane.Average
end

/-! ### AvgIntegral -/

/-! Integral formula for weighted sums of the signed self-correlations. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

namespace Line
variable (l : Line) (x : Twist)
variable {U : Strip} (h : 2*U.W ≤ U.P) (t : Tone) (i : Bool)
  (w : ℕ) (a : Edge)

def part (m n : ℕ) (y : Chart) :=
  ((((w:ℝ)^2)⁻¹:ℝ):ℂ) * ((col l.k w).kloosterman (l.freq m) (l.freq n) *
    (veil a t i y * (gate w y * l.perturbed x i w m n y)))

lemma part_int (m n : ℕ) :
    IntegrableOn (l.part x t i w a m n) (square U i) :=
  ((l.integrable x t i w m n a).const_mul _).const_mul _

lemma part_sum (y : Chart) :
    veil a t i y * l.density x i w y =
      ∑ m ∈ block l.M, ∑ n ∈ block l.M, l.part x t i w a m n y := by
  simp only [density,inners,mul_sum,part]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma density_int : IntegrableOn (fun y => veil a t i y * l.density x i w y) (square U i) := by
  simp_rw [part_sum]
  exact integrable_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ =>
    l.part_int x t i w a m n))

variable {B W : ℝ} (L : Level)

theorem identify (hk : L.k = l.k) (hB : U.cover ≤ B) {v : ℕ} (hv : 0 < v) :
    (flat L B).slice i i (L.size v) (t.batch (l.edge x U h) i).signal
      (t.batch (l.edge x U h) i).signal =
    ∫ y in square U i, veil (l.edge x U h) t i y *
      l.density (x.facing t i) i (L.q*v) y := by
  let e := l.edge x U h
  let d := t.batch e i
  have hc : (col l.k (L.q*v)).c = L.size v := by rw [←hk]; exact (member_id L hv).1
  have hi : (col l.k (L.q*v)).Identifies (same L) i i := by
    rw [←hk]
    exact (member_id L hv).2
  rw [←hc,formula d d L hB hB hi]
  simp_rw [part_sum]
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun n _ =>
    l.part_int (x.facing t i) t i _ e m n)]
  refine sum_congr (show d.S = block l.M from rfl) fun m hm => ?_
  rw [integral_finsetSum _ (fun n _ => l.part_int (x.facing t i) t i _ e m n)]
  refine sum_congr (show d.S = block l.M from rfl) fun n hn => ?_
  change _ * ((col l.k (L.q*v)).kloosterman (l.freq m) (l.freq n) *
    ∫ y, (col l.k (L.q*v)).smooth i i (l.freq m) (l.freq n)
      ((t.batch e i).F m) ((t.batch e i).F n) y) = _
  dsimp only [e]
  simp_rw [fun y => l.smooth_eq x h t i (L.q*v) m n y hc,integral_indicator (square_meas U i)]
  unfold part
  rw [integral_const_mul,integral_const_mul,hc]
  rfl

theorem off_eq (hk : L.k = l.k) (hB : U.cover ≤ B) (W : ℝ) :
    off (t.batch (l.edge x U h) i) L B W =
      ∫ y in square U i, veil (l.edge x U h) t i y *
        ∑ v ∈ block W, l.density (x.facing t i) i (L.q*v) y := by
  simp only [off,mul_sum]
  rw [integral_finsetSum _ (fun v _ => l.density_int _ _ _ _ _)]
  exact sum_congr rfl fun v hv => l.identify x h t i L hk hB (mem_block.mp hv).1

theorem average_eq (S : Finset ℕ) (H : ℕ → Level) (z : ℕ → ℂ)
    (hk : ∀ u ∈ S, (H u).k = l.k) (hB : U.cover ≤ B) (W : ℝ) :
    (∑ u ∈ S, z u * off (t.batch (l.edge x U h) i) (H u) B W) =
      ∫ y in square U i, veil (l.edge x U h) t i y *
        ∑ u ∈ S, z u * ∑ v ∈ block W, l.density (x.facing t i) i ((H u).q*v) y := by
  simp only [mul_sum]
  have hi (u : ℕ) : IntegrableOn (fun y => ∑ v ∈ block W,
      veil (l.edge x U h) t i y * (z u *
        l.density (x.facing t i) i ((H u).q*v) y)) (square U i) := by
    refine integrable_finsetSum _ fun v _ => ?_
    simp_rw [mul_left_comm _ (z u)]
    exact (l.density_int ..).const_mul _
  rw [integral_finsetSum _ (fun u _ => hi u)]
  refine sum_congr rfl fun u hu => ?_
  rw [l.off_eq x h t i (H u) (hk u hu) hB,←integral_const_mul]
  simp only [mul_sum,mul_left_comm _ (z u)]

end Line

end MovingPlane.Average
end

/-! ### AvgGrade -/

/-! Mean squares for an interval over an interval of levels and a smooth majorant. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

lemma block_card (X : ℝ) (hx : 0 ≤ X) : ((block X).card:ℝ) ≤ X := by
  simpa [block,Nat.card_Icc] using Nat.floor_le hx

def span (Q : ℝ) := (block (8*Q)).filter fun u : ℕ => Q ≤ (u:ℝ)

lemma span_iff {Q : ℝ} {u : ℕ} :
    u ∈ span Q ↔ 0 < u ∧ (u:ℝ) ∈ Set.Icc Q (8*Q) := by
  rw [span,mem_filter,mem_block,Set.mem_Icc]
  tauto

lemma span_card {Q : ℝ} (hq : 0 ≤ Q) : ((span Q).card : ℝ) ≤ 8*Q :=
  (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (block_card _ (by positivity))

namespace Line
variable (l : Line)

def stage (u : ℕ) : Level := ⟨l.k,l.k,max u 1,l.kp,l.kp,
  Nat.zero_lt_one.trans_le (le_max_right _ _),dvd_refl _⟩

lemma stage_q {u : ℕ} (hu : 0 < u) : (l.stage u).q = l.k*u := by
  change l.k * max u 1 = _
  rw [max_eq_left hu]

def Grade (Q U G : ℝ) :=
  ∀ (e : Strip) (h : 2*e.W ≤ e.P), e.area = U →
    ∀ (x : Twist) (i : Bool), Mean (span Q) l.stage (l.edge x e h) i
      (l.M*G*(1+|x.u|)^2)

def major (Q : ℝ) (u : ℕ) := ledge (u/Q)

def field (x : Twist) (i : Bool) (Q W Z : ℝ) (y : Chart) :=
  ∑ u ∈ block W, (major Q u:ℂ) * ∑ v ∈ block W,
    (tile ((↑(l.k*u*v:ℕ):ℝ)/Z):ℂ) * l.density x i (l.k*u*v) y

def full (x : Twist) (i : Bool) (Q W : ℝ) (y : Chart) :=
  ∑ u ∈ block W, (major Q u:ℂ) * ∑ v ∈ block W, l.density x i (l.k*u*v) y

variable {l} {Q U G H : ℝ}

lemma Grade.mono (h : l.Grade Q U G) (he : G ≤ H) : l.Grade Q U H :=
  fun e he' he'' x i => (h e he' he'' x i).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he l.mp.le) (sq_nonneg _))

lemma major_one (hq : 0 < Q) {u : ℕ} (hu : u ∈ span Q) : major Q u = 1 :=
  ledge_one ⟨(one_le_div hq).mpr (span_iff.mp hu).2.1,(div_le_iff₀ hq).mpr (span_iff.mp hu).2.2⟩

lemma major_sum (hq : 0 < Q) (W : ℝ) : ∑ u ∈ block W, major Q u ≤ 16*Q := by
  rw [←sum_filter_of_ne (p:=fun u : ℕ => (u:ℝ) ≤ 16*Q)]
  · set T := (block W).filter (fun u : ℕ => (u:ℝ) ≤ 16*Q)
    have hs : T ⊆ block (16*Q) := fun u hu =>
      mem_block.mpr ⟨(mem_block.mp (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩
    refine (sum_le_sum fun (u : ℕ) _ => (ledge_unit (u/Q)).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (block_card _ (by positivity))
  intro u _ hn
  exact (div_le_iff₀ hq).mp (show (u:ℝ)/Q ∈ Set.Icc (1/2:ℝ) 16 from
    by_contra fun hh => hn (ledge_out hh)).2

lemma majorize (hq : 0 < Q) {W : ℝ} (hw : 8*Q ≤ W) {f : ℕ → ℝ} (hf : ∀ u, 0 ≤ f u) :
    ∑ u ∈ span Q, f u ≤ ∑ u ∈ block W, major Q u * f u := by
  refine le_trans (le_of_eq (sum_congr (s₂:=span Q) rfl
    (g:=fun u => major Q u * f u) fun u hu => by rw [major_one hq hu,one_mul])) ?_
  exact sum_le_sum_of_subset_of_nonneg (fun u hu =>
    mem_block.mpr ⟨(span_iff.mp hu).1,(span_iff.mp hu).2.2.trans hw⟩)
      (fun u _ _ => mul_nonneg (ledge_unit _).1 (hf u))

end Line

end MovingPlane.Average
end

/-! ### AvgGeometric -/

/-! Geometric progressions with a linear real perturbation. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def arc (M t : ℝ) := ∑ m ∈ block M, osc (t*m)

lemma arc_easy {M : ℝ} (hm : 0 ≤ M) (t : ℝ) : ‖arc M t‖ ≤ M := by
  refine (norm_sum_le ..).trans ?_
  simpa only [osc_norm,sum_const,nsmul_eq_mul,mul_one] using block_card M hm

lemma osc_cast (n : ℤ) : osc n = 1 := by
  rw [osc,mul_comm,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]

lemma osc_pow (t : ℝ) (m : ℕ) : osc (t*m) = (osc t)^m := by
  induction m with
  | zero => simp [osc_zero]
  | succ m ih => rw [Nat.cast_succ,mul_add,mul_one,osc_add,ih,pow_succ]

lemma arc_geom (M t : ℝ) :
    arc M t * (osc t - 1) = osc t * ((osc t)^⌊M⌋₊-1) := by
  have he : block M = Ico 1 (⌊M⌋₊+1) := by ext; simp [block]
  unfold arc
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp_rw [osc_pow,pow_add,pow_one,←mul_sum]
  rw [mul_assoc,geom_sum_mul]

lemma arc_product (M t : ℝ) : ‖arc M t‖ * ‖osc t - 1‖ ≤ 2 := by
  rw [←norm_mul, arc_geom,norm_mul,osc_norm,one_mul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_pow,osc_norm,one_pow,norm_one,one_add_one_eq_two]

lemma separation {t : ℝ} (h : |t| ≤ 1/2) : 4*|t| ≤ ‖osc t - 1‖ := by
  have he : osc t = Complex.exp (Complex.I * ((2*Real.pi*t:ℝ):ℂ)) := by
    rw [osc]
    push_cast
    ring_nf
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,show 2*Real.pi*t/2 = Real.pi*t by ring,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := Real.mul_abs_le_abs_sin (x:=Real.pi*t) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
  rw [abs_mul,abs_of_pos Real.pi_pos,←mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at hh
  linarith

def dist (t : ℝ) := |t-round t|

lemma dist_shift (t c : ℝ) : dist t ≤ dist (t+c) + |c| := by
  refine (round_le t (round (t+c))).trans ?_
  rw [show t - (round (t+c):ℝ) = t+c-round (t+c)-c by ring]
  exact abs_sub _ _

lemma arc_sharp (M t : ℝ) : dist t * ‖arc M t‖ ≤ 1 := by
  have he : osc (t-round t) = osc t := by
    rw [sub_eq_add_neg,osc_add,←Int.cast_neg,osc_cast,mul_one]
  have hh := separation (abs_sub_round t)
  rw [he] at hh
  unfold dist
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg (arc M t)),arc_product M t]

lemma arc_shift {M : ℝ} (hm : 0 < M) (t c : ℝ) :
    dist t * ‖arc M (t+c/M)‖ ≤ 1 + |c| := by
  refine (mul_le_mul_of_nonneg_right (dist_shift t (c/M)) (norm_nonneg _)).trans ?_
  rw [add_mul,abs_div,abs_of_pos hm]
  exact add_le_add (arc_sharp ..) ((mul_le_mul_of_nonneg_left
    (arc_easy hm.le _) (by positivity)).trans_eq (div_mul_cancel₀ _ hm.ne'))

lemma round_gap (x : ℝ) (z : ℤ) :
    (↑(z - round x).natAbs:ℝ) ≤ 2*|(z:ℝ) - x| := by
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,←sub_add_sub_cancel (z:ℝ) x ↑(round x)]
  refine (abs_add_le ..).trans ?_
  rw [two_mul,abs_sub_comm (z:ℝ) x]
  exact add_le_add le_rfl (round_le x z)

end MovingPlane.Average
end

/-! ### AvgMark -/

/-! Integer representatives for the reciprocal pairs across all denominators. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

/-- Canonical representatives of a reciprocal pair at a given modulus. -/
structure Mark where
  w : ℕ
  d : ℕ
  e : ℕ
  hd : d < w
  he : e < w
  eq : (d:ZMod w) * (e:ZMod w) = 1

namespace Mark
variable (p : Mark)

lemma pos : 0 < p.w := (Nat.zero_le _).trans_lt p.hd

instance : NeZero p.w := ⟨p.pos.ne'⟩

lemma unique {a b c w : ℕ} (hb : b < w) (hc : c < w)
    (h : (a:ZMod w)*b = 1) (k : (a:ZMod w)*c = 1) : b = c := by
  have hn : NeZero w := ⟨((Nat.zero_le _).trans_lt hb).ne'⟩
  have he : (b:ZMod w) = c := by
    rw [←mul_one (b:ZMod w),←k,←mul_assoc,mul_comm (b:ZMod w),h,one_mul]
  exact (ZMod.val_natCast_of_lt hb).symm.trans
    ((congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt hc))

lemma ext {p q : Mark} (h : p.w = q.w) (h' : p.d = q.d) : p = q := by
  obtain ⟨w,d,e,hd,he,hg⟩ := p
  obtain ⟨w',d',e',hd',he',hg'⟩ := q
  dsimp only at h h'
  subst w' d'
  have hu : e = e' := unique he he' hg hg'
  subst e'; rfl

def ofUnit (J : Column) (x : (ZMod J.n)ˣ) : Mark :=
  ⟨J.n,(x:ZMod J.n).val,(↑x⁻¹:ZMod J.n).val,
   ZMod.val_lt _, ZMod.val_lt _, by simp⟩

lemma ofUnit_inj (J : Column) : Function.Injective (ofUnit J) := by
  intro a b he
  have hd : (a:ZMod J.n).val = (b:ZMod J.n).val := congrArg Mark.d he
  exact Units.ext (ZMod.val_injective _ hd)

end Mark

def lot (k w : ℕ) : Finset Mark :=
  if 0 < w ∧ k ∣ w then (col k w).residues.image (Mark.ofUnit (col k w)) else ∅

lemma col_info {w k : ℕ} (hw : 0 < w) (hk : k ∣ w) :
    (col k w).R = 1 ∧ (col k w).n = w := by
  rw [col,dite_eq_left ⟨hw,hk⟩]
  exact ⟨rfl,rfl⟩

lemma lot_info {w k : ℕ} {p : Mark} (hp : p ∈ lot k w) : p.w = w ∧ k ∣ w := by
  rw [lot] at hp
  split at hp
  · rename_i hh
    obtain ⟨d,_,rfl⟩ := mem_image.mp hp
    exact ⟨(col_info hh.1 hh.2).2,hh.2⟩
  simp at hp

def marks (k : ℕ) (Z : ℝ) := (block (2*Z)).biUnion (lot k)

lemma mem_marks {k : ℕ} {Z : ℝ} {p : Mark} :
    p ∈ marks k Z ↔ (p.w:ℝ) ≤ 2*Z ∧ p ∈ lot k p.w := by
  constructor
  · intro h
    obtain ⟨w,hw,hp⟩ := mem_biUnion.mp h
    rwa [(lot_info hp).1, and_iff_right (mem_block.mp hw).2]
  exact fun h => mem_biUnion.mpr ⟨_,mem_block.mpr ⟨p.pos,h.1⟩,h.2⟩

end MovingPlane.Average
end

/-! ### AvgArc -/

/-! The inner pair of interval phases becomes two short geometric progressions. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

lemma char_mark (J : Column) (hr : J.R=1) (m n : ℤ) (a : (ZMod J.n)ˣ) :
    J.arithmetic m n a = osc (((m:ℝ)*(Mark.ofUnit J a).d + n*(Mark.ofUnit J a).e)/J.n) := by
  let d := (a:ZMod J.n).val
  let e := (↑a⁻¹:ZMod J.n).val
  have h := osc_mod (q:=J.n) (m*d+n*e)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,d,e,ZMod.natCast_zmod_val] at h
  simpa only [Column.arithmetic,Column.top,hr,Nat.cast_one,ZMod.inv_one,one_mul,Mark.ofUnit]
    using h.symm

namespace Line
variable (l : Line) (x : Twist) (i : Bool) (y : Chart)

def unshifted (r : ℤ) (t : ℝ) (w d : ℕ) :=
  (l.σ:ℝ) * ((d:ℝ)-t) / w + r / l.k

def wave (t : ℝ) (w d : ℕ) :=
  arc l.M (l.unshifted x.r t w d + x.u/l.M)

def product (p : Mark) :=
  l.wave x (lead i y.1/lead i y.2) p.w p.d *
    l.wave x.reverse (lead i y.2/lead i y.1) p.w p.e

set_option maxHeartbeats 500000 in
lemma char_product (J : Column) (hr : J.R=1) (a : (ZMod J.n)ˣ) :
    (∑ m ∈ block l.M, ∑ n ∈ block l.M, J.arithmetic (l.freq m) (l.freq n) a *
      l.perturbed x i J.n m n y) = l.product x i y (Mark.ofUnit J a) := by
  rw [product,wave,wave,arc,arc,sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [perturbed,char_mark J hr,coeff,coeff,osc_conj,←osc_add,←osc_add,←osc_add,←osc_add]
  apply congrArg osc
  simp only [freq,Int.cast_mul,Int.cast_natCast,tilt,unshifted,delta,offset,Mark.ofUnit,
    Twist.reverse,Int.cast_neg,div_eq_mul_inv,mul_inv_rev]
  ring

lemma inner_eq {w : ℕ} (hw : 0 < w) (hk : l.k ∣ w) :
    l.inners x i w y = ∑ p ∈ lot l.k w, l.product x i y p := by
  let J := col l.k w
  have hn : J.n = w := (col_info hw hk).2
  have hr : J.R = 1 := (col_info hw hk).1
  rw [inners,lot,ite_eq_left ⟨hw,hk⟩,sum_image (Mark.ofUnit_inj _).injOn]
  simp_rw [Column.kloosterman,sum_mul]
  conv_rhs =>
    arg 2
    ext a
    rw [←l.char_product x i y J hr a,hn]
  rw [sum_comm (s:=J.residues)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s:=J.residues)]

lemma density_le {w : ℕ} (hw : 0 < w) (hk : l.k ∣ w) :
    ‖l.density x i w y‖ ≤ ((w:ℝ)^2)⁻¹ * ∑ p ∈ lot l.k w, ‖l.product x i y p‖ := by
  rw [density,l.inner_eq x i y hw hk,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (gate_le ..)).trans (norm_sum_le ..))
    (by positivity)

end Line

end MovingPlane.Average
end

/-! ### AvgTiles -/

/-! A smooth finite partition for the signed terms at admissible scales. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def length (j : ℕ) := (4/3:ℝ)^j / 2
lemma length_pos (j : ℕ) : 0 < length j := by unfold length; positivity

lemma telescope (N : ℕ) (w : ℝ) (hw : 1 ≤ w) (hn : w ≤ length N) :
    ∑ j ∈ range N, tile (w/length j) = 1 := by
  have he (j : ℕ) : 3*(w/length j)/4 = w/length (j+1) := by
    rw [length,length,pow_succ]
    field_simp
  unfold tile
  simp_rw [he]
  rw [sum_range_sub',step,step,show length 0 = 1/2 by norm_num [length],
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith only [(div_le_one (length_pos N)).mpr hn]),
    sub_zero]

namespace Line
variable (l : Line) (x : Twist) (i : Bool) (Q W : ℝ) {Z : ℝ} {y : Chart}

lemma active {w : ℕ} (h : l.density x i w y ≠ 0) :
    wedge y.1 y.2 / w ∈ Set.Icc (1:ℝ) 16 := by
  by_contra hh
  simp [density,gate,roof_out hh] at h

lemma active_field (hz : 0 < Z) (hf : l.field x i Q W Z y ≠ 0) :
    Z ≤ wedge y.1 y.2 ∧ wedge y.1 y.2 ≤ 32*Z := by
  obtain ⟨u,hu,hu'⟩ := exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨v,hv,hv'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu')
  let w := l.k*u*v
  have hp : 0 < (w:ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.mul_pos l.kp (mem_block.mp hu).1) (mem_block.mp hv).1)
  have ht : (w:ℝ)/Z ∈ Set.Icc (5/4:ℝ) 2 :=
    by_contra fun hh => left_ne_zero_of_mul hv' (by rw [tile_out hh,Complex.ofReal_zero])
  have he : wedge y.1 y.2 / w ∈ Set.Icc (1:ℝ) 16 := l.active x i (right_ne_zero_of_mul hv')
  constructor
  · linarith only [(one_le_div hp).mp he.1,(le_div_iff₀ hz).mp ht.1,hz]
  linarith only [(div_le_iff₀ hp).mp he.2,(div_le_iff₀ hz).mp ht.2]

lemma full_split {U : Strip} (hy : y ∈ square U i) {N : ℕ} (hn : 4*U.area ≤ length N) :
    l.full x i Q W y = ∑ j ∈ range N, l.field x i Q W (length j) y := by
  unfold full field
  rw [sum_comm (s:=range N)]
  refine sum_congr rfl fun u hu => ?_
  rw [←mul_sum,sum_comm (s:=range N)]
  refine congrArg (_ * ·) (sum_congr rfl fun v hv => ?_)
  rw [←sum_mul,←Complex.ofReal_sum]
  by_cases he : l.density x i (l.k*u*v) y = 0
  · rw [he,mul_zero]
  have hp : 1 ≤ (↑(l.k*u*v:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos l.kp (mem_block.mp hu).1) (mem_block.mp hv).1
  have hw := (one_le_div (zero_lt_one.trans_le hp)).mp (l.active x i he).1
  have hk := Strip.wedge_small (Strip.face_stock hy.1) (Strip.face_stock hy.2)
  rw [telescope N _ hp (hw.trans ((le_abs_self _).trans (hk.trans hn))),Complex.ofReal_one,one_mul]

lemma field_int (a : Edge) (t : Tone) (U : Strip) (Z : ℝ) :
    IntegrableOn (fun y => veil a t i y * l.field x i Q W Z y) (square U i) := by
  simp only [field,mul_sum]
  refine integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => ?_
  simp_rw [mul_left_comm (veil _ _ _ _)]
  exact ((l.density_int ..).const_mul _).const_mul _

end Line

end MovingPlane.Average
end

/-! ### AvgPrice -/

/-! The determinant restriction eliminates one factor of the area in the summed slices. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def Scene (i : Bool) (y : Chart) :=
  lead i y.1 / lead i y.2 ∈ Set.Icc (0:ℝ) 2 ∧
  lead i y.2 / lead i y.1 ∈ Set.Icc (0:ℝ) 2

lemma scene {U : Strip} {i : Bool} {y : Chart} (hy : y ∈ square U i) : Scene i y :=
  ⟨Strip.ratio (Strip.face_stock hy.2) (Strip.face_stock hy.1),
   Strip.ratio (Strip.face_stock hy.1) (Strip.face_stock hy.2)⟩

lemma slabs {f : Chart → ℂ} (U : Strip) (i : Bool) {Z A : ℝ} (hz : 0 < Z) (ha : 0 ≤ A)
    (h : ∀ y ∈ square U i, f y ≠ 0 → wedge y.1 y.2 ∈ Set.Icc Z (32*Z) ∧ ‖f y‖ ≤ A) :
    ‖∫ y in square U i, f y‖ ≤ U.area * (64*Z*A) := by
  rw [←integral_indicator (square_meas U i),←U.face_volume i]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he (y : Chart) (hy : ‖(square U i).indicator f y‖ ≠ 0) :
      y ∈ square U i ∧ wedge y.1 y.2 ∈ Set.Icc Z (32*Z) ∧
      ‖(square U i).indicator f y‖ ≤ A := by
    by_cases hm : y ∈ square U i
    · rw [Set.indicator_of_mem hm] at hy ⊢
      exact ⟨hm,h y hm (norm_ne_zero_iff.mp hy)⟩
    exact False.elim (hy (by rw [Set.indicator_of_notMem hm,norm_zero]))
  refine sliced_le (fun y => norm_nonneg _) (U.face_meas i) (U.face_fin i) (by positivity)
    (fun y hy => (he y hy).1.2) (fun t ht => ?_)
  let s := Set.Icc (0:ℝ) 2 ×ˢ Set.Icc Z (32*Z)
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  have hp := m_pivot (Strip.face_stock ht).pos.ne'
  have hv : volume.real (pivot i t ⁻¹' s) ≤ 64*Z := by
    rw [hp.measureReal_preimage hs.nullMeasurableSet]
    change (volume.prod volume).real _ ≤ _
    rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by norm_num),
      Real.volume_real_Icc_of_le (by linarith)]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv ha)
  refine rect_le (fun y => norm_nonneg _) (hp.measurable hs) ?_ ha ?_
  · rw [hp.measure_preimage hs.nullMeasurableSet]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  intro y hy
  obtain ⟨hm,hw,hu⟩ := he (y,t) hy
  exact ⟨⟨(scene hm).1,hw⟩,hu⟩

namespace Line
variable (l : Line)

def Bill (Q W Z P : ℝ) :=
  ∀ (x : Twist) (i : Bool) (y : Chart), Scene i y →
    wedge y.1 y.2 ∈ Set.Icc Z (32*Z) →
    ‖l.field x i Q W Z y‖ ≤ (l.M/Z) * (1+|x.u|)^2 * P

variable {l} {Q W Z P H : ℝ}

lemma Bill.mono (h : l.Bill Q W Z P) (hz : 0 < Z) (hp : P ≤ H) : l.Bill Q W Z H :=
  fun x i y hs hw => (h x i y hs hw).trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg (div_pos l.mp hz).le (sq_nonneg _)))

lemma area_bill (a : Edge) (t : Tone) (U : Strip) (x : Twist) (i : Bool)
    (hz : 0 < Z) (hp : 0 ≤ P) (h : Z ≤ 4*U.area → l.Bill Q W Z P) :
    ‖∫ y in square U i, veil a t i y * l.field x i Q W Z y‖ ≤
      U.area * l.M * (1+|x.u|)^2 * (64*P) := by
  have hm := l.mp
  refine le_trans (slabs U i hz (A:=l.M/Z * (1+|x.u|)^2 * P) (by positivity) ?_) ?_
  swap
  · exact le_of_eq (by field_simp <;> ring)
  intro y hy hh
  have hw := l.active_field x i Q W hz (right_ne_zero_of_mul hh)
  have he := Strip.wedge_small (Strip.face_stock hy.1) (Strip.face_stock hy.2)
  rw [norm_mul,veil_norm,one_mul]
  exact ⟨hw,h (hw.1.trans ((le_abs_self _).trans he)) x i y (scene hy) hw⟩

theorem full_bill (a : Edge) (t : Tone) (U : Strip) (x : Twist) (i : Bool)
    {N : ℕ} (hn : 4*U.area ≤ length N) (hp : 0 ≤ P)
    (h : ∀ Z : ℝ, 0 < Z → Z ≤ 4*U.area → l.Bill Q W Z P) :
    ‖∫ y in square U i, veil a t i y * l.full x i Q W y‖ ≤
      U.area * l.M * (1+|x.u|)^2 * (64*N*P) := by
  have he : (∫ y in square U i, veil a t i y * l.full x i Q W y) =
      ∑ j ∈ range N, ∫ y in square U i, veil a t i y * l.field x i Q W (length j) y := by
    rw [←integral_finsetSum _ (fun j _ => l.field_int x i Q W a t U (length j))]
    refine setIntegral_congr_fun (square_meas U i) fun y hy => ?_
    rw [l.full_split x i Q W hy hn,mul_sum]
  rw [he]
  refine (norm_sum_le ..).trans ((sum_le_sum fun j _ =>
    area_bill a t U x i (length_pos j) hp (h _ (length_pos j))).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end Line

end MovingPlane.Average
end

/-! ### AvgFrom -/

/-! Reducing the averaged square norm to uniform estimates of localized kernel sums. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

namespace Line
variable {l : Line} {Q W U P B : ℝ} {N : ℕ}

set_option maxHeartbeats 500000 in
theorem gather (l : Line) (hq : 0 < Q) (hw : 8*Q ≤ W) {e : Strip} (he : 4*e.area ≤ W)
    (h : 2*e.W ≤ e.P) (x : Twist) (i : Bool) (t : Tone) (hB : e.cover ≤ B) :
    (∑ u ∈ span Q, power (l.edge x e h) i t B (l.stage u)) ≤
      16*Q * (30*e.area*l.M) +
      2*‖∫ y in square e i, veil (l.edge x e h) t i y * l.full (x.facing t i) i Q W y‖ := by
  let a := l.edge x e h
  let d := t.batch a i
  refine (majorize hq hw (fun u => power_nn a i t B (l.stage u))).trans ?_
  refine (collect d l.stage (major Q) hB he
    (fun u _ => (ledge_unit _).1)).trans (add_le_add ?_ ?_)
  · have hu := e.area_pos
    have hd := d.nn
    change _ * (30*e.area*d.power) ≤ _
    exact mul_le_mul (major_sum hq W) (mul_le_mul_of_nonneg_left
      (l.batch_le x e h t i) (by positivity)) (by positivity) (by positivity)
  refine le_of_eq ?_
  rw [l.average_eq x h t i (block W) l.stage (fun u => (major Q u:ℂ)) (fun _ _ => rfl) hB W]
  refine congrArg (fun z : ℂ => 2*‖z‖) ?_
  refine setIntegral_congr_fun (square_meas e i) fun y _ => ?_
  rw [full]
  refine congrArg (_ * ·) (sum_congr rfl fun u hu => ?_)
  rw [l.stage_q (mem_block.mp hu).1]

theorem bill_grade (hq : 0 < Q) (hw : 8*Q ≤ W) (hu : 4*U ≤ W)
    (hn : 4*U ≤ length N) (hp : 0 ≤ P) (hb : ∀ Z : ℝ, 0 < Z → Z ≤ 4*U → l.Bill Q W Z P) :
    l.Grade Q U (480*Q + 128*N*P) := by
  intro e h ha x i t B hB
  subst U
  have hm := l.mp
  have he := e.area_pos
  have h₁ := l.gather hq hw hu h x i t hB
  have h₂ := full_bill (l.edge x e h) t e (x.facing t i) i hn hp hb
  have h₃ := pow_le_pow_left₀ (by positivity) (x.facing_le t i) 2
  have h₄ : 1 ≤ (1+|x.u|)*(1+|t.w|) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_right (abs_nonneg _))
  have h₅ := one_le_pow₀ (n:=2) h₄
  refine h₁.trans ?_
  change _ ≤ e.area * (l.M * (480*Q + 128*N*P) * (1+|x.u|)^2) * (1+|t.w|)^2
  linarith only [h₂,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ e.area*l.M*(64*N*P) by positivity),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ e.area*l.M*(480*Q) by positivity)]

end Line

end MovingPlane.Average
end

/-! ### AvgStudy -/

/-! Embedding one localized kernel sum into a transverse family at a new pair of areas. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

namespace Line
variable {l : Line} {Q W Z V U P : ℝ} {i : Bool} {y : Chart}

structure Study (l : Line) (i : Bool) (y : Chart) (Z : ℝ) : Prop where
  pos : 0 < Z
  rate : l.rate ≤ Z
  scene : Scene i y
  wedge : MovingPlane.wedge y.1 y.2 ∈ Set.Icc Z (32*Z)

namespace Study
variable (s : Study l i y Z)
include s

lemma speed_le {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 2) : |(l.σ:ℝ)*l.M/Z * t| ≤ 4 := by
  have hp := s.pos
  rw [abs_mul,abs_div,abs_mul,abs_of_pos l.mp,abs_of_pos hp,abs_of_nonneg ht.1,
    ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  exact (mul_le_of_le_one_left ht.1 ((div_le_one s.pos).mpr s.rate)).trans
    (ht.2.trans (by norm_num))

lemma disc_le : |MovingPlane.wedge y.1 y.2 / Z| ≤ 32 := by
  have hh := div_nonneg (s.pos.le.trans s.wedge.1) s.pos.le
  rw [abs_of_nonneg hh]
  exact (div_le_iff₀ s.pos).mpr s.wedge.2

def gauge (q : ℝ) : Gauge :=
  ⟨(l.σ:ℝ)*l.M/Z * (lead i y.1/lead i y.2),
   (l.σ:ℝ)*l.M/Z * (lead i y.2/lead i y.1), MovingPlane.wedge y.1 y.2 / Z,
   max (1/16) (min q 4),s.speed_le s.scene.1,s.speed_le s.scene.2,s.disc_le,
   le_max_left _ _,max_le (by norm_num) (min_le_right ..)⟩

lemma gauge_q {q : ℝ} (hq : q ∈ Set.Icc (1/16:ℝ) 4) :
    (s.gauge q).q = q := by
  change max _ (min _ _) = _
  rw [min_eq_left hq.2,max_eq_right hq.1]

lemma drift (q : ℝ) (w m n : ℕ) :
    -((s.gauge q).u*((m:ℝ)/l.M)+(s.gauge q).v*((n:ℝ)/l.M))/(w/Z) =
    -(l.freq m:ℝ) * delta i w y - l.freq n * offset i w y := by
  have hm := l.mp
  have hz := s.pos
  simp only [gauge,freq,delta,offset,Int.cast_mul,Int.cast_natCast,div_eq_mul_inv,
    mul_inv_rev,inv_inv]
  field_simp
  ring

lemma gate_eq (w : ℕ) (q : ℝ) :
    (↑(roof ((s.gauge q).d/(w/Z))^2):ℂ) = gate w y := by
  have hz := s.pos
  have he : (s.gauge q).d/(w/Z) = MovingPlane.wedge y.1 y.2 / w := by
    rw [show (s.gauge q).d = MovingPlane.wedge y.1 y.2 / Z from rfl]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    field_simp
  rw [he,Complex.ofReal_pow,gate]

def packetVal (x : Twist) (q : ℝ) (w : ℕ) :=
  (ledge ((w/Z)/(s.gauge q).q):ℂ) * ((tile (w/Z):ℂ)*l.density x i w y)

lemma series_eq (x : Twist) (e f : Strip) (he : 2*e.W ≤ e.P) (hf : 2*f.W ≤ f.P)
    (q : ℝ) (w : ℕ) :
    series (l.edge x e he) (l.edge x.reverse f hf) Z (s.gauge q) l.k w = s.packetVal x q w := by
  rw [series,packetVal,density,inners]
  simp only [mul_sum]
  refine sum_congr (show (l.edge x e he).I = block l.M from rfl) fun m _ =>
    sum_congr (show (l.edge x.reverse f hf).I = block l.M from rfl) fun n _ => ?_
  change ((((w:ℝ)^2)⁻¹:ℝ):ℂ) * ((col l.k w).kloosterman (l.freq m) (l.freq n) *
    (l.coeff x m*l.coeff x.reverse n*(s.gauge q).eval ((m:ℝ)/l.M) ((n:ℝ)/l.M) (w/Z))) = _
  rw [Gauge.eval,Complex.ofReal_mul,Complex.ofReal_mul,s.gate_eq,s.drift,l.coeff_reverse,
    perturbed]
  ring

end Study
end Line

end MovingPlane.Average
end

/-! ### AvgCompare -/

/-! Area interpolation at fixed level using the transverse family. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

namespace Line

variable {l : Line} {i : Bool} {y : Chart} {Q W Z U V G H : ℝ}

lemma funds_eq {a b : Edge} {M : ℝ} (hm : 0 ≤ M) (hz : 0 < Z)
    (_hg : 0 ≤ G) (_hh : 0 ≤ H) (ha : a.U.area * b.U.area = Z^2) (u : ℝ) :
    funds a b (M*G*(1+|u|)^2) (M*H*(1+|u|)^2) =
      Z*M*(1+|u|)^2*Real.sqrt (G*H) := by
  rw [funds,ha]
  have he : Z^2*(M*G*(1+|u|)^2 * (M*H*(1+|u|)^2)) =
      (Z*M*(1+|u|)^2)^2 * (G*H) := by ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

namespace Study
variable (s : Study l i y Z) (x : Twist)
def eval (Q W : ℝ) (z : ℕ → ℂ) (q : ℕ → ℝ) :=
  ∑ u ∈ span Q, z u * ∑ v ∈ block W, s.packetVal x (q u) (l.k*u*v)

theorem compare (hw : 16*Z ≤ W) (hu : l.rate ≤ U) (hv : l.rate ≤ V)
    (hp : U*V = Z^2) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (h₁ : l.Grade Q U G) (h₂ : l.Grade Q V H)
    {z : ℕ → ℂ} (h : ∀ u ∈ span Q, ‖z u‖ ≤ 1) (q : ℕ → ℝ) :
    ‖s.eval x Q W z q‖ ≤ l.M/Z * (1+|x.u|)^2 * (tax fixed 2 * Real.sqrt (G*H)) := by
  have hz := s.pos
  obtain ⟨w⟩ := windows_exist (l.rate_pos.trans_le hu) (l.rate_pos.trans_le hv)
    hz (by rw [hp]; linarith [sq_nonneg Z])
  let a := l.edge x w.left w.half₁
  let b := l.edge x.reverse w.right w.half₂
  have ha : a.U.area = U := w.one
  have hb : b.U.area = V := w.two
  have hu' := l.rate_pos.trans_le hu
  have hv' := l.rate_pos.trans_le hv
  have hr : a.rate*V ≤ 4*Z^2 := by
    change l.rate * V ≤ _
    nlinarith only [hp,mul_le_mul_of_nonneg_right hu hv'.le,sq_nonneg Z]
  have hs : b.rate*U ≤ 4*Z^2 := by
    change l.rate * U ≤ _
    nlinarith only [hp,mul_le_mul_of_nonneg_right hv hu'.le,sq_nonneg Z]
  have hm : Match a b Z := w.matching rfl rfl hr hs
  have hX := h₁ _ w.half₁ w.one x false
  have hY := h₂ _ w.half₂ w.two x.reverse true
  have hM := l.mp
  have ht := Mean.transfer hm hw h hX hY (by positivity) (by positivity)
    (fun u => s.gauge (q u))
  have h₀ : a.U.area * b.U.area = Z^2 := by rw [ha,hb,hp]
  have he : (∑ u ∈ span Q, z u * ∑ v ∈ block W,
      series a b Z (s.gauge (q u)) (l.stage u).k ((l.stage u).q*v)) = s.eval x Q W z q := by
    refine sum_congr rfl fun u hu => ?_
    rw [l.stage_q (span_iff.mp hu).1]
    exact congrArg (z u * ·) (sum_congr rfl fun v _ => s.series_eq x _ _ w.half₁ w.half₂ (q u) _)
  rw [he,Twist.reverse_abs,funds_eq hM.le hz hg hh h₀,h₀] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
  refine ht.trans_eq ?_
  field_simp
  <;> ring

end Study
end Line

end MovingPlane.Average
end

/-! ### AvgSplit -/

/-! Covering a level interval by two shorter intervals for application of the mean estimate. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

lemma extract {D W : ℝ} (hd : 0 < D) (f : ℕ → ℂ)
    (h : ∀ u ∈ block W, f u ≠ 0 → (u:ℝ) ∈ Set.Icc D (64*D)) :
    ∃ E ∈ Set.Icc D (8*D), ∃ z : ℕ → ℂ, (∀ u, ‖z u‖ ≤ 1) ∧
      ‖∑ u ∈ block W, f u‖ ≤ 2*‖∑ u ∈ span E, z u*f u‖ := by
  let A := (block W).filter (fun u => u ∈ span D)
  let B := (block W).filter (fun u => u ∈ span (8*D) ∧ u ∉ span D)
  have ha : A ⊆ span D := fun _ hu => (mem_filter.mp hu).2
  have hb : B ⊆ span (8*D) := fun _ hu => (mem_filter.mp hu).2.1
  have he : ∑ u ∈ block W, f u = (∑ u ∈ A, f u) + ∑ u ∈ B, f u := by
    have hs : A ∪ B ⊆ block W := union_subset (filter_subset ..) (filter_subset ..)
    have hh : Disjoint A B := disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_filter.mp h₂).2.2 (ha h₁)
    rw [←sum_union hh]
    symm
    refine sum_subset hs fun u hu he => by_contra fun hf => he ?_
    obtain ⟨hl,hr⟩ := h _ hu hf
    have hp := (mem_block.mp hu).1
    rw [mem_union]
    by_cases hx : u ∈ span D
    · exact Or.inl (mem_filter.mpr ⟨hu,hx⟩)
    have hm : 8*D ≤ u := le_of_not_ge fun ht => hx (span_iff.mpr ⟨hp,hl,ht⟩)
    exact Or.inr (mem_filter.mpr ⟨hu,span_iff.mpr ⟨hp,hm,by linarith only [hr]⟩,hx⟩)
  have hk : ∃ E ∈ Set.Icc D (8*D), ∃ T : Finset ℕ, T ⊆ span E ∧
      ‖∑ u ∈ block W, f u‖ ≤ 2*‖∑ u ∈ T, f u‖ := by
    rw [he]
    rcases le_total ‖∑ u ∈ B, f u‖ ‖∑ u ∈ A, f u‖ with hh|hh
    · exact ⟨D,⟨le_rfl,by linarith⟩,A,ha,(norm_add_le ..).trans (by linarith only [hh])⟩
    exact ⟨8*D,⟨by linarith,le_rfl⟩,B,hb,(norm_add_le ..).trans (by linarith only [hh])⟩
  obtain ⟨E,hE,T,hT,ht⟩ := hk
  refine ⟨E,hE,fun u => if u ∈ T then 1 else 0,fun u => ?_,?_⟩
  · by_cases hu : u ∈ T <;> simp [hu]
  have hs : (∑ u ∈ span E, (if u ∈ T then (1:ℂ) else 0)*f u) = ∑ u ∈ T, f u := by
    simp only [ite_mul,one_mul,zero_mul,←sum_filter]
    congr 1
    ext u
    rw [mem_filter]
    exact and_iff_right_of_imp (fun hu => hT hu)
  rw [hs]; exact ht

namespace Line
variable {l : Line} {i : Bool} {y : Chart} {Z W Q D : ℝ}

def Fits (l : Line) (Q Z G H : ℝ) :=
  ∃ U V, l.rate ≤ U ∧ l.rate ≤ V ∧ U*V = Z^2 ∧ l.Grade Q U G ∧ l.Grade Q V H

def importCost (G H : ℝ) := 2*(tax fixed 2 * Real.sqrt (G*H))

lemma import_nn (G H : ℝ) : 0 ≤ importCost G H :=
  mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans (tax_one _ _)) (Real.sqrt_nonneg _))

lemma Study.split (s : Study l i y Z) (x : Twist) {G H : ℝ}
    (hd : 0 < D) (hw : 16*Z ≤ W) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (h : ∀ E ∈ Set.Icc D (8*D), l.Fits E Z G H)
    {f z : ℕ → ℂ} (q : ℕ → ℝ) (hz : ∀ u, ‖z u‖ ≤ 1)
    (hs : ∀ u ∈ block W, f u ≠ 0 → (u:ℝ) ∈ Set.Icc D (64*D))
    (he : ∀ u ∈ block W, (u:ℝ) ∈ Set.Icc D (64*D) →
      f u = z u * ∑ v ∈ block W, s.packetVal x (q u) (l.k*u*v)) :
    ‖∑ u ∈ block W, f u‖ ≤ l.M/Z * (1+|x.u|)^2 * importCost G H := by
  have h₀ : (∑ u ∈ block W, f u) = ∑ u ∈ block W, (if u ∈ block W then f u else 0) :=
    sum_congr rfl fun u hu => (ite_eq_left hu).symm
  let F (u : ℕ) := if u ∈ block W then f u else 0
  obtain ⟨E,hE,b,hb,hf⟩ := extract hd F (fun u hu hh =>
    hs _ hu (by simpa only [F,ite_eq_left hu] using hh))
  let c (u : ℕ) := if u ∈ block W ∧ (u:ℝ) ∈ Set.Icc D (64*D) then b u*z u else 0
  have hc (u : ℕ) (_ : u ∈ span E) : ‖c u‖ ≤ 1 := by
    unfold c
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hz u)).trans (hb _)
    simp
  rw [h₀]
  change ‖∑ u ∈ block W, F u‖ ≤ _
  obtain ⟨U,V,hu,hv,hp,h₁,h₂⟩ := h E hE
  have hv' : (∑ u ∈ span E, b u * F u) = s.eval x E W c q := by
    refine sum_congr rfl fun u _ => ?_
    by_cases h' : u ∈ block W
    · by_cases ha : (u:ℝ) ∈ Set.Icc D (64*D)
      · simp only [F,ite_eq_left h',c,ite_eq_left (And.intro h' ha),he _ h' ha,mul_assoc]
      have h'₀ : f u = 0 := by_contra (fun h₀ : f u ≠ 0 => ha (hs u h' h₀))
      simp only [F,h'₀,c,ha,and_false,ite_false,ite_self,mul_zero,zero_mul]
    simp [F,h',c]
  rw [hv'] at hf
  refine hf.trans ((mul_le_mul_of_nonneg_left
    (s.compare x hw hu hv hp hg hh h₁ h₂ hc q) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [importCost]
  ring

end Line

end MovingPlane.Average
end

/-! ### AvgExchange -/

/-! Switching from one divisor of the lower left entry to its complementary divisor. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

namespace Line
variable {l : Line} {i : Bool} {y : Chart} {Z W Q G H : ℝ}

lemma field_swap (l : Line) (x : Twist) (i : Bool) (Q W Z : ℝ) (y : Chart) :
    l.field x i Q W Z y =
      ∑ u ∈ block W, ∑ v ∈ block W, (major Q v:ℂ) *
        ((tile ((↑(l.k*u*v:ℕ):ℝ)/Z):ℂ) * l.density x i (l.k*u*v) y) := by
  unfold field
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [mul_right_comm l.k v u]

lemma major_abs (Q : ℝ) (u : ℕ) : ‖(major Q u:ℂ)‖ ≤ 1 := by
  rw [major,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ledge_unit _).1]
  exact (ledge_unit _).2

lemma major_active (hq : 0 < Q) {u : ℕ} (hu : (major Q u:ℂ) ≠ 0) :
    (u:ℝ) ∈ Set.Icc (Q/2) (16*Q) := by
  have ht : (u:ℝ)/Q ∈ Set.Icc (1/2:ℝ) 16 := by_contra fun hh =>
    hu (by rw [major,ledge_out hh,Complex.ofReal_zero])
  exact ⟨by linarith only [(le_div_iff₀ hq).mp ht.1],(div_le_iff₀ hq).mp ht.2⟩

theorem stay (hq : 0 < Q) (hz : 0 < Z) (hr : l.rate ≤ Z) (hw : 16*Z ≤ W)
    (hg : 0 ≤ G) (hh : 0 ≤ H) (h : ∀ E ∈ Set.Icc (Q/2) (4*Q), l.Fits E Z G H) :
    l.Bill Q W Z (importCost G H) := by
  intro x i y hs hy
  let s : Study l i y Z := ⟨hz,hr,hs,hy⟩
  unfold field
  refine s.split x (D:=Q/2) (by positivity) hw hg hh (fun E hE =>
    h E ⟨hE.1,by linarith only [hE.2]⟩) (fun _ => 1) (major_abs Q) ?_ ?_
  · intro u _ hu
    have hu' := major_active hq (left_ne_zero_of_mul hu)
    exact ⟨hu'.1,by linarith only [hu'.2,hq]⟩
  intro u _ _
  refine congrArg (_ * ·) (sum_congr rfl fun v _ => ?_)
  rw [Study.packetVal,s.gauge_q (by norm_num : (1:ℝ) ∈ Set.Icc (1/16:ℝ) 4),div_one]
  by_cases ht : (↑(l.k*u*v:ℕ):ℝ)/Z ∈ Set.Icc (5/4:ℝ) 2
  · rw [ledge_one (show (↑(l.k*u*v:ℕ):ℝ)/Z ∈ Set.Icc (1:ℝ) 8 from
      ⟨by linarith only [ht.1],by linarith only [ht.2]⟩),Complex.ofReal_one,one_mul]
  simp only [tile_out ht,Complex.ofReal_zero,zero_mul,mul_zero]

def lower (l : Line) (Q Z : ℝ) := Z/(16*l.k*Q)

lemma lower_pos (l : Line) (hq : 0 < Q) (hz : 0 < Z) : 0 < l.lower Q Z := by
  have := l.kp
  unfold lower
  positivity

lemma narrow (l : Line) (hq : 0 < Q) (hz : 0 < Z) {u v : ℕ}
    (hv : (major Q v:ℂ) ≠ 0) (ht : (tile ((↑(l.k*u*v:ℕ):ℝ)/Z):ℂ) ≠ 0) :
    (u:ℝ) ∈ Set.Icc (l.lower Q Z) (64*l.lower Q Z) := by
  obtain ⟨hl,hu⟩ := major_active hq hv
  have h₀ : (↑(l.k*u*v:ℕ):ℝ)/Z ∈ Set.Icc (5/4:ℝ) 2 := by_contra fun he =>
    ht (by rw [tile_out he,Complex.ofReal_zero])
  have hp := (le_div_iff₀ hz).mp h₀.1
  have hm := (div_le_iff₀ hz).mp h₀.2
  push_cast at hp hm
  have hk : 0 < (l.k:ℝ) := by exact_mod_cast l.kp
  unfold lower
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hp,hz,mul_le_mul_of_nonneg_left hu (show 0 ≤ (l.k:ℝ)*u by positivity)]
  rw [←mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [hm,mul_le_mul_of_nonneg_left hl (show 0 ≤ (l.k:ℝ)*u by positivity)]

theorem exchange (hq : 0 < Q) (hz : 0 < Z) (hr : l.rate ≤ Z) (hw : 16*Z ≤ W)
    (hg : 0 ≤ G) (hh : 0 ≤ H) (h : ∀ E ∈ Set.Icc (l.lower Q Z) (8*l.lower Q Z), l.Fits E Z G H) :
    l.Bill Q W Z (importCost G H) := by
  intro x i y hs hy
  let s : Study l i y Z := ⟨hz,hr,hs,hy⟩
  have hd := l.lower_pos hq hz
  rw [field_swap]
  refine s.split x hd hw hg hh h (fun u => u/(16*l.lower Q Z))
    (z:=fun _ => 1) (fun _ => (norm_one (α:=ℂ)).le) ?_ ?_
  · intro u _ hu
    obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero hu
    exact l.narrow hq hz (left_ne_zero_of_mul hv)
      (left_ne_zero_of_mul (right_ne_zero_of_mul hv))
  intro u hu he
  have hp : 0 < (u:ℝ) := Nat.cast_pos.mpr (mem_block.mp hu).1
  have hu' : (u:ℝ)/(16*l.lower Q Z) ∈ Set.Icc (1/16:ℝ) 4 :=
    ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [he.1]),
     (div_le_iff₀ (by positivity)).mpr (by linarith only [he.2])⟩
  rw [one_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [Study.packetVal,s.gauge_q hu',major]
  have hk : 0 < (l.k:ℝ) := by exact_mod_cast l.kp
  have hc : (↑(l.k*u*v:ℕ):ℝ)/Z/(u/(16*l.lower Q Z)) = v/Q := by
    rw [lower]
    push_cast
    field_simp
  rw [hc]

end Line

end MovingPlane.Average
end
