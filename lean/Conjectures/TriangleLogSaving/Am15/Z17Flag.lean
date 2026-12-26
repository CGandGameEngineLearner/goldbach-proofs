import Conjectures.TriangleLogSaving.Am15.Z16Fund

section PartFlag
noncomputable section
namespace Many
open Osc Complex MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j : ℝ} {z : ℂ}

lemma power16 {F : X K → ℝ} {A : ℝ} (h : Mom (law K) 32 F A) :
    Mom (law K) 2 (fun x => F x ^ 16) (A^16) := by
  apply Mom.from_mono (by decide) (pow_nonneg h.nn _)
    (h.meas.aemeasurable.pow_const _).aestronglyMeasurable h.power_int
  · exact Filter.Eventually.of_forall fun x => by rw [norm_pow,← pow_mul]
  rw [← pow_mul];exact h.power

def Spec.flag (S : Spec K) (b : Base) (j : ℝ) (x : X K) :=
  2*nearZero (b.w (-1030000)) (S.bright x j).re + (b.w 1030001*S.loopCost j x)^16
lemma Spec.flag_nn (S : Spec K) (b : Base) (j : ℝ) (x : X K) : 0 ≤ S.flag b j x := add_nonneg (mul_nonneg zero_le_two (nearZero_bounds (b.p _) _).1) (by positivity)

lemma Bench.flag_mom (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999)) :
    Mom (law K) 2 (S.flag b j) (b.w (-509998)) := by
  have hu := (h.rare j).const_mul (2:ℝ)
  rw [Real.norm_eq_abs,abs_of_pos zero_lt_two] at hu
  have hv := (h.loop_mom ha).const_mul (b.w 1030001)
  rw [Real.norm_eq_abs,abs_of_nonneg (b.nn _),b.prod] at hv
  have hw := power16 hv
  rw [b.pow] at hw
  exact (hu.add hw).weak (b.add_le (b.mul_le b.w2 le_rfl (b.nn _)
    (k := -509999) (by decide)) le_rfl (by decide) (by decide))

lemma check_flag {d m C y : ℝ} (hd : 0 < d) (hm : 0 ≤ m) (_hc : 0 ≤ C)
    (hf : 6 ≤ m*d) (hy : |y| ≤ 6*C) : 1 ≤ 2*nearZero d y + (m*C)^16 := by
  rcases le_total |y| d with ht|ht
  · exact (nearZero_high hd ht).trans (le_add_of_nonneg_right (by positivity))
  have hw : 1 ≤ m*C := by
    apply le_of_mul_le_mul_left _ (show 0 < (6:ℝ) by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (ht.trans hy) hm]
  exact (one_le_pow₀ hw).trans (le_add_of_nonneg_left
    (mul_nonneg zero_le_two (nearZero_bounds hd y).1))

lemma check_flag_base {i k : ℤ} (h : 6 ≤ b.w 1) (e : k+i=1)
    {C y : ℝ} (hc : 0 ≤ C) (hy : |y| ≤ 6*C) :
    1 ≤ 2*nearZero (b.w i) y + (b.w k*C)^16 :=
  check_flag (b.p i) (b.nn k) hc (by rw [b.prod,e];exact h) hy

lemma Bench.flag_high (h : Bench S b j) (x : X K) (hz : z ∈ tile j 1)
    (he : S.bright x z = 0) : 1 ≤ S.flag b j x :=
  check_flag_base (b := b) (i := -1030000) (k := 1030001)
    (h.fund.num (by norm_num)) (by decide) (edge_nn j _) (at_zero (h.cell.pack.hol x) hz he)
end Many
end
end PartFlag

section PartPrices
noncomputable section
namespace Many
open Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S T : Spec K} {b : Base} {a c m u : ℤ} {j k l : ℝ} {f g : ℂ → ℂ}

lemma Bench.focus (h : Bench S b j) (hf : Weigh j l f) (hl : Level S b j a) :
    Mom (law K) 2 (S.focus b j j f) (b.w 300) := by
  apply (h.fund.single hf.freq j).apply (h.cell.focus hf b j).form (by decide)
    (i := 1+255) _ (by decide)
  filter_upwards [h.ae] with p hp
  exact (hp.1.size hl hp.2).face (h.fund.front hf p) (soft_basic l p)

lemma Bench.exchange (h : Bench S b j) (h' : Bench T b j) (hf : Weigh j l f)
    (hl : Level S b j 100000) (hl' : Level T b j 100000) :
    Mom (law K) 2 (fun x => S.focus b j j f x - T.focus b j j f x) (b.w (-620000)) := by
  have he := (h.cell.focus hf b j).form.diff (h'.cell.focus hf b j).form
  apply (h.fund.single hf.freq j).apply he (by decide) (i := 1+ -630000) _ (by decide)
  filter_upwards [h.ae,h'.ae] with p hp hp'
  simp only [← mul_sub]
  exact (hp.1.exchange hp'.1 hl hl' hp.2).face (h.fund.front hf p) (soft_basic l p)

lemma Bench.exchangeTwo (h : Bench S b j) (g₁ : Bench S b k)
    (h' : Bench T b j) (g₂ : Bench T b k)
    (hf : Weigh j l f) (hg : Weigh k l g)
    (hl : Level S b j 100000) (hk : Level S b k 100000)
    (hl' : Level T b j 100000) (hk' : Level T b k 100000) (hd : |k-j| ≤ b.w 1000) :
    Mom (law K) 2 (fun x =>
      project S.g.body (paired (S.smooth b j j f) (S.smooth b k j g)) x -
      project T.g.body (paired (T.smooth b j j f) (T.smooth b k j g)) x) (b.w (-500000)) := by
  have he := (h.cell.focusTwo g₁.cell hf hg b j j).diff (h'.cell.focusTwo g₂.cell hf hg b j j)
  apply (h.fund.combo hf.freq j k).apply he (by decide) (i := 2+ -510000) _ (by decide)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.ae,
    Measure.quasiMeasurePreserving_snd.ae g₁.ae,
    Measure.quasiMeasurePreserving_fst.ae h'.ae,
    Measure.quasiMeasurePreserving_snd.ae g₂.ae] with w hp hr hp' hr'
  simp only [← mul_sub]
  exact (hp.1.exchangeTwo hr.1 hp'.1 hr'.1 hl hk hl' hk' hp.2 hr.2 hd).face
    (h.fund.pair hf hg w) (blend_basic l j w)

lemma Bench.apart (h : Bench S b j) (h' : Bench S b k) (hf : Weigh j l f)
    (hg : Weigh k l g) (hl : Level S b j a) (hk : Level S b k c)
    (hd : Apart b K j k a c m) (hu : u = 0 ∨ a = 100000 ∧ u = 650000) :
    Mom (law K) 1 (depart S.g.body (S.smooth b j j f) (S.smooth b k k g))
      (b.w (400-m-min m u)) := by
  apply Mom.halve
  apply (h.fund.duet hf.freq j k).apply (h.cell.swing h'.cell hf hg b)
    le_rfl (i := 2+(370-m-min m u)) _ (by omega)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.ae,
    Measure.quasiMeasurePreserving_snd.ae h'.ae] with w hp hr
  exact (hp.1.swing hr.1 hl hk hp.2 hr.2 hd hu).face (h.fund.pair hf hg w) (double_basic l w)
end Many
end
end PartPrices

section PartRegularPrice
noncomputable section
namespace Many
open Osc
open scoped Classical
open MeasureTheory
variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ} {a : ℤ} {f : ℂ → ℂ}

lemma Grid.scale_min (g : Grid K) : 1 ≤ 2*g.scale^2 := by
  have hc : (block g.Q).card ≤ step g.Q := by
    have ht := Finset.card_filter_le (Finset.Icc 1 (step g.Q)) (PrimeRows.free g.Q)
    simpa [block,roughs,Nat.card_Icc] using ht
  have hr : ((block g.Q).card:ℝ) ≤ step g.Q := by exact_mod_cast hc
  rw [g.scale_sq,Grid.factor,← mul_div_assoc]
  exact (le_div_iff₀ (by have := block_pos g.Q;positivity)).mpr (by linarith)

lemma Level.gain (h : Level S b k a) (hr : Ready S.g b) (D : Set ℂ) :
    Gain D (fun _ => S.ratio k^2) (b.w 27000000) := by
  apply const_gain
  have hp := mul_pos (mul_pos (Real.sqrt_pos.mpr S.g.logpos) h.pos) (step_pos' S.g.Q)
  have he := b.mul_le (b.mul_le hr.sqrt.le ((S.amp_le k).trans hr.cap)
    h.pos.le (k := 1200001) le_rfl) hr.period (Nat.cast_nonneg _) (k := 1200002) le_rfl
  have hy := b.mul_le b.w2 ((pow_le_pow_left₀ hp.le he 2).trans_eq (b.pow _ _))
    (sq_nonneg _) (k := 27000000) (by decide)
  rw [Spec.ratio,Spec.alpha,mul_assoc,← mul_inv,← div_eq_mul_inv,div_div,
    div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp 2),one_mul]
  exact (le_mul_of_one_le_right (sq_nonneg _) S.g.scale_min).trans
    (by rw [← mul_assoc,mul_comm _ 2]; exact mul_le_mul_of_nonneg_right hy (sq_nonneg _))

lemma Bench.error (h : Bench S b j) (hf : Weigh j l f) (hl : l ≤ b.w 3000000)
    (ha : Level S b k a) :
    Mom (law K) 4 (fun x => S.reader j f x - S.smooth b j k f x) (b.w (-400000000)) := by
  have ht := h.fund.test hf hl
  have hr := h.cell.table.rooted (ht.sub.trans interior_subset)
  exact (h.cell.pack.error_ge (ha.gain h.armed.toReady _) ht hr
    (horizon_ge b)).weak (h.fund.regular_error j)
end Many
end
end PartRegularPrice

section PartReader
noncomputable section
namespace Many
open Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ} {a : ℤ} {f : ℂ → ℂ}

def Spec.mean (S : Spec K) (j : ℝ) (f : ℂ → ℂ) := project S.g.body (S.reader j f)

lemma Bench.log (h : Bench S b j) : Real.log (Real.log K) ≤ b.w 1 := by
  have hh : Real.log K ≤ horizon b := h.armed.log.trans_le (b.le (by decide))
  exact ((Real.log_le_log S.g.logpos (hh.trans (le_add_of_nonneg_left zero_le_one))).trans
    (le_add_of_nonneg_left zero_le_one)).trans h.fund.log

lemma Bench.count (h : Bench S b j) :
    Mom (law K) 4 (S.reader j (cover j)) (b.w 2) := by
  have hm := h.cell.count
  exact hm.weak (b.mul_le h.reserve.count h.log (Real.log_nonneg (by linarith [h.cell.log])) le_rfl)

lemma Bench.dom (h : Bench S b j) (hm : AEStronglyMeasurable (S.reader j f) (law K))
    (hd : ∀ z ∈ tile j 4, ‖f z‖ ≤ 10^12 * (cover j z).re) :
    Mom (law K) 4 (S.reader j f) (b.w 3) := by
  have he := h.cell.table.dominated (by positivity) hd
  exact (h.count.to_norm.scale_major (by positivity : (0:ℝ) ≤ 10^12)
    hm (Eventually.of_forall he)).weak
    (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) le_rfl)

lemma Bench.reader (h : Bench S b j) (hf : Weigh j l f) :
    Mom (law K) 4 (S.reader j f) (b.w 3) := by
  have ht := hf.test
  have hr := h.cell.table.rooted (ht.sub.trans interior_subset)
  exact h.dom (h.cell.pack.rooted_meas (unit_gain ht.one) ht hr)
    (fun z _ => hf.dom z)

lemma Bench.mean (h : Bench S b j) (hf : Weigh j l f) : Mom (law K) 4 (S.mean j f) (b.w 3) :=
  (h.reader hf).reduce _

lemma Bench.smooth (h : Bench S b j) (hf : Weigh j l f) (hl : l ≤ b.w 3000000)
    (ha : Level S b k a) : Mom (law K) 4 (S.smooth b j k f) (b.w 4) :=
  ((h.reader hf).via_diff (h.error hf hl ha).swap).weak (b.add le_rfl (by decide))

lemma Bench.mean_error (h : Bench S b j) (hf : Weigh j l f) (hl : l ≤ b.w 3000000)
    (ha : Level S b k a) :
    Mom (law K) 4 (fun x => S.mean j f x - S.focus b j k f x) (b.w (-400000000)) :=
  ((h.error hf hl ha).reduce S.g.body).eq_ae
    (project_sub _ (h.reader hf) (h.smooth hf hl ha))
end Many
end
end PartReader

section PartCountCut
noncomputable section
namespace Many
open Osc Complex Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j : ℝ}

def Spec.lamp (S : Spec K) (j R : ℝ) :=
  regular (tile j 4) (fun _ => 1) (cover j) S.bright R
def Spec.cutoff (S : Spec K) (b : Base) (j : ℝ) (x : X K) :=
  S.lamp j (horizon b) x - S.lamp j (horizon b)⁻¹ x

lemma Bench.high_end (h : Bench S b j) :
    Mom (law K) 4 (fun x => S.reader j (cover j) x - S.lamp j (horizon b) x)
      (b.w (-400000000)) := by
  have ht := (cover_test j).weak
    ((h.fund.num (by norm_num)).trans (b.le (show (1:ℤ) ≤ 27000000 by decide)))
  have hr := h.cell.table.rooted (ht.sub.trans interior_subset)
  exact (h.cell.pack.error_ge (unit_gain ht.one) ht hr (horizon_ge b)).weak
    (h.fund.regular_error _)

lemma Bench.low_end (h : Bench S b j) :
    Mom (law K) 4 (S.lamp j (horizon b)⁻¹) (b.w (-400000000)) := by
  have ht := cover_test j
  have he := b.mul_le (b.mul_le h.armed.period h.reserve.rate
    (zero_le_one.trans (field_one _ S.g.lo)) (k := 2) le_rfl) h.armed.log.le S.g.logpos.le
    (k := 2400002) le_rfl
  have hh := h.cell.pack.reg_mom (unit_gain ht.one) ht
    (inv_nonneg.mpr (horizon_nonneg b)) (b.nn 2400002) (fun z hz => by
      simp only [Real.sqrt_one,one_mul];exact ((h.cell.derivative z hz).weak he).to_norm)
  apply hh.weak
  rw [horizon,b.inv,div_eq_mul_inv]
  have h₁ := b.mul_le (h.fund.num (show (10000:ℝ) ≤ 10^80 by norm_num)) le_rfl
    (b.nn (-24000000000)) (k := -23999999999) le_rfl
  have h₂ := b.mul_le h₁ h.fund.invmass (inv_nonneg.mpr mass_pos.le)
    (k := -23999999998) le_rfl
  have h₃ := b.mul_le le_rfl ((tile_vol j).trans h.fund.area)
    measureReal_nonneg (i := 2400002) (k := 2400003) le_rfl
  exact b.mul_le h₂ h₃ (mul_nonneg (b.nn _) measureReal_nonneg) (by decide)

lemma Bench.cutoff_error (h : Bench S b j) :
    Mom (law K) 4 (fun x => S.reader j (cover j) x - S.cutoff b j x)
      (b.w (-390000000)) := by
  simp only [Spec.cutoff,sub_sub_eq_add_sub,add_sub_right_comm]
  exact (h.high_end.add h.low_end).weak (b.add (by decide) (by decide))
end Many
end
end PartCountCut

section PartCutMax
noncomputable section
namespace Many
open Osc Complex MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j : ℝ}

lemma Bench.cutoff_aux (h : Bench S b j) (x : X K) {R : ℝ} (hr : 1 ≤ R)
    (hg : lg R ≤ b.w 1) : ‖S.lamp j R x-S.lamp j R⁻¹ x‖ ≤ b.w 6 := by
  have ht := cover_test j
  have hp := zero_lt_one.trans_le hr
  have hu := inv_le_one_of_one_le₀ hr
  have he := low_bound (unit_gain ht.one) ht (h.cell.pack.hol x)
    (inv_pos.mpr hp) (hu.trans hr)
  have hhlog : Real.log (R/(R)⁻¹) ≤ b.w 2 := by
    rw [div_inv_eq_mul,Real.log_mul hp.ne' hp.ne']
    have hh : Real.log (R) ≤ b.w 1 :=
      ((Real.log_le_log hp (le_add_of_nonneg_left zero_le_one)).trans
        (le_add_of_nonneg_left zero_le_one)).trans hg
    exact b.add_le hh hh le_rfl le_rfl
  have hh := b.mul_le (h.fund.num (show 4*(10000:ℝ)^2 ≤ 10^80 by norm_num))
    ((tile_vol j).trans h.fund.area) measureReal_nonneg (k := 2) le_rfl
  have hj := he.trans (b.mul_le hh hhlog (Real.log_nonneg
    ((one_le_div (inv_pos.mpr hp)).mpr (hu.trans hr))) (k := 4) le_rfl)
  rw [Spec.lamp,Spec.lamp,regular,regular,← sub_div,neg_sub_neg,norm_div,
    norm_sub_rev,norm_real,Real.norm_eq_abs,abs_of_pos mass_pos,div_eq_mul_inv]
  exact b.mul_le hj h.fund.invmass (inv_nonneg.mpr mass_pos.le) (by decide)

lemma Bench.cutoff_max (h : Bench S b j) (x : X K) :
    ‖S.cutoff b j x‖ ≤ b.w 6 := h.cutoff_aux x (horizon_ge b) h.fund.log
end Many
end
end PartCutMax

section PartOmit
noncomputable section
namespace Many
open Osc Complex MeasureTheory Finset
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j l T : ℝ}

lemma Bench.rare_point (h : Bench S b j) (ht : 1 ≤ T) (hl : 2 ≤ l) (x : X K) :
    ‖S.reader j (piece j T l) x‖ ≤ 10^12 *
      (‖S.reader j (cover j) x-S.cutoff b j x‖ + b.w 6 * S.flag b j x) := by
  by_cases hu : ∃ z ∈ tile j 1, S.bright x z = 0
  · obtain ⟨z,hz,he⟩ := hu
    apply (h.cell.table.dominated (by positivity : (0:ℝ) ≤ 10^12)
      (fun w _ => (weigh_piece j ht hl).dom w) x).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add le_rfl ((h.cutoff_max x).trans (le_mul_of_one_le_right
        (b.nn _) (h.flag_high x hz he))))
  have he : S.reader j (piece j T l) x = 0 := by
    rw [Spec.reader,h.cell.table.eq,trace]
    refine sum_eq_zero fun z hz => mul_eq_zero_of_right _ (Classical.byContradiction ?_)
    intro hn
    have hs := tile_of_flat hl (piece_sup j T l (subset_tsupport _ hn))
    exact hu ⟨z,hs,((h.cell.table.finite x).mem_toFinset.mp hz).2⟩
  rw [he,norm_zero]
  exact mul_nonneg (by positivity) (add_nonneg (norm_nonneg _)
    (mul_nonneg (b.nn _) (S.flag_nn ..)))

lemma Bench.omit (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999))
    (ht : 1 ≤ T) (hl : 2 ≤ l) :
    Mom (law K) 2 (S.reader j (piece j T l)) (b.w (-500000)) := by
  have hf := (h.flag_mom ha).const_mul (b.w 6)
  rw [Real.norm_eq_abs,abs_of_nonneg (b.nn _),b.prod] at hf
  have hm := (h.cutoff_error.short.to_norm.add hf).weak
    (b.add (k := -509990) (by decide) (by decide))
  exact (hm.scale_major (by positivity : (0:ℝ) ≤ 10^12)
    (h.reader (weigh_piece j ht hl)).meas
    (Filter.Eventually.of_forall (h.rare_point ht hl))).weak
    (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (by decide))
end Many
end
end PartOmit

section PartTransfer
noncomputable section
namespace Many
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S T : Spec K} {b : Base} {j k l v : ℝ} {a c : ℤ} {f g : ℂ → ℂ}

def Spec.correlation (S : Spec K) (j k : ℝ) (f g : ℂ → ℂ) :=
  corr S.g.body (S.reader j f) (S.reader k g)

lemma Bench.ip_error (h : Bench S b j) (h' : Bench S b k)
    (hf : Weigh j l f) (hg : Weigh k l g) (hl : l ≤ b.w 3000000)
    (ha : Level S b v a) {w : ℝ} (hc : Level S b w c) :
    ‖ip (S.reader j f) (S.reader k g) -
      ip (S.smooth b j v f) (S.smooth b k w g)‖ ≤ b.w (-390000000) := by
  have hm := (h.reader hf).short.ip_diff (h'.reader hg).short
    (h.smooth hf hl ha).short (h'.smooth hg hl hc).short
    (h.error hf hl ha).short (h'.error hg hl hc).short
  rw [b.prod,b.prod] at hm
  exact hm.trans (b.add (by decide) (by decide))

lemma Bench.corr_error (h : Bench S b j) (h' : Bench S b k)
    (hf : Weigh j l f) (hg : Weigh k l g) (hl : l ≤ b.w 3000000)
    (ha : Level S b j a) (hc : Level S b k c) :
    ‖S.correlation j k f g -
      corr S.g.body (S.smooth b j j f) (S.smooth b k k g)‖ ≤ b.w (-380000000) := by
  have hm := (h.mean hf).short.ip_diff (h'.mean hg).short
    ((h.smooth hf hl ha).reduce S.g.body).short ((h'.smooth hg hl hc).reduce S.g.body).short
    (h.mean_error hf hl ha).short (h'.mean_error hg hl hc).short
  rw [b.prod,b.prod] at hm
  rw [Spec.correlation,corr,corr,sub_sub_sub_comm]
  exact b.lift_sub (h.ip_error h' hf hg hl ha hc) (hm.trans (b.add (k := -390000000)
    (by decide) (by decide))) (by decide) (by decide)

lemma Bench.corr_size (h : Bench S b j) (h' : Bench S b k)
    (hf : Weigh j l f) (hg : Weigh k l g) :
    ‖S.correlation j k f g‖ ≤ b.w 7 := by
  have hv := (h.reader hf).mul_one (h'.reader hg).conj
  have hx := (h.mean hf).mul_one (h'.mean hg).conj
  exact b.lift_sub (hv.mean.trans_eq (b.prod _ _))
    (hx.mean.trans_eq (b.prod _ _)) le_rfl le_rfl

lemma Bench.mean_diff (h : Bench S b j) (h' : Bench T b j) (hf : Weigh j l f)
    (hl : l ≤ b.w 3000000) (ha : Level S b j 100000) (hc : Level T b j 100000) :
    Mom (law K) 2 (fun x => S.mean j f x - T.mean j f x) (b.w (-610000)) :=
  (h.mean_error hf hl ha).short.thru (h.exchange h' hf ha hc)
    (h'.mean_error hf hl hc).short (by decide) (by decide) (by decide)

lemma Bench.diagonal (h : Bench S b j) (h' : Bench T b j) (hf : Weigh j l f)
    (hl : l ≤ b.w 3000000) (ha : Level S b j 100000) (hc : Level T b j 100000) :
    ‖ev (S.reader j f)-ev (T.reader j f)‖ ≤ b.w (-610000) := by
  rw [ev,ev,project_mean S.g.body (h.reader hf).int,project_mean T.g.body (h'.reader hf).int]
  exact (h.mean hf).ev_sub (h'.mean hf) (h.mean_diff h' hf hl ha hc)
end Many
end
end PartTransfer

section PartTruePair
noncomputable section
namespace Many
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S T : Spec K} {b : Base} {j k l : ℝ} {a c m u : ℤ} {f g : ℂ → ℂ}

lemma Bench.near_ip (h : Bench S b j) (g₁ : Bench S b k)
    (h' : Bench T b j) (g₂ : Bench T b k)
    (hf : Weigh j l f) (hg : Weigh k l g) (hu : l ≤ b.w 3000000)
    (hl : Level S b j 100000) (hk : Level S b k 100000)
    (hl' : Level T b j 100000) (hk' : Level T b k 100000) (hd : |k-j| ≤ b.w 1000) :
    ‖ip (S.reader j f) (S.reader k g) - ip (T.reader j f) (T.reader k g)‖ ≤
      b.w (-490000) := by
  refine b.thru (h.ip_error g₁ hf hg hu hl hl) ?_ (h'.ip_error g₂ hf hg hu hl' hl')
    (j := -500000) (by decide) (by decide) (by decide)
  have h₁ := (h.smooth hf hu hl).mul_one (g₁.smooth hg hu hl).conj
  have h₂ := (h'.smooth hf hu hl').mul_one (g₂.smooth hg hu hl').conj
  rw [ip,ip,ev,ev,project_mean S.g.body (show Integrable (paired _ _) _ from h₁.int),
    project_mean T.g.body (show Integrable (paired _ _) _ from h₂.int)]
  exact (h₁.reduce S.g.body).ev_sub (h₂.reduce T.g.body)
    (h.exchangeTwo g₁ h' g₂ hf hg hl hk hl' hk' hd)

lemma Bench.near (h : Bench S b j) (g₁ : Bench S b k)
    (h' : Bench T b j) (g₂ : Bench T b k)
    (hf : Weigh j l f) (hg : Weigh k l g) (hu : l ≤ b.w 3000000)
    (hl : Level S b j 100000) (hk : Level S b k 100000)
    (hl' : Level T b j 100000) (hk' : Level T b k 100000) (hd : |k-j| ≤ b.w 1000) :
    ‖S.correlation j k f g-T.correlation j k f g‖ ≤ b.w (-480000) := by
  have ht := (h.mean hf).short.ip_diff (g₁.mean hg).short (h'.mean hf).short
    (g₂.mean hg).short (h.mean_diff h' hf hu hl hl') (g₁.mean_diff g₂ hg hu hk hk')
  rw [b.prod,b.prod] at ht
  rw [Spec.correlation,Spec.correlation,corr,corr,sub_sub_sub_comm]
  exact b.lift_sub (h.near_ip g₁ h' g₂ hf hg hu hl hk hl' hk' hd)
    (ht.trans (b.add (k := -600000) (by decide) (by decide))) (by decide) (by decide)

lemma Bench.far (h : Bench S b j) (h' : Bench S b k) (hf : Weigh j l f)
    (hg : Weigh k l g) (hu : l ≤ b.w 3000000) (hl : Level S b j a) (hk : Level S b k c)
    (hd : Apart b K j k a c m) (hs : u = 0 ∨ a = 100000 ∧ u = 650000) :
    ‖S.correlation j k f g‖ ≤ b.w (410-m-min m u) := by
  have he := (h.apart h' hf hg hl hk hd hs).mean
  have hc := h.corr_error h' hf hg hu hl hk
  have ht := corr_ev S.g.body (h.smooth hf hu hl) (h'.smooth hg hu hk)
  rw [ht] at hc
  have hm := hd.small
  have ha := hl.lo
  exact (norm_le_norm_sub_add _ _).trans (b.add_le hc he (by omega) (by omega))
end Many
end
end PartTruePair
