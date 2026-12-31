import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Intermediate
-- SPDX-License-Identifier: Apache-2.0

/-! ### FramePair -/

/-! Pairing the full and completed sums against general coefficients. -/

noncomputable section
namespace WattSum.Box
open Finset WattEnergy
open scoped Classical

variable {B : ℕ → ℝ} {η T K : ℝ} {n r s : ℕ}
variable (p : Box)

def totalSq (b : Coef) := energy p.nLen p.R p.S b
def total (b : Coef) := Real.sqrt (p.totalSq b)
def flatPair (b z : Coef) :=
  ∑ n ∈ small p.nLen, ∑ r ∈ band p.R, ∑ s ∈ band p.S, b n r s * z n r s
def flatDual (a : Frame B) (b : Coef) (j : ℤ) := p.flatPair b (p.flatColumn a j)
def flatTrunc (η : ℝ) (a : Frame B) (b : Coef) := ∑ j ∈ p.inFreq η, p.flatDual a b j
def flatDistant (η : ℝ) (a : Frame B) (b : Coef) :=
  ∑' j : ↥((↑(p.fullBand η) : Set ℤ)ᶜ), p.flatDual a b j

lemma total_nn (b : Coef) : 0 ≤ p.total b := Real.sqrt_nonneg _
lemma total_sq (b : Coef) : p.total b ^ 2 = p.totalSq b := Real.sq_sqrt (energy_nn ..)

lemma flatPair_le (b z : Coef) (hk : 0 ≤ K) (h : p.totalSq z ≤ K^2) :
    ‖p.flatPair b z‖ ≤ K * p.total b := by
  have := p.total_nn b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,p.total_sq,mul_comm]
  exact (scalar_le ..).trans (mul_le_mul_of_nonneg_left h (energy_nn ..))

lemma flatSingle_le (b : Coef) (hn : n ∈ small p.nLen)
    (hr : r ∈ band p.R) (hs : s ∈ band p.S) : ‖b n r s‖ ≤ p.total b := by
  apply Real.le_sqrt_of_sq_le
  exact (single_le_sum (f:=fun s => ‖b n r s‖^2) (fun _ _ => sq_nonneg _) hs).trans
    ((single_le_sum (f:=fun r => ∑ s ∈ band p.S, ‖b n r s‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hr).trans
    (single_le_sum (f:=fun n => ∑ r ∈ band p.R, ∑ s ∈ band p.S, ‖b n r s‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hn))

lemma flatDual_total (a : Frame B) (b : Coef) :
    HasSum (p.flatDual a b) (p.flatPair b (p.flatInner a)) :=
  hasSum_sum fun n _ => hasSum_sum fun r _ => hasSum_sum fun _s hs =>
    (p.flatCol_total a n r hs).mul_left _

lemma flatSplit (η : ℝ) (a : Frame B) (b : Coef) :
    p.flatPair b (p.flatInner a) = p.flatDual a b 0 + p.flatTrunc η a b + p.flatDistant η a b := by
  have h := p.flatDual_total a b
  rw [←h.tsum_eq,←h.summable.sum_add_tsum_compl (s:=p.fullBand η)]
  have hz : 0 ∈ p.fullBand η := mem_Icc.mpr ⟨by simp,by simp⟩
  rw [←add_sum_erase _ _ hz]
  rfl

lemma flatColumn_off (a : Frame B) (j : ℤ) (n : ℕ) (h : ¬r.Coprime s) :
    p.flatColumn a j n r s = 0 := by
  refine sum_eq_zero fun c _ => ?_
  exact dite_eq_right fun h' => h (Nat.Coprime.of_dvd_right (dvd_mul_right s c) h'.1)

lemma flatDual_level (a : Frame B) (b : Coef) (j : ℤ) :
    p.flatDual a b j = ∑ n ∈ small p.nLen, ∑ x ∈ p.levels,
      b n x.1 x.2 * p.flatColumn a j n x.1 x.2 := by
  unfold flatDual flatPair
  refine sum_congr rfl fun n hn => ?_
  rw [levels,sum_filter,sum_product]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  by_cases h : r.Coprime s
  · exact (ite_eq_left h).symm
  rw [ite_eq_right h,p.flatColumn_off a j n h,mul_zero]

end WattSum.Box
end

/-! ### FrameCheap -/

/-! The complementary range for long coefficient sequences. -/

noncomputable section
namespace WattSum.Box
open Finset WattEnergy

variable {B : ℕ → ℝ} {T : ℝ}
variable (p : Box)

def Fit (a : Frame B) :=
  Smooth p.cLen p.dLen p.nLen p.R p.S (ctrl B) (p.flatTestFn a) ∧
  OnBox p.cLen p.dLen p.nLen p.R p.S (p.flatTestFn a)

def flatCost := p.width * (p.Q+p.N) + (p.extra + p.diagonal)

lemma extra_nn : 0 ≤ p.extra := by
  have := p.dp
  have := p.sp
  unfold extra
  positivity

lemma flat_base : p.width * (p.Q+p.N) ≤ p.flatCost :=
  le_add_of_nonneg_right (add_nonneg p.extra_nn p.diag_pos.le)
lemma flat_mean : p.meanPrice ≤ p.flatCost :=
  max_le p.flat_base ((le_add_of_nonneg_right p.diag_pos.le).trans
    (le_add_of_nonneg_left (mul_nonneg p.width_pos.le (add_nonneg p.Q_pos.le p.np.le))))
lemma flat_diag : p.diagonal ≤ p.flatCost :=
  (le_add_of_nonneg_left p.extra_nn).trans
    (le_add_of_nonneg_left (mul_nonneg p.width_pos.le (add_nonneg p.Q_pos.le p.np.le)))
lemma flat_one : 1 ≤ p.flatCost :=
  (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ p.hd) p.hN) p.hr).trans p.flat_diag
lemma flat_nn : 0 ≤ p.flatCost := zero_le_one.trans p.flat_one
lemma flat_width : p.N*p.width ≤ p.flatCost :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p.Q_pos.le) p.width_pos.le).trans
    ((mul_comm ..).trans_le p.flat_base)

lemma flat_middle : p.N*p.R*(p.C*p.D*p.S+p.D^2) ≤ p.flatCost := by
  have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p.Q_pos.le : p.N ≤ p.Q+p.N) p.width_pos.le
  have h' := p.extra_nn
  have := mul_nonneg (mul_nonneg p.np.le (sq_nonneg p.C)) p.sp.le
  unfold flatCost diagonal width
  unfold width at h
  linarith only [this,h,h']
lemma flat_cols_le (h : p.C^2*p.S ≤ p.N) :
    p.cheap ≤ 8300*p.flatCost := by
  refine (min_le_of_left_le (min_le_right ..)).trans ?_
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  rw [colsCost,columnCost,cLen,dLen,nLen_eq]
  calc
    _ ≤ (6*p.N)*p.R*(3*(p.C*p.D*p.S+p.D^2)) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply mul_le_mul_of_nonneg_right _ h₄.le
        linarith only [h,h₅]
      · linarith only [show 0 ≤ p.C*p.D*p.S by positivity,sq_nonneg p.D]
    _ = 18*(p.N*p.R*(p.C*p.D*p.S+p.D^2)) := by ring
    _ ≤ _ := by linarith only [p.flat_middle,p.flat_nn]

lemma flat_tilt_le : p.N*p.D/(p.C*p.S)*p.width ≤ p.flatCost := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  calc
    _ = p.N*p.D*p.C + p.diagonal := by
      rw [width,diagonal]
      field_simp
    _ ≤ p.N*p.R*(p.C*p.D*p.S+p.D^2) := by
      have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le p.hr p.hs)
        (show 0 ≤ p.N*p.D*p.C by positivity)
      unfold diagonal
      linarith only [h]
    _ ≤ p.flatCost := p.flat_middle

lemma flat_reverse_le (h : p.D^2*p.R*p.width ≤ p.flatCost) :
    p.cheap ≤ 8300*p.flatCost := by
  refine (min_le_right ..).trans ?_
  have he : p.reverse = 9/4*(revLength p.cLen p.dLen p.nLen p.R p.S 1 1 * p.width) := by
    rw [reverse,width,cLen,dLen]
    ring
  rw [he]
  have h' := mul_le_mul_of_nonneg_right p.revLen p.width_pos.le
  linarith only [h',p.flat_width,h,p.flat_tilt_le,p.flat_nn]

lemma flat_cheap (h : ¬p.N ≤ p.C*p.D*p.R*p.S) : p.cheap ≤ 8300*p.flatCost := by
  by_cases h₁ : p.C^2*p.S ≤ p.N
  · exact p.flat_cols_le h₁
  apply p.flat_reverse_le
  apply le_trans _ p.flat_width
  refine mul_le_mul_of_nonneg_right (le_of_not_gt fun hh => h ?_) p.width_pos.le
  have hn := p.np
  have hc := p.cp
  have hd := p.dp
  have hr := p.rp
  have hs := p.sp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]
  exact (mul_le_mul (le_of_not_ge h₁) hh.le hn.le (by positivity)).trans
    ((le_mul_of_one_le_right (by positivity) p.Q_one).trans_eq (by unfold Q; ring))

lemma flat_reverse_bound (a : Frame B) (ha : p.Fit a) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.flatInner a) ≤ (loss B T)^2 * p.reverse := by
  have h := p.flatParam a
  have h₁ : 1 ∈ small p.nLen :=
    mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using h.hn)⟩
  have he (b : Coef) : indexed 1 b = b := by funext i r s; simp only [indexed,mul_one]
  have z := rev_sum h (p.flatAdm a ht) ha.1 ha.2 (ctrl_pos hB) h₁ 0 0
  rw [Nat.cast_one,div_one,he,←p.flatInner_eq a] at z
  have hv : revLength p.cLen p.dLen p.nLen p.R p.S a.sign 1 =
      revLength p.cLen p.dLen p.nLen p.R p.S 1 1 := by
    unfold revLength turn; rw [a.abs,Int.natAbs_one]
  rw [hv] at z
  exact z.trans (mul_le_mul_of_nonneg_right (reverse_const (ctrl_pos hB) ht.one) p.reverse_pos.le)

theorem flat_energy_bound (a : Frame B) (ha : p.Fit a) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    energy p.nLen p.R p.S (p.flatInner a) ≤ (loss B T)^2 * p.cheap := by
  rw [cheap,mul_min_of_nonneg _ _ (sq_nonneg _),mul_min_of_nonneg _ _ (sq_nonneg _)]
  refine le_min (le_min ?_ ?_) (p.flat_reverse_bound a ha hB ht)
  · rw [p.flatInner_eq a]
    exact kernel_energy (p.flatParam a) (p.flatAdm a ht) ha.1 ha.2 (ctrl_pos hB) 0 0
  · rw [p.flatInner_eq a]
    exact plain_energy (p.flatParam a) (p.flatAdm a ht) ha.1 ha.2 (ctrl_pos hB) 0 0

end WattSum.Box
end

/-! ### FrameKernel -/

/-! Two signs of the geometric side for the general tests. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus WattSpec
open scoped FourierTransform SchwartzMap

variable {B : ℕ → ℝ} {m n q r s c : ℕ} {σ : ℤ}

namespace Box
variable (p : Box)
def flatRightWave (a : Frame B) (r s : ℕ) (y : ℝ) (n : ℕ) := a.zLog r s (n/p.N) y

lemma flatWave_exact (a : Frame B) (hc : 0 < c) (σ : ℤ) (s m r n : ℕ) (y : ℝ) :
    p.leftWave σ s y m (-coord p.C c) * p.flatRightWave a r s y n (coord p.C c) =
      wave (-((↑(σ*m:ℤ):ℝ)*p.D/(↑(s*c:ℕ):ℝ))*y) * a.test r s (n/p.N) y (c/p.C) := by
  by_cases h : p.flatRightWave a r s y n (coord p.C c) = 0
  · rw [flatRightWave,Frame.zLog,exp_coord p.cp hc] at h
    rw [flatRightWave,Frame.zLog,exp_coord p.cp hc,h,mul_zero,mul_zero]
  have hh : |coord p.C c| ≤ 2 := a.zLog_active _ _ _ _ h
  rw [leftWave,twist,cut_one (by rw [abs_neg]; linarith),one_mul,p.tone_exact hc,
    flatRightWave,Frame.zLog,exp_coord p.cp hc]

lemma flatSlice_hat (a : Frame B) (hc : 0 < c) (σ : ℤ) (s m r n : ℕ) :
    𝓕 (a.slice r s (n/p.N) (c/p.C) : ℝ → ℂ) ((↑(σ*m:ℤ):ℝ)*p.D/(↑(s*c:ℕ):ℝ)) =
      ∫ y in ys, p.leftWave σ s y m (-coord p.C c) *
        p.flatRightWave a r s y n (coord p.C c) := by
  rw [Real.fourier_eq',setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul,Frame.slice_apply,p.flatWave_exact a hc,RCLike.inner_apply,conj_trivial,wave]
    apply congrArg (fun z : ℂ => z * a.test r s (n/p.N) y (c/p.C))
    apply congrArg Complex.exp
    push_cast
    ring
  · intro y hy
    rw [p.flatWave_exact a hc,a.d_supp _ _ _ _ _ hy,mul_zero]

lemma flatTerm_exact (a : Frame B) (hr : 0 < r) (hc : 0 < c) (hσ : |σ| = 1) (s m n : ℕ) :
    p.flatTerm a n r s c (σ*m) =
      ((p.D*Real.sqrt r:ℝ):ℂ) * (WattSpec.kernel r s c (σ*a.sign) m n *
        ∫ y in ys, p.leftWave σ s y m (-coord p.C c) *
          p.flatRightWave a r s y n (coord p.C c)) := by
  unfold flatTerm harmonic WattSpec.kernel BilateralLocal.geomTerm
  split
  next h =>
    let _ : NeZero (s*c) := ⟨h.2⟩
    dsimp only
    rw [p.flatSlice_hat a hc,sign_move hσ]
    push_cast
    have hp : (Real.sqrt (r:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs => h.2 (by simp [hs])
    field_simp
  · rw [zero_mul,mul_zero]

lemma flatCol_span (a : Frame B) (j : ℤ) (n r s : ℕ) :
    p.flatColumn a j n r s = ∑ c ∈ spanC p.C, p.flatTerm a n r s c j := by
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.floor_mono ?_)) ?_
  · rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 10]) p.cp.le
  intro c hc h
  have h' : 3*p.C < c := lt_of_not_ge fun hh => h (mem_Icc.mpr ⟨(mem_Icc.mp hc).1,Nat.le_floor hh⟩)
  apply harmonic_vanish
  intro y
  rw [Frame.slice_apply]
  apply a.ht
  right; right; right
  rw [lt_div_iff₀ p.cp]
  linarith [p.cp]

lemma flatWave_continuous (a : Frame B) (σ : ℤ) (r s m n : ℕ) (x : ℝ) :
    Continuous (fun y => p.leftWave σ s y m (-x) * p.flatRightWave a r s y n x) := by
  have h : Continuous (fun y => p.tone σ s m y * Real.exp (-x)) := by
    unfold tone
    fun_prop
  exact (continuous_const.mul (smooth_wave.continuous.comp h)).mul
    (a.d_smooth r s (n/p.N) (Real.exp x)).continuous

def flatBlock (a : Frame B) (σ : ℤ) (r s : ℕ) (S T : Finset ℕ) (d : ℕ → ℂ) :=
  ∑ m ∈ S, ∑ n ∈ T, d n * p.flatColumn a (σ*m) n r s

lemma flatBlock_eq (a : Frame B) (hr : 0 < r) (hσ : |σ| = 1) (s : ℕ)
    (S T : Finset ℕ) (d : ℕ → ℂ) :
    p.flatBlock a σ r s S T d = ((p.D*Real.sqrt r:ℝ):ℂ) *
      ∫ y in ys, logSum r s p.C (σ*a.sign) S T d (p.flatRightWave a r s y) (p.leftWave σ s y) := by
  let f := fun m n c y => d n * WattSpec.kernel r s c (σ*a.sign) m n *
    p.leftWave σ s y m (-coord p.C c) * p.flatRightWave a r s y n (coord p.C c)
  have hi (m n c : ℕ) : IntegrableOn (f m n c) ys := by
    have hh := p.flatWave_continuous a σ r s m n (coord p.C c)
    simp only [f,mul_assoc (d n * WattSpec.kernel r s c (σ*a.sign) m n)]
    exact (continuous_const.mul hh).integrableOn_Icc
  have h₁ (m n : ℕ) : IntegrableOn (fun y => ∑ c ∈ spanC p.C, f m n c y) ys :=
    integrable_finsetSum _ fun c _ => hi m n c
  have h₂ (m : ℕ) : IntegrableOn (fun y => ∑ n ∈ T, ∑ c ∈ spanC p.C, f m n c y) ys :=
    integrable_finsetSum _ fun n _ => h₁ m n
  change _ = _ * ∫ y in ys, ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC p.C, f m n c y
  rw [integral_finsetSum S (fun m _ => h₂ m),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum T (fun n _ => h₁ m n),mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum (spanC p.C) (fun c _ => hi m n c),mul_sum,p.flatCol_span,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [p.flatTerm_exact a hr (mem_Icc.mp hc).1 hσ]
  simp only [f,mul_assoc (d n * WattSpec.kernel r s c (σ*a.sign) m n),integral_const_mul]
  ring

lemma flatShifted_wave {M : ℕ} (a : Frame B) (hM : 1 ≤ M) (hm : m ∈ lane M)
    (σ : ℤ) (s r n : ℕ) (y x : ℝ) :
    p.leftWave σ s y M (2*shift M m-x) * p.flatRightWave a r s y n x =
    p.leftWave σ s y m (-x) * p.flatRightWave a r s y n x := by
  by_cases h : p.flatRightWave a r s y n x = 0
  · rw [h,mul_zero,mul_zero]
  have hx := a.zLog_active r s (n/p.N) y (u:=x) h
  have h' := lane_shift hM hm
  have hx' : |2*shift M m - x| ≤ 4 := by
    rw [abs_le] at hx h' ⊢
    constructor <;> linarith [hx.1,hx.2,h'.1,h'.2]
  rw [leftWave,twist,cut_one hx',p.shifted_phase hM hm,leftWave,twist,
    cut_one (by rw [abs_neg]; linarith)]

end Box
end WattSum
end

/-! ### FramePower -/

/-! Scale the bound by the true energy on a dyadic interval. -/

noncomputable section
namespace WattSum.Box.Dyad
open WattSpec
variable {p : Box} {η T : ℝ} {r s M L : ℕ}
variable (h : p.Dyad η r s M L)

include h

lemma flatML_q : (M:ℝ)*L/(↑(r*s:ℕ):ℝ)^2 ≤ 1458*p.X^η*(p.H*L/p.Q^2) := by
  have := p.Q_pos
  have := h.Z_pos
  have := p.H_pos
  have hb : (M:ℝ)*L ≤ 18*p.X^η*(p.H*L) := by
    refine (mul_le_mul_of_nonneg_right h.mu (Nat.cast_nonneg L)).trans ?_
    unfold window
    exact (le_of_eq (by ring : 6*p.H*p.X^η*L = 6*p.X^η*(p.H*L))).trans (by gcongr; norm_num)
  refine (div_le_div₀ (by positivity) hb (by positivity : 0 < (p.Q/9)^2)
    (pow_le_pow_left₀ (by positivity) h.ql 2)).trans_eq ?_
  field_simp; ring

lemma flatMean_power_le :
    p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.mainPower η (scale r s p.C M L) p.Q (r*s) M L ≤
      32000 * (p.X^η)^4 * Real.sqrt (L:ℝ) * Real.sqrt (p.meanPrice) := by
  have hx := h.Z_pos
  have hr := p.rp
  have hq := p.Q_pos
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr h.ll
  have he := p.meanPrice_pos
  have ha := area_pos (r*s) h.ml h.ll
  have hb := one_pos.trans_le (WattMean.loss_one (1/scale r s p.C M L) (WattMean.elevation p.Q M) (height (r*s) L))
  have ht := p.H_pos
  have hu := p.rectangle_pos
  have hv := p.meanArea_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hq.le,
    WattMean.mainPower_sq _ _ _ h.qp,mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt he.le]
  calc
    _ ≤ p.D^2 * (2*p.R) * p.Q *
        ((24*(p.X^η)^3 * (24*(p.X^η)^3)) * (1458*p.X^η*(p.H*(L:ℝ)/p.Q^2)) *
          (512*p.X^η*p.meanArea)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.rr (sq_nonneg _)) hq.le)
        (mul_le_mul (mul_le_mul (mul_le_mul h.M_loss h.L_loss (by positivity) (by positivity))
          h.flatML_q (by positivity) (by positivity)) h.averaged_area (by positivity)
          (by positivity)) (by positivity) (by positivity)
    _ = (2*24^2*1458*512) * (p.X^η)^8 * ((L:ℝ)*p.meanPrice) := by
      apply mul_left_cancel₀ p.np.ne'
      linear_combination 2*24^2*1458*512 * (p.X^η)^8 * (L:ℝ) * p.mean_price_eq
    _ ≤ 32000^2 * (p.X^η)^8 * ((L:ℝ)*p.meanPrice) := by gcongr; norm_num
    _ = _ := by ring
lemma flatMean_profile_le (ht : WattEnergy.Allowance (27*p.X) T) :
    p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.profile η (scale r s p.C M L) p.Q (r*s) M L ≤
      meanFactor * T * (p.X^η)^8 * Real.sqrt (L:ℝ) * Real.sqrt (p.meanPrice) := by
  let Y := scale r s p.C M L
  have hy : 0 < Y := h.scale_pos
  have hw : 1+Y ≤ 401*p.X^η := by linarith only [h.Z_one,show Y ≤ _ from h.scale_hi]
  have := p.dp
  have := h.Z_pos
  have := ht.pos
  have hp := WattMean.mainPower_nn η Y p.Q (r*s) M L
  calc
    _ = (1 + |Real.log Y|)*(1+Y)^4 *
        (p.D * Real.sqrt r * Real.sqrt p.Q * WattMean.mainPower η Y p.Q (r*s) M L) := by
      unfold WattMean.profile WattMean.front Y
      ring
    _ ≤ 401*T*(401*p.X^η)^4 * (32000*(p.X^η)^4*Real.sqrt (L:ℝ) * Real.sqrt (p.meanPrice)) := by
      exact mul_le_mul (mul_le_mul (h.scale_log ht) (pow_le_pow_left₀ (by positivity) hw 4)
        (by positivity) (by positivity)) h.flatMean_power_le (by positivity) (by positivity)
    _ = _ := by unfold meanFactor; ring

end WattSum.Box.Dyad
end

/-! ### FrameBlock -/

/-! A bound in terms of the norm of an arbitrary coefficient array. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory WattEnergy WattSpec
open WattMean (debit piece piece_slot)
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {B : ℕ → ℝ} {M N m n r s k : ℕ} {S T : Finset ℕ} {σ : ℤ}
variable {δ V L R A K H J η : ℝ}

namespace Box
variable (p : Box)

lemma flatPiece_eq (a : Frame B) (hM : 1 ≤ M) (hl : k ≤ M) (σ : ℤ)
    (r s : ℕ) (T : Finset ℕ) (d : ℕ → ℂ) (y : ℝ) :
    logSum r s p.C (σ*a.sign) (WattMean.piece M k) T d (p.flatRightWave a r s y) (p.leftWave σ s y) =
    logPiece r s M k p.C (σ*a.sign) T d (p.flatRightWave a r s y) (p.leftWave σ s y M) := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => sum_congr rfl fun c hc => ?_
  have h₀ : m ∈ lane M := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ((piece_slot hM hl).sub hm)
    rw [lane,mem_Ico]; omega
  rw [mul_assoc (d n * _),mul_assoc (d n * _),p.flatShifted_wave a hM h₀]

lemma flatPiece_slot_bound (a : Frame B)
    (hR : 0 < R) (h : WattMean.Uniform δ R)
    (hH : 0 < H) (ht : ∀ ξ, WattMean.Test6 (linear ξ) (H*(1+|ξ|)^6))
    (hK : 0 < K) (hf : ∀ (r s : ℕ) (x y : ℝ), Envelope₁₀ (a.zLog r s x y) K)
    (hg : ∀ L ξ, |ξ| ≤ L → Envelope₁₀ (twist ξ) (A*(1+L)^10))
    (hr : 0 < r) (hs : s ∈ band p.S) (hrs : r.Coprime s) (hσ : |σ| = 1)
    (hq : (↑(r*s:ℕ):ℝ) ≤ 4*p.Q)
    (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N) (hw : (M:ℝ) ≤ p.window η)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) :
    ‖p.flatBlock a σ r s (WattMean.piece M k) T d‖ ≤ p.D * Real.sqrt r *
      (H * R * 6 * V * Real.sqrt (debit hM p.Q k (r*s)) *
        WattMean.profile δ (scale r s p.C M N) p.Q (r*s) M N *
        tax₁₀ (A*(1+45*p.X^η)^10) * tax₁₀ K * 2) := by
  have hs' : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have he : |σ*a.sign| = 1 := by rw [abs_mul,hσ,one_mul]; rcases a.hs with h'|h' <;> simp [h']
  rw [p.flatBlock_eq a hr hσ,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg p.dp.le (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.dp.le (Real.sqrt_nonneg _))
  rw [show (2:ℝ) = volume.real ys by rw [ys,Real.volume_real_Icc]; norm_num]
  refine norm_setIntegral_le_of_norm_le_const (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
  intro y hy
  rw [p.flatPiece_eq a hM hl]
  exact WattSpec.piece_bound hR h hH ht hr hs' hrs he p.cp p.Q_pos hq hM hl hT _ _ _
    (fun _ _ _ hh => a.zLog_active _ _ _ _ hh) hK.le
    (fun n _ => hf _ _ _ _) (hg _ _ (p.tone_le hs hσ hw hy)) hv hd

end Box

def FlatPieceBound (B : ℕ → ℝ) (η K : ℝ) : Prop :=
  ∀ {p : Box} {r s M N : ℕ} (hp : p.Dyad η r s M N), r.Coprime s →
    ∀ {k : ℕ}, k ≤ M → ∀ {U : Finset ℕ}, Slot U N →
      ∀ {T : ℝ}, Allowance (27*p.X) T → ∀ (a : Frame B) {σ : ℤ}, |σ| = 1 →
      ∀ {d : ℕ → ℂ} {V : ℝ}, 0 ≤ V → coeffSq U d ≤ N*V^2 →
      ‖p.flatBlock a σ r s (WattMean.piece M k) U d‖ ≤
        K * V * T * (p.X^η)^18 * Real.sqrt (N:ℝ) * Real.sqrt p.meanPrice *
          Real.sqrt (debit hp.ml p.Q k (r*s)) / Real.sqrt p.Q

set_option maxHeartbeats 700000 in
lemma flatPiece_blocks (hB : ∀ i, 0 < B i) (hR : 0 < R) (h : WattMean.Uniform η R) :
    ∃ K : ℝ, 0 < K ∧ FlatPieceBound B η K := by
  obtain ⟨H,hH,ht⟩ := WattMean.linear6
  obtain ⟨A,hA,hg⟩ := twist_ten
  obtain ⟨K,hK,hf⟩ := Frame.zLog_ten hB
  have h₁ := Box.Dyad.meanFactor_pos
  let J := H * R * 6 * Box.Dyad.meanFactor * tax₁₀ (A*46^10) * tax₁₀ K * 2
  refine ⟨J,by unfold J tax₁₀; positivity,?_⟩
  intro p r s M N hp hrs k hl U hU T hT a σ hσ d V hv hd
  have h₂ := hT.pos
  have h₃ := hp.Z_pos
  have h₄ := p.dp
  have h₅ := p.Q_pos
  have h₆ := WattMean.profile_nn η (WattSpec.scale r s p.C M N) p.Q (r*s) M N
  have h₇ : 0 < tax₁₀ K := by unfold tax₁₀; positivity
  have h₈ : tax₁₀ (A*(1+45*p.X^η)^10) ≤ tax₁₀ (A*46^10) * (p.X^η)^10 := by
    have hx : 1+45*p.X^η ≤ 46*p.X^η := by linarith only [hp.Z_one]
    refine le_trans (b:=tax₁₀ (A*(46*p.X^η)^10)) ?_ ?_
    · unfold tax₁₀
      gcongr
    · exact le_of_eq (by unfold tax₁₀; ring)
  rw [le_div_iff₀ (by positivity)]
  have hb := p.flatPiece_slot_bound a hR h hH ht hK (hf a) hg hp.rp hp.col hrs hσ hp.qu
    hp.ml hl hU hp.mu hv hd
  have ht' := tax₁₀_nn (by positivity : 0 ≤ A*(1+45*p.X^η)^10)
  refine (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans ?_
  let P := WattMean.profile η (WattSpec.scale r s p.C M N) p.Q (r*s) M N
  let W := Real.sqrt (debit hp.ml p.Q k (r*s))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  calc
    _ = (H*R*6*V*W*tax₁₀ K*2) *
        ((p.D*Real.sqrt r*Real.sqrt p.Q*P) * tax₁₀ (A*(1+45*p.X^η)^10)) := by unfold P W; ring
    _ ≤ (H*R*6*V*W*tax₁₀ K*2) *
        ((Box.Dyad.meanFactor*T*(p.X^η)^8*Real.sqrt (N:ℝ)*Real.sqrt p.meanPrice) *
        (tax₁₀ (A*46^10) * (p.X^η)^10)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hp.flatMean_profile_le hT) h₈ ht' (by positivity))
        (by positivity)
    _ = _ := by unfold J W; ring

end WattSum
end

/-! ### FrameTail -/

/-! The tail and diagonal terms for general coefficients. -/

noncomputable section
namespace WattSum.Box
open Finset WattEnergy
open scoped Classical
variable {B : ℕ → ℝ} {j : ℤ} {T η : ℝ}

def remnant (B : ℕ → ℝ) (η : ℝ) := 1296 * decayCost B (cutoffPower η + 2)
lemma remnant_pos (hB : ∀ k, 0 < B k) (η : ℝ) : 0 < remnant B η :=
  mul_pos (by norm_num) (decay_pos hB _)

variable (p : Box)
lemma flatDual_tail (a : Frame B) (w : Coef) (hB : ∀ k, 0 < B k)
    (hη : 0 < η) (hj : p.window η < |(j:ℝ)|) :
    ‖p.flatDual a w j‖ ≤ remnant B η * Real.sqrt (p.totalSq w) * (1/(j:ℝ)^2) := by
  have h₁ := p.cp
  have h₂ := p.dp
  have h₃ := p.sp
  have h₄ := p.rp
  have h₅ := p.np
  have h₆ := p.xp
  let E := decayCost B (cutoffPower η + 2)
  have he : 0 < E := decay_pos hB _
  let L := Real.sqrt (p.totalSq w)
  have hl : 0 ≤ L := by unfold L; positivity
  let J := p.X^2*(j:ℝ)^2
  have hj' : 0 < |(j:ℝ)| := (p.window_pos η).trans hj
  have hj₂ := abs_pos.mp hj'
  have hJ : 0 < J := by unfold J; positivity
  have hc (n r s : ℕ) (hn : n ∈ small p.nLen) (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
      ‖w n r s * p.flatColumn a j n r s‖ * J ≤ L * (3*p.C*(36*E)) := by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (p.flatSingle_le w hn hr hs)
      (scaled_sum hJ.le (range_card (by positivity) Subset.rfl)
        (by positivity) (fun _ hc => p.flatCutoff_each a hη hj hs hc n r)) (by positivity) hl
  have hn : ((small p.nLen).card:ℝ) ≤ 3*p.N := by
    rw [←p.nLen_eq]
    exact range_card (p.flatParam a).basic.2.2.1.le Subset.rfl
  apply le_of_mul_le_mul_right _ hJ
  refine (scaled_sum hJ.le hn
    (show 0 ≤ 2*p.R*(2*p.S*(L*(3*p.C*(36*E)))) by positivity) ?_).trans ?_
  · intro n hn'
    refine scaled_sum hJ.le (range_card (by positivity) (band_sub p.R)) (by positivity) ?_
    intro r hr
    exact scaled_sum hJ.le (range_card (by positivity) (band_sub p.S))
      (by positivity) fun s hs => hc n r s hn' hr hs
  · have hx : p.N*p.R*p.S*p.C ≤ p.X^2 := by
      refine le_trans ?_ (le_self_pow₀ p.hX (by decide : (2:ℕ) ≠ 0))
      rw [p.X_eq]
      exact le_mul_of_one_le_right (by positivity) p.hd
    calc
      _ = (1296 * L * E) * (p.N*p.R*p.S*p.C) := by ring
      _ ≤ (1296 * L * E) * p.X^2 := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by unfold J L E remnant; field_simp

theorem flatDistant_le (a : Frame B) (w : Coef) (hB : ∀ k, 0 < B k)
    (hη : 0 < η) :
    ‖p.flatDistant η a w‖ ≤ remnant B η * Real.sqrt (p.totalSq w) * zeta₂ := by
  let L := remnant B η * Real.sqrt (p.totalSq w)
  have hL : 0 ≤ L := mul_nonneg (remnant_pos hB η).le (Real.sqrt_nonneg _)
  have hs := (p.flatDual_total a w).summable.subtype (fun j => j ∉ p.fullBand η)
  have hq := zeta₂_sum.mul_left L
  have hsub := hq.subtype (fun j => j ∉ p.fullBand η)
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum (fun j => p.flatDual_tail a w hB hη (p.away η j.property)) hsub).trans ?_)
  rw [zeta₂,←tsum_mul_left]
  have ht' := hq.sum_add_tsum_compl (s:=p.fullBand η)
  refine le_trans (le_add_of_nonneg_left ?_) (le_of_eq ht')
  exact sum_nonneg fun _ _ => by positivity


theorem flatZero_le (a : Frame B) (b : Coef) (hB : ∀ k, 0 < B k)
    (ht : Allowance (27*p.X) T) :
    ‖p.flatDual a b 0‖ ≤ loss B T * Real.sqrt p.diagonal * p.total b := by
  have he : 0 < loss B T := by
    have := hB 0
    have := hB 1
    have := ht.pos
    unfold loss lineCost ctrl
    positivity
  refine p.flatPair_le b _ (by positivity) ?_
  rw [mul_pow,Real.sq_sqrt p.diag_pos.le]
  exact p.flatZero_energy a hB ht

end WattSum.Box
end

/-! ### FrameModes -/

/-! Arbitrary coefficients on the right of the completed Kloosterman sum. -/

noncomputable section
namespace WattSum
open Finset WattEnergy WattSpec
open WattMean (debit levelC)
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
variable {B : ℕ → ℝ} {η T K C ε : ℝ} {M k L : ℕ}
variable {p : Box} {U : Finset ℕ}

namespace Box

def secNorm (p : Box) (b : Coef) (x : ℕ × ℕ) :=
  Real.sqrt (∑ n ∈ small p.nLen, ‖b n x.1 x.2‖^2)

lemma secNorm_nn (p : Box) (b : Coef) (x : ℕ × ℕ) : 0 ≤ p.secNorm b x :=
  Real.sqrt_nonneg _

lemma secNorm_le (p : Box) (b : Coef) :
    Real.sqrt (∑ x ∈ p.levels, p.secNorm b x ^ 2) ≤ p.total b := by
  unfold total
  apply Real.sqrt_le_sqrt
  calc
    _ = ∑ x ∈ p.levels, ∑ n ∈ small p.nLen, ‖b n x.1 x.2‖^2 :=
      sum_congr rfl fun x _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ∑ x ∈ band p.R ×ˢ band p.S, ∑ n ∈ small p.nLen, ‖b n x.1 x.2‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ = p.totalSq b := by rw [sum_comm]; simp only [totalSq,energy,sum_product]

lemma secNorm_ge (hL : 0 < L) (hu : U ⊆ small p.nLen) (b : Coef) (x : ℕ × ℕ) :
    coeffSq U (fun n => b n x.1 x.2) ≤ L * (p.secNorm b x / Real.sqrt L)^2 := by
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg L),secNorm,
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_div_cancel₀ _ (by positivity)]
  exact sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => sq_nonneg _

def flatHalf (p : Box) (η : ℝ) (a : Frame B) (b : Coef) (σ : ℤ) :=
  ∑ x ∈ p.levels, ∑ m ∈ small (p.window η), ∑ n ∈ small p.nLen,
    b n x.1 x.2 * p.flatColumn a (σ*m) n x.1 x.2

lemma flatHalf_eq (p : Box) (η : ℝ) (a : Frame B) (b : Coef) (σ : ℤ) :
    p.flatHalf η a b σ = ∑ m ∈ small (p.window η), p.flatDual a b (σ*m) := by
  rw [flatHalf,sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm,p.flatDual_level]

lemma flatTrunc_eq (p : Box) (η : ℝ) (a : Frame B) (b : Coef) :
    p.flatTrunc η a b = p.flatHalf η a b 1 + p.flatHalf η a b (-1) := by
  rw [p.flatHalf_eq,p.flatHalf_eq]
  exact signs (p.top η) (p.flatDual a b)

lemma flatHalf_le (hp : p.N ≤ p.C*p.D*p.R*p.S) (hw : 1 ≤ p.window η)
    (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hb : FlatPieceBound B η K)
    (a : Frame B) (b : Coef) {σ : ℤ} (hσ : |σ| = 1) :
    ‖p.flatHalf η a b σ‖ ≤ 256*K*Real.sqrt (64*levelC C)*(T^4*(p.X^η)^19) *
      p.total b * Real.sqrt p.meanPrice := by
  have hx := p.xp
  have hz := ht.pos
  have hn : 1 ≤ p.nLen := by rw [nLen_eq]; linarith [p.hN]
  have hn' : p.nLen ≤ 6*p.X^2 := by
    rw [nLen_eq]
    exact mul_le_mul (by norm_num) (p.N_le_X.trans (le_self_pow₀ p.hX (by decide)))
      p.np.le (by norm_num)
  let f := fun (x : ℕ × ℕ) (m n : ℕ) => b n x.1 x.2 * p.flatColumn a (σ*m) n x.1 x.2
  let K' := K * T * (p.X^η)^18 * Real.sqrt p.meanPrice
  have hK' : 0 ≤ K' := by unfold K'; positivity
  have hb' {M k L : ℕ} {U : Finset ℕ}
      (hM : 0 < M) (hl : k ≤ M) (hm : (M:ℝ) ≤ p.window η)
      (hU : Slot U L) (hlu : (L:ℝ) ≤ p.nLen) (hu : U ⊆ small p.nLen) :
      ‖∑ x ∈ p.levels, ∑ m ∈ WattMean.piece M k, ∑ n ∈ U, f x m n‖ ≤
      K' * p.total b * Real.sqrt (64*levelC C) * T * p.X^η := by
    refine (levels_mean hc h hη hη' ht hM hl hm (p.secNorm b) _ hK' ?_).trans ?_
    swap
    · gcongr
      exact p.secNorm_le _
    intro x hxx
    obtain ⟨hx',hrs⟩ := mem_filter.mp hxx
    obtain ⟨hr,hs⟩ := mem_product.mp hx'
    have hd : p.Dyad η x.1 x.2 M L :=
      ⟨hη,hη',hp,hr,hs,hM,hm,hU.one,hlu.trans_eq p.nLen_eq⟩
    have hL := hU.one
    have he := hb hd hrs hl hU ht a hσ
      (div_nonneg (p.secNorm_nn b x) (Real.sqrt_nonneg L)) (secNorm_ge hL hu b x)
    refine he.trans_eq ?_
    have hL' : 0 < Real.sqrt L := by positivity
    unfold K' level
    field_simp
  refine (piece_pair ht hη' hw hn hn' f (by have := p.total_nn b; positivity) hb').trans_eq ?_
  unfold K'
  ring

lemma flatTrunc_le (hp : p.N ≤ p.C*p.D*p.R*p.S) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hb : FlatPieceBound B η K)
    (a : Frame B) (b : Coef) :
    ‖p.flatTrunc η a b‖ ≤ 512*K*Real.sqrt (64*levelC C)*(T^4*(p.X^η)^19) *
      p.total b * Real.sqrt p.meanPrice := by
  rcases le_or_gt 1 (p.window η) with hw|hw
  · have hi := fun {σ : ℤ} (hσ : |σ| = 1) =>
      flatHalf_le hp hw hη hη' ht hc h hk hb a b hσ
    rw [p.flatTrunc_eq]
    refine (norm_add_le ..).trans ((add_le_add (hi (σ:=1) (by norm_num))
      (hi (σ:=-1) (by norm_num))).trans_eq ?_)
    ring
  have ht' : p.top η = 0 :=
    Nat.lt_one_iff.mp ((Nat.floor_lt (p.window_pos η).le).mpr (by simpa using hw))
  have hzero : p.flatTrunc η a b = 0 := by simp [flatTrunc,inFreq,ht']
  rw [hzero,norm_zero]
  have := p.total_nn b
  have := p.xp
  positivity

end Box
end WattSum
end

/-! ### FrameSub -/

/-! A sparse subset of the n variable saves its density in the zero mode. -/

noncomputable section
namespace WattSum.Box
open Finset WattEnergy
open scoped Classical ComplexConjugate

variable {B : ℕ → ℝ} {Y T K : ℝ} {I : Finset ℕ} {p : Box}

def subcost (p : Box) (Y : ℝ) := p.width * (p.Q+p.N) + (p.extra + p.D^2*Y*p.R)

lemma subcost_diag (p : Box) (Y : ℝ) : p.D^2*Y*p.R ≤ p.subcost Y :=
  (le_add_of_nonneg_left p.extra_nn).trans
    (le_add_of_nonneg_left (mul_nonneg p.width_pos.le (add_nonneg p.Q_pos.le p.np.le)))

lemma subcost_mean (p : Box) (hy : 1 ≤ Y) : p.meanPrice ≤ p.subcost Y := by
  have h : 0 ≤ p.D^2*Y*p.R := by have := p.rp; have := one_pos.trans_le hy; positivity
  exact max_le (le_add_of_nonneg_right (add_nonneg p.extra_nn h))
    ((le_add_of_nonneg_right h).trans
      (le_add_of_nonneg_left (mul_nonneg p.width_pos.le (add_nonneg p.Q_pos.le p.np.le))))

lemma subcost_one (p : Box) (hy : 1 ≤ Y) : 1 ≤ p.subcost Y :=
  (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ p.hd) hy) p.hr).trans (p.subcost_diag Y)

lemma flatCost_sub (hY : p.N ≤ Y) : p.flatCost ≤ p.subcost Y := by
  have := p.rp
  unfold flatCost subcost diagonal
  gcongr

def screen (I : Finset ℕ) (z : Coef) : Coef := fun n r s => if n ∈ I then z n r s else 0
def lives (I : Finset ℕ) (z : Coef) : Prop := ∀ n, n ∉ I → ∀ r s, z n r s = 0
def partSq (p : Box) (I : Finset ℕ) (z : Coef) :=
  ∑ n ∈ I, ∑ r ∈ band p.R, ∑ s ∈ band p.S, ‖z n r s‖^2

lemma partSq_nn (p : Box) (I : Finset ℕ) (z : Coef) : 0 ≤ p.partSq I z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma screen_sq (hi : I ⊆ small p.nLen) (z : Coef) : p.totalSq (screen I z) = p.partSq I z := by
  unfold totalSq energy partSq
  rw [←sum_subset hi (f:=fun n => ∑ r ∈ band p.R, ∑ s ∈ band p.S, ‖screen I z n r s‖^2)
    (by intro n _ hn; simp [screen,hn])]
  exact sum_congr rfl fun n hn => by simp [screen,hn]

lemma flatPair_screen {b : Coef} (hb : lives I b) (p : Box) (z : Coef) :
    p.flatPair b z = p.flatPair b (screen I z) := by
  unfold flatPair
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  by_cases hn : n ∈ I
  · simp [screen,hn]
  simp [hb n hn]

lemma sparse_zero (hi : I ⊆ small p.nLen) (hy : 1 ≤ Y) (hI : (I.card:ℝ) ≤ 3*Y)
    (a : Frame B) (hB : ∀ j, 0 < B j) (ht : Allowance (27*p.X) T) :
    p.totalSq (screen I (p.flatColumn a 0)) ≤ (loss B T)^2 * (p.D^2*Y*p.R) := by
  rw [screen_sq hi]
  have hY := one_pos.trans_le hy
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
  refine (upper_sum hI (mul_nonneg (by positivity : 0 ≤ 2*p.R) hp) (fun _ hnn =>
      upper_sum (range_card (by positivity) (band_sub p.R)) hp
        (fun r _ => p.flatZero_row a hB ht (hi hnn) r))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (by positivity))
  ring

def probe (I : Finset ℕ) (z : Coef) := screen I (fun n r s => conj (z n r s))

lemma probe_lives (I : Finset ℕ) (z : Coef) : lives I (probe I z) := by
  intro n hn r s
  simp [probe,screen,hn]

lemma probe_total (hi : I ⊆ small p.nLen) (z : Coef) :
    p.total (probe I z) = Real.sqrt (p.partSq I z) := by
  simp only [total,probe,screen_sq hi,partSq,Complex.norm_conj]

lemma probe_inner (hi : I ⊆ small p.nLen) (z : Coef) :
    ‖p.flatPair (probe I z) z‖ = p.partSq I z := by
  have he : p.flatPair (probe I z) z = (p.partSq I z : ℂ) := by
    unfold flatPair partSq
    rw [←sum_subset hi (f:=fun n => ∑ r ∈ band p.R, ∑ s ∈ band p.S, probe I z n r s * z n r s)
      (by intro n _ hn; simp [probe,screen,hn])]
    simp only [Complex.ofReal_sum,Complex.ofReal_pow]
    refine sum_congr rfl fun n hn => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [probe,screen,ite_eq_left hn,Complex.conj_mul']
  rw [he,Complex.norm_real,Real.norm_of_nonneg (p.partSq_nn ..)]

lemma sub_dual (hi : I ⊆ small p.nLen) (hy : 1 ≤ Y)
    (z : Coef) (h : ∀ b, lives I b →
      ‖p.flatPair b z‖ ≤ K * p.total b * Real.sqrt (p.subcost Y)) :
    p.partSq I z ≤ K^2 * p.subcost Y := by
  have hh := h _ (probe_lives I z)
  rw [probe_inner hi,probe_total hi] at hh
  have h₀ := p.partSq_nn I z
  have h₁ := zero_le_one.trans (p.subcost_one hy)
  have hs := pow_le_pow_left₀ h₀ hh 2
  rw [mul_pow,mul_pow,Real.sq_sqrt h₀,Real.sq_sqrt h₁] at hs
  rcases h₀.eq_or_lt with h₀|h₀
  · rw [←h₀]; positivity
  apply le_of_mul_le_mul_left _ h₀
  linarith only [hs]

end WattSum.Box
end

/-! ### FrameForm -/

/-! A uniform Deshouillers–Iwaniec inequality, with the zero term
proportional to the support size in n. -/

noncomputable section
namespace WattSum
open Finset WattEnergy
open WattMean (levelC)
variable {B : ℕ → ℝ} {C K H Y T ε η : ℝ} {I : Finset ℕ} {p : Box}

namespace Box
def constant (B : ℕ → ℝ) := 192 * lineCost (ctrl B)
lemma constant_pos (hB : ∀ i, 0 < B i) : 0 < constant B :=
  mul_pos (by norm_num) (lineCost_pos (ctrl_pos hB))
lemma loss_const : loss B T = constant B * T^4 := rfl

lemma flatElementary (a : Frame B) (hf : p.Fit a) (b : Coef)
    (hB : ∀ i, 0 < B i) (ht : Allowance (27*p.X) T)
    (hY : p.N ≤ Y) (hp : ¬p.N ≤ p.C*p.D*p.R*p.S) :
    ‖p.flatPair b (p.flatInner a)‖ ≤ 100 * constant B * T^4 * p.total b * Real.sqrt (p.subcost Y) := by
  have hx := constant_pos hB
  have hy := p.subcost_one (p.hN.trans hY)
  rw [mul_right_comm _ (p.total b)]
  apply p.flatPair_le _ _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hy)]
  refine (p.flat_energy_bound a hf hB ht).trans ?_
  have hh := (p.flat_cheap hp).trans (mul_le_mul_of_nonneg_left (flatCost_sub hY) (by norm_num))
  calc
    _ ≤ (loss B T)^2 * (100^2 * p.subcost Y) :=
      mul_le_mul_of_nonneg_left (hh.trans (by gcongr; norm_num)) (sq_nonneg _)
    _ = _ := by rw [loss_const]; ring

lemma flatSpectral (a : Frame B) (b : Coef) (hb : lives I b)
    (hi : I ⊆ small p.nLen) (hy : 1 ≤ Y) (hI : (I.card:ℝ) ≤ 3*Y)
    (hB : ∀ i, 0 < B i) (ht : Allowance (27*p.X) T)
    (hp : p.N ≤ p.C*p.D*p.R*p.S) (hη : 0 < η) (hη' : η ≤ 1)
    (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hg : FlatPieceBound B η K) :
    ‖p.flatPair b (p.flatInner a)‖ ≤
      (constant B*T^4 + 512*K*Real.sqrt (64*levelC C)*(T^4*(p.X^η)^19) + remnant B η*zeta₂) *
        p.total b * Real.sqrt (p.subcost Y) := by
  have ht' := ht.pos
  have hx := p.xp
  have hc' := constant_pos hB
  have hu := p.total_nn b
  have hv := p.rp
  have hd := p.dp
  have hY := one_pos.trans_le hy
  have hz : ‖p.flatDual a b 0‖ ≤ constant B*T^4*p.total b*Real.sqrt (p.subcost Y) := by
    rw [flatDual,flatPair_screen hb,mul_right_comm _ (p.total b)]
    apply p.flatPair_le _ _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans (p.subcost_one hy))]
    exact (sparse_zero hi hy hI a hB ht).trans (mul_le_mul_of_nonneg_left
      (p.subcost_diag Y) (sq_nonneg _))
  have ht₂ := flatTrunc_le hp hη hη' ht hc h hk hg a b
  have hr : ‖p.flatDistant η a b‖ ≤ remnant B η*zeta₂*p.total b*Real.sqrt (p.subcost Y) := by
    refine (p.flatDistant_le a b hB hη).trans ?_
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (remnant_pos hB η).le zeta₂_nn) hu)
      (Real.one_le_sqrt.mpr (p.subcost_one hy))
  rw [p.flatSplit η]
  simp only [add_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hz
    (ht₂.trans ?_))) hr)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (p.subcost_mean hy)) (by positivity)

lemma flatUnified (a : Frame B) (b : Coef) (hb : lives I b)
    (hi : I ⊆ small p.nLen) (hy : 1 ≤ Y) (hI : (I.card:ℝ) ≤ 3*Y)
    (hB : ∀ i, 0 < B i) (ht : Allowance (27*p.X) T)
    (hp : p.N ≤ p.C*p.D*p.R*p.S ∨ (p.N ≤ Y ∧ p.Fit a)) (hη : 0 < η) (hη' : η ≤ 1)
    (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hg : FlatPieceBound B η K) :
    ‖p.flatPair b (p.flatInner a)‖ ≤
      (100*constant B + 512*K*Real.sqrt (64*levelC C) + remnant B η*zeta₂) *
      (T^5*(p.X^η)^19) * p.total b * Real.sqrt (p.subcost Y) := by
  have ht' := ht.pos
  have hx := p.xp
  have hc' := constant_pos hB
  have hu := p.total_nn b
  have hr := mul_nonneg (remnant_pos hB η).le zeta₂_nn
  have hL : 1 ≤ (p.X^η)^19 := one_le_pow₀ (Real.one_le_rpow p.hX hη.le)
  have hT : T^4 ≤ T^5 := pow_le_pow_right₀ ht.one (by decide)
  have hT' := hT.trans (le_mul_of_one_le_right (by positivity) hL)
  by_cases ht₁ : p.N ≤ p.C*p.D*p.R*p.S
  · refine (flatSpectral a b hb hi hy hI hB ht ht₁ hη hη' hc h hk hg).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hu
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add
      (mul_le_mul (le_mul_of_one_le_left hc'.le (by norm_num)) hT' (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (by positivity)) (by positivity)))
      (le_mul_of_one_le_right hr ((one_le_pow₀ ht.one).trans hT'))
  obtain ⟨hY,hf⟩ := hp.resolve_left ht₁
  refine (flatElementary a hf b hB ht hY ht₁).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hr))
    hT' (by positivity) (by positivity)) hu) (Real.sqrt_nonneg _)

end Box

theorem interval_energy (he : 0 < ε) (hB : ∀ i, 0 < B i) :
    ∃ U : ℝ, 0 < U ∧ ∀ (p : Box) (a : Frame B) {Y : ℝ} {I : Finset ℕ},
      I ⊆ small p.nLen → 1 ≤ Y → (I.card:ℝ) ≤ 3*Y →
      (p.N ≤ p.C*p.D*p.R*p.S ∨ (p.N ≤ Y ∧ p.Fit a)) →
      p.partSq I (p.flatInner a) ≤ (U * p.X^ε)^2 * p.subcost Y := by
  let η := min 1 (ε/38)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := min_le_left .. 
  obtain ⟨R,hR,h⟩ := WattMean.uniform_bound hη hη'
  obtain ⟨K,hK,hb⟩ := flatPiece_blocks hB hR h
  obtain ⟨C,hC,hc⟩ := WattMean.uniform hη
  obtain ⟨H,hH,hH'⟩ := admissible (by positivity : 0 < ε/2)
  let J := 100*Box.constant B + 512*K*Real.sqrt (64*levelC C) + Box.remnant B η*zeta₂
  have hJ : 0 < J := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (Box.constant_pos hB)) (by positivity))
    (mul_nonneg (Box.remnant_pos hB η).le zeta₂_nn)
  refine ⟨J*H,by positivity,fun p a Y I hi hy hI hp => Box.sub_dual hi hy _ fun b hw => ?_⟩
  obtain ⟨T,ht,hT⟩ := hH' p
  refine (Box.flatUnified a b hw hi hy hI hB ht hp hη hη' hC hc hK hb).trans ?_
  rw [mul_assoc J H]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_mean p.hX hH hT (min_le_right ..)) hJ.le)
    (p.total_nn _)) (Real.sqrt_nonneg _)

end WattSum
end
