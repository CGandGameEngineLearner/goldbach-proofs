import Mathlib
noncomputable section
open MeasureTheory Filter Topology
namespace HRD31

def P (z w : ℂ) := Complex.exp (((-Real.pi*‖z-w‖^2/2:ℝ):ℂ) -
 Complex.I*(Real.pi*(z.re*w.im-z.im*w.re):ℝ))

def K (c : ℝ) (z w : ℂ) := P z w * ((c-Real.log (Real.pi*‖z-w‖^2))/(4*Real.pi):ℝ)

def major (c : ℝ) (x : ℂ) : ℝ :=
  Real.exp (-Real.pi*‖x‖^2/2) * |(c-Real.log (Real.pi*‖x‖^2))/(4*Real.pi)|

def op (c : ℝ) (f : ℂ → ℂ) (z : ℂ) := ∫ w : ℂ, K c z w * f w

def cub (x : ℂ) := ((‖x‖^2-1:ℝ):ℂ) * x

end HRD31
end



noncomputable section
open MeasureTheory Filter Topology
namespace HRD31

theorem radialLogBound (c x : ℝ) (hx : 0 < x) :
    x * |c - Real.log (Real.pi * x ^ 2)| ≤
      |c - Real.log Real.pi| * x + 2 * (x ^ 2 + 1) := by
  rw [Real.log_mul Real.pi_pos.ne' (pow_ne_zero _ hx.ne'), Real.log_pow, Nat.cast_ofNat,
    ← abs_of_pos hx, ← abs_mul]
  rw [abs_of_pos hx]
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_self hx.le) hx.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.neg_inv_le_log hx.le) hx.le
  rw [mul_neg, mul_inv_cancel₀ hx.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (c - Real.log Real.pi)) hx.le
  have h₄ := mul_le_mul_of_nonneg_left (neg_le_abs (c - Real.log Real.pi)) hx.le
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg x]⟩

theorem integ (c : ℝ) : Integrable (major c) := by
  let f (x : ℝ) := Real.exp (-Real.pi * x ^ 2 / 2) *
    |(c - Real.log (Real.pi * x ^ 2)) / (4 * Real.pi)|
  apply (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := f)).mpr
  rw [Complex.finrank_real_complex]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul]
  have hb : 0 < Real.pi / 2 := by positivity
  let E (x : ℝ) := Real.exp (-(Real.pi / 2) * x ^ 2)
  have h₀ : Integrable E := integrable_exp_neg_mul_sq hb
  have h₁ : Integrable (fun x => x * E x) := integrable_mul_exp_neg_mul_sq hb
  have h₂ : Integrable (fun x => x ^ 2 * E x) := by
    simpa only [E, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hdom := ((h₁.const_mul |c - Real.log Real.pi|).add
    ((h₂.add h₀).const_mul 2)).div_const (4 * Real.pi)
  apply hdom.integrableOn.mono'
  · unfold f
    exact Measurable.aestronglyMeasurable (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  change ‖x * f x‖ ≤ (|c - Real.log Real.pi| * (x * E x) + 2 * (x ^ 2 * E x + E x)) /
    (4 * Real.pi)
  have he : 0 < E x := Real.exp_pos _
  unfold f
  rw [show -Real.pi * x ^ 2 / 2 = -(Real.pi / 2) * x ^ 2 by ring, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  calc
    _ = (x * |c - Real.log (Real.pi * x ^ 2)| * E x) / (4 * Real.pi) := by unfold E; ring
    _ ≤ ((|c - Real.log Real.pi| * x + 2 * (x ^ 2 + 1)) * E x) / (4 * Real.pi) := by
      gcongr
      exact radialLogBound c x hx
    _ = _ := by ring

end HRD31
end


noncomputable section
open MeasureTheory
namespace HRD31

theorem cub_bound (B : ℝ) (x : ℂ) (hx : ‖x‖ ≤ B) :
    ‖cub x‖ ≤ (B^2 + 1) * B := by
  rw [cub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul _ hx (norm_nonneg _) (by positivity)
  have hs : ‖x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖x‖,sq_nonneg B],by linarith⟩

theorem cub_lip (B : ℝ) (x y : ℂ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖cub x - cub y‖ ≤ (3 * B^2 + 1) * ‖x-y‖ := by
  have hb := le_trans (norm_nonneg x) hx
  have hm : |‖x‖ ^ 2 - 1| ≤ B^2+1 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) hx 2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖x‖,sq_nonneg B],by linarith⟩
  have hs : |‖x‖^2 - ‖y‖^2| ≤ ‖x-y‖ * (2*B) := by
    rw [sq_sub_sq, mul_comm (‖x‖+‖y‖), abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    exact mul_le_mul (abs_norm_sub_norm_le x y) (by linarith) (by positivity) (by positivity)
  calc
    _ = ‖((‖x‖^2-1:ℝ):ℂ) * (x-y) + ((‖x‖^2-‖y‖^2:ℝ):ℂ) * y‖ := by
      unfold cub
      push_cast
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (B^2+1) * ‖x-y‖ + (‖x-y‖ * (2*B)) * B := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
        (mul_le_mul hs hy (norm_nonneg _) (by positivity))
    _ = _ := by ring

end HRD31
end



noncomputable section
open MeasureTheory Filter Topology
namespace HRD31

theorem K_norm (c : ℝ) (z w : ℂ) : ‖K c z w‖ = major c (z-w) := by
  unfold K P major
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, sub_zero]

private theorem kernel_bound (c : ℝ) (f : ℂ → ℂ)
    (B : ℝ) (hb : ∀ w, ‖f w‖ ≤ B) (z w : ℂ) :
    ‖K c z w * f w‖ ≤ major c (z-w) * B := by
  rw [norm_mul, ← K_norm]
  exact mul_le_mul_of_nonneg_left (hb w) (norm_nonneg _)

theorem op_int (c : ℝ) (hm : Integrable (major c)) (f : ℂ → ℂ) (hf : Continuous f)
    (B : ℝ) (hb : ∀ w, ‖f w‖ ≤ B) (z : ℂ) : Integrable (fun w => K c z w * f w) := by
  apply ((hm.comp_sub_left z).mul_const B).mono'
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ hf.measurable
    unfold K P
    fun_prop
  · exact Eventually.of_forall (kernel_bound c f B hb z)

theorem op_norm (c : ℝ) (hm : Integrable (major c)) (f : ℂ → ℂ) (hf : Continuous f)
    (B : ℝ) (hb : ∀ w, ‖f w‖ ≤ B) (z : ℂ) :
    ‖op c f z‖ ≤ (∫ x, major c x) * B := by
  calc
    _ ≤ ∫ w : ℂ, ‖K c z w * f w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℂ, major c (z-w) * B :=
        integral_mono (op_int c hm f hf B hb z).norm ((hm.comp_sub_left z).mul_const B)
          (kernel_bound c f B hb z)
    _ = _ := by rw [integral_mul_const, integral_sub_left_eq_self (major c) volume z]

theorem op_cont (c : ℝ) (hm : Integrable (major c)) (f : ℂ → ℂ) (hf : Continuous f)
    (B : ℝ) (hb : ∀ w, ‖f w‖ ≤ B) : Continuous (op c f) := by
  let F := fun z x : ℂ => K c z (z-x) * f (z-x)
  have hchange : op c f = fun z => ∫ x : ℂ, F z x := by
    funext z
    exact (integral_sub_left_eq_self (fun w => K c z w * f w) volume z).symm
  rw [hchange]
  refine continuous_of_dominated ?_ ?_ (hm.mul_const B) ?_
  · intro z
    exact ((op_int c hm f hf B hb z).comp_sub_left z).aestronglyMeasurable
  · intro z
    apply Eventually.of_forall
    intro x
    simpa only [F, sub_sub_self] using kernel_bound c f B hb z (z-x)
  · apply Eventually.of_forall
    intro x
    simp only [F, K, P, sub_sub_self]
    fun_prop

end HRD31
end


namespace HRD31
open scoped BoundedContinuousFunction

theorem fp (T : (ℂ → ℂ) → ℂ → ℂ)
    (ht : ∀ f, Continuous f → (∀ z, ‖f z‖ ≤ 1) → Continuous (T f) ∧ ∀ z, ‖T f z‖ ≤ 1)
    (hl : ∀ f g, Continuous f → (∀ z, ‖f z‖ ≤ 1) →
      Continuous g → (∀ z, ‖g z‖ ≤ 1) →
      ∀ d : ℝ, (∀ z, ‖f z - g z‖ ≤ d) → ∀ z, ‖T f z - T g z‖ ≤ d/2) :
    ∃! f, Continuous f ∧ (∀ z, ‖f z‖ ≤ 1) ∧ ∀ z, f z = T f z := by
  let B := Metric.closedBall (0 : ℂ →ᵇ ℂ) 1
  have hB : IsClosed B := Metric.isClosed_closedBall
  let : CompleteSpace ↥B := hB.completeSpace_coe
  let : Nonempty ↥B := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let mk (f : ℂ → ℂ) (hc : Continuous f) (hb : ∀ z, ‖f z‖ ≤ 1) : ↥B :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hc 1 hb, by
      rw [show B = Metric.closedBall (0 : ℂ →ᵇ ℂ) 1 from rfl, Metric.mem_closedBall,
        dist_zero_right]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc zero_le_one hb⟩
  have hb (f : ↥B) (z : ℂ) : ‖f.val z‖ ≤ 1 := by
    apply (f.val.norm_coe_le_norm z).trans
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using f.property
  have hT (f : ↥B) := ht _ f.val.continuous (hb f)
  let S : ↥B → ↥B := fun f => mk (T f.val) (hT f).1 (hT f).2
  have hs : ContractingWith (1/2 : NNReal) S := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    change dist (S f).val (S g).val ≤ _
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro z
    rw [dist_eq_norm]
    have hfg (w : ℂ) : ‖f.val w - g.val w‖ ≤ dist f g := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist w
    have h := hl _ _ f.val.continuous (hb f) g.val.continuous (hb g) _ hfg z
    change ‖T f.val z - T g.val z‖ ≤ (↑(1/2 : NNReal) : ℝ) * dist f g
    norm_num
    linarith
  let f := ContractingWith.fixedPoint S hs
  have hf : S f = f := hs.fixedPoint_isFixedPt
  refine ⟨f.val, ⟨f.val.continuous, hb f, ?_⟩, ?_⟩
  · intro z
    exact congrArg (fun g : ↥B => g.val z) hf.symm
  · rintro g ⟨hgc, hgb, hg⟩
    have hg' : S (mk g hgc hgb) = mk g hgc hgb := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      exact fun z => (hg z).symm
    exact congrArg (fun a : ↥B => (a.val : ℂ → ℂ)) (hs.fixedPoint_unique hg')

end HRD31



theorem Conjectures.EdgePublic.GeoHigherLandauReduction : (by
  classical
  exact (let P := fun z w : ℂ => Complex.exp (((-Real.pi*‖z-w‖^2/2:ℝ):ℂ) -
 Complex.I*(Real.pi*(z.re*w.im-z.im*w.re):ℝ))
let c := ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * Real.log t
let R := fun z w => P z w * ((c-Real.log (Real.pi*‖z-w‖^2))/(4*Real.pi):ℝ)
∀ M : ℝ, 0 < M → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
 ∀ (p : ℂ → ℂ) (ε : ℝ), Continuous p → (∀ z, ‖p z‖ ≤ M) →
 (∀ z, (∫ w : ℂ, P z w * p w) = p z) → |ε| ≤ δ →
 let good := fun r : ℂ → ℂ => Continuous r ∧ (∀ z, ‖r z‖ ≤ 1) ∧
  ∀ z, r z = -(ε:ℂ) * ∫ w : ℂ, R z w * ((‖p w+r w‖^2-1:ℝ):ℂ)*(p w+r w)
 ∃ r, good r ∧ (∀ z, ‖r z‖ ≤ C*|ε|) ∧ ∀ v, good v → v = r)) := by
  intro P₀ c R M hM
  let B := M+1
  let D := (B^2+1)*B
  let L := 3*B^2+1
  let I := ∫ x : ℂ, HRD31.major c x
  let U := |I|+1
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  have hi : I ≤ U := (le_abs_self I).trans (le_add_of_nonneg_right zero_le_one)
  have hm := HRD31.integ c
  refine ⟨min (1/(U*D)) ((1/2)/(U*L)),U*D,by positivity,by positivity,?_⟩
  intro p ε hp hb _ hε good
  have he := (le_div_iff₀ (mul_pos hU hD)).mp (le_min_iff.mp hε).1
  have hl := (le_div_iff₀ (mul_pos hU hL)).mp (le_min_iff.mp hε).2
  let F (f : ℂ → ℂ) (x : ℂ) := HRD31.cub (p x+f x)
  let T (f : ℂ → ℂ) (z : ℂ) := -(ε:ℂ) * HRD31.op c (F f) z
  have hc (f : ℂ → ℂ) (hf : Continuous f) : Continuous (F f) := by
    unfold F HRD31.cub
    fun_prop
  have hh (f : ℂ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (z : ℂ) : ‖p z+f z‖ ≤ B :=
    (norm_add_le _ _).trans (add_le_add (hb z) (hf z))
  have hF (f : ℂ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (z : ℂ) : ‖F f z‖ ≤ D :=
    HRD31.cub_bound B _ (hh _ hf z)
  have hT (f : ℂ → ℂ) (hf : Continuous f) (h1 : ∀ z, ‖f z‖ ≤ 1) (z : ℂ) :
      ‖T f z‖ ≤ |ε| * (U*D) := by
    unfold T
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((HRD31.op_norm c hm _ (hc f hf) D (hF f h1) z).trans
      (mul_le_mul_of_nonneg_right hi hD.le)) (abs_nonneg _)
  have ht (f : ℂ → ℂ) (hf : Continuous f) (h1 : ∀ z, ‖f z‖ ≤ 1) :
      Continuous (T f) ∧ ∀ z, ‖T f z‖ ≤ 1 :=
    ⟨continuous_const.mul (HRD31.op_cont c hm _ (hc f hf) D (hF f h1)),
      fun z => (hT _ hf h1 z).trans he⟩
  have hlip (f g : ℂ → ℂ) (hf : Continuous f) (h1 : ∀ z, ‖f z‖ ≤ 1)
      (hg : Continuous g) (h2 : ∀ z, ‖g z‖ ≤ 1)
      (d : ℝ) (hd : ∀ z, ‖f z - g z‖ ≤ d) (z : ℂ) :
      ‖T f z - T g z‖ ≤ d / 2 := by
    have hd0 := (norm_nonneg _).trans (hd z)
    have hs (w : ℂ) : ‖F f w - F g w‖ ≤ L*d := by
      refine (HRD31.cub_lip B _ _ (hh f h1 w) (hh g h2 w)).trans ?_
      rw [add_sub_add_left_eq_sub]
      exact mul_le_mul_of_nonneg_left (hd w) hL.le
    have hsub : HRD31.op c (F f) z - HRD31.op c (F g) z =
        HRD31.op c (fun w => F f w - F g w) z := by
      unfold HRD31.op
      rw [← MeasureTheory.integral_sub (HRD31.op_int c hm _ (hc f hf) D (hF f h1) z)
        (HRD31.op_int c hm _ (hc g hg) D (hF g h2) z)]
      simp only [mul_sub]
    unfold T
    rw [← mul_sub, hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |ε| * (U * (L*d)) := mul_le_mul_of_nonneg_left
        ((HRD31.op_norm c hm _ ((hc f hf).sub (hc g hg)) (L*d) hs z).trans
          (mul_le_mul_of_nonneg_right hi (by positivity))) (abs_nonneg _)
      _ = |ε| * (U*L) * d := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hl hd0]
  have hg (r : ℂ → ℂ) : good r ↔ Continuous r ∧ (∀ z, ‖r z‖ ≤ 1) ∧ ∀ z, r z = T r z := by
    simp only [good, T, HRD31.op, F, HRD31.cub, HRD31.K, R, P₀, HRD31.P, mul_assoc]
  obtain ⟨r,hr,huniq⟩ := HRD31.fp T ht hlip
  refine ⟨r,(hg r).mpr hr,?_,fun v hv => huniq _ ((hg v).mp hv)⟩
  intro z
  rw [hr.2.2 z,mul_comm (U*D)]
  exact hT r hr.1 hr.2.1 z
