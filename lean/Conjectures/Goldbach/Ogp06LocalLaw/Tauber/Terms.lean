import Conjectures.Goldbach.Ogp06LocalLaw.Gauss.Phase

section
/-! Polynomial moments in the coordinate exp(-4π n/X) are smoothed
sums with a change of scale. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Grid
open scoped Classical Real Topology
namespace OGP.CL

def point (x : ℝ) := Real.exp (-(4*π*x))

def profile (k : ℕ) (g : ℝ → ℝ) (x : ℝ) := kernel k x * g (point x)

def test (W : ℕ → ℝ) (F : ℕ → ℕ) (U : ℝ → ℝ) (t X : ℝ) :=
  ∑ n ∈ Icc 1 (Grid.cut X), Complex.ofReal (W n/X * U (n/X)) * probe F t X n

def sharp (W : ℕ → ℝ) (F : ℕ → ℕ) (t X : ℝ) :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, Complex.ofReal (W n/X) * probe F t X n

def meanAt (W : ℕ → ℝ) (X : ℝ) := (∑ n ∈ Icc 1 ⌊X⌋₊, W n)/X

variable {X Y : ℝ} {k n : ℕ} {a : ℕ → ℂ}

lemma sharp_zero (W : ℕ → ℝ) (F : ℕ → ℕ) (X : ℝ) : sharp W F 0 X = (meanAt W X:ℂ) := by
  simp only [sharp,probe_zero,mul_one,meanAt,sum_div,Complex.ofReal_sum]

lemma point_range (hx : 0 ≤ X) : point X ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

lemma moment_term (a : ℕ → ℂ) (k m n : ℕ) (hx : 0 < X) :
    (dataAt k a X).w n * point (n/X)^m =
      (dataAt k a (X/(m+1:ℝ))).w n / (m+1:ℝ)^k := by
  rw [weight_eq k a hx,weight_eq k a (by positivity),point,
    ← Real.exp_nat_mul,div_mul_eq_mul_div, mul_assoc,← Real.exp_add,div_pow]
  have he : -(4*π*n/X) + m * (-(4*π*(n/X))) = -(4*π*n/(X/(m+1:ℝ))) := by
    rw [div_div_eq_mul_div]
    ring
  rw [he]
  field_simp

lemma moment_test (a : ℕ → ℂ) (hk : 2 ≤ k) (F : ℕ → ℕ) (t : ℝ) (m : ℕ) (hx : 0 < X) :
    test (wt k a) F (profile k (fun v => v^m)) t X =
    (∑ n ∈ Icc 1 (Grid.cut X),
      Complex.ofReal ((dataAt k a (X/(m+1:ℝ))).w n) * probe F t X n) /
        Complex.ofReal ((m+1:ℝ)^k) := by
  rw [test,sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [profile,← mul_assoc,← data_weight hk a hx (mem_Icc.mp hn).1,
    moment_term a k m n hx,Complex.ofReal_div,div_mul_eq_mul_div]

lemma tail_small {N : ℕ} (f : Wave N k a) :
    ∀ᶠ Y : ℝ in atTop, ∀ n : ℕ, Grid.cut Y < n →
    (dataAt k a Y).w n ≤ 1/Y * (1/(n:ℝ)^2) := by
  filter_upwards [tail_point f,eventually_ge_atTop 1] with Y h hy n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hb := h n hn
  have h1 := hb.trans ((mul_le_of_le_one_right (by positivity)
    (div_le_self zero_le_one (one_le_pow₀ hn1))).trans (div_le_self zero_le_one hy))
  exact (pow_le_of_le_one (norm_nonneg _) h1 (by decide : (2:ℕ) ≠ 0)).trans hb

lemma tail_bound {N : ℕ} (f : Wave N k a) :
    ∀ᶠ Y : ℝ in atTop, ∀ X ≥ Y, ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ = 1) →
    ‖(∑ n ∈ Icc 1 (Grid.cut X), Complex.ofReal ((dataAt k a Y).w n)*g n)
      - (dataAt k a Y).valC g‖ ≤ (1/Y)*reciprocalSum := by
  filter_upwards [tail_small f,eventually_gt_atTop 0] with Y h hy X hx g hg
  have hs : Icc 1 (Grid.cut Y) ⊆ Icc 1 (Grid.cut X) :=
    Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow hy.le hx (by norm_num : (0:ℝ) ≤ 11/10)))
  let S := Icc 1 (Grid.cut X) \ Icc 1 (Grid.cut Y)
  have hu : ∑ n ∈ S, 1/(n:ℝ)^2 ≤ reciprocalSum :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum S fun _ _ => by positivity
  rw [Sample.valC]
  change ‖_ - ∑ n ∈ Icc 1 (Grid.cut Y), _‖ ≤ _
  rw [← sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn,hny⟩ := mem_sdiff.mp hn
  rw [norm_mul,hg,mul_one,Complex.norm_real,Real.norm_of_nonneg (by exact sq_nonneg _)]
  exact h _ (lt_of_not_ge fun he => hny (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,he⟩))

end OGP.CL
end
end

section
/-! Convergence for any polynomial in the exponentially damped coordinate. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Grid
open scoped Classical Real Topology
namespace OGP.CL

def Suitable (W : ℕ → ℝ) (F : ℕ → ℕ) (U : ℝ → ℝ) :=
  ∃ B : ℝ, ∀ t : ℝ, Tendsto (test W F U t) atTop (𝓝 ((B:ℂ)*normal t))

variable {X M : ℝ} {N k : ℕ} {h : ℤ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    {W : ℕ → ℝ} {F : ℕ → ℕ} {U V : ℝ → ℝ}

theorem moment (f : Form N k χ a) (hh : h ≠ 0)
    (hm : Tendsto (fun X => (dataAt k a X).total) atTop (𝓝 M)) (m : ℕ) :
    Suitable (wt k a) (trimCount N h) (profile k (fun v => v^m)) := by
  let c : ℝ := m+1
  have hc : 0 < c := by unfold c; positivity
  have hc1 : 1 ≤ c := by unfold c; simp
  refine ⟨M/c^k,fun t => ?_⟩
  let g (X : ℝ) :=
    ∑ n ∈ Icc 1 (Grid.cut X), Complex.ofReal ((dataAt k a (X/c)).w n) *
      probe (trimCount N h) t X n
  have hu : Tendsto (fun X : ℝ => X/c) atTop atTop := tendsto_id.atTop_div_const hc
  have hz : Tendsto (fun X : ℝ => 1/(X/c)*reciprocalSum) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hu).mul_const reciprocalSum
  have hg : Tendsto g atTop (𝓝 ((M:ℂ)*normal t)) := by
    refine approach (smooth_scale f hh hm t hc) (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz)
    filter_upwards [hu.eventually (tail_bound f.wave),eventually_ge_atTop 0] with X ht hx
    exact ht X (div_le_self hx hc1) _ (probe_norm _ _ _)
  rw [Complex.ofReal_div,div_mul_eq_mul_div]
  refine (hg.div_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  exact (moment_test a f.weight _ t m hx).symm

lemma Suitable.add (hu : Suitable W F U) (hv : Suitable W F V) :
    Suitable W F (fun x => U x+V x) := by
  obtain ⟨B,hB⟩ := hu
  obtain ⟨C,hC⟩ := hv
  refine ⟨B+C,fun t => ?_⟩
  rw [Complex.ofReal_add,add_mul]
  refine ((hB t).add (hC t)).congr' ?_
  filter_upwards with X
  simp only [test,mul_add,Complex.ofReal_add,add_mul,sum_add_distrib]

lemma Suitable.scale (hu : Suitable W F U) (c : ℝ) :
    Suitable W F (fun x => c*U x) := by
  obtain ⟨B,hB⟩ := hu
  refine ⟨c*B,fun t => ?_⟩
  rw [Complex.ofReal_mul,mul_assoc]
  refine ((hB t).const_mul _).congr' ?_
  filter_upwards with X
  rw [test,test,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  push_cast
  ring

theorem polynomial (f : Form N k χ a) (hh : h ≠ 0)
    (hm : Tendsto (fun X => (dataAt k a X).total) atTop (𝓝 M)) (P : Polynomial ℝ) :
    Suitable (wt k a) (trimCount N h) (profile k (fun x => P.eval x)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    funext x
    simp only [profile,Polynomial.eval_add,mul_add]
  | monomial m c =>
    convert (moment f hh hm m).scale c using 1
    funext x
    rw [profile,Polynomial.eval_monomial,profile]
    ring

end OGP.CL
end
end

section
/-! A continuous cutoff, with a narrow transition on each side.
Clamping the inverse exponential coordinate keeps every denominator positive. -/
noncomputable section
open Filter OGP.Grid
open scoped Classical Real Topology
namespace OGP.CL

def clip (x : ℝ) := min 1 (max 0 x)
def ramp (δ x : ℝ) := clip (2*x/δ-1) * clip ((1+δ-x)/δ)
def recover (δ u : ℝ) := -(Real.log (max (point (1+δ)) u))/(4*π)
def quotient (k : ℕ) (δ u : ℝ) :=
  ramp δ (recover δ u) / kernel k (max (δ/2) (recover δ u))

variable {δ x y : ℝ}

lemma clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma clip_zero (hx : x ≤ 0) : clip x = 0 := by
  rw [clip,max_eq_left hx,min_eq_right zero_le_one]

lemma clip_one (hx : 1 ≤ x) : clip x = 1 := min_eq_left (hx.trans (le_max_right _ _))

lemma ramp_bounds (δ x : ℝ) : 0 ≤ ramp δ x ∧ ramp δ x ≤ 1 :=
  ⟨mul_nonneg (clip_bounds _).1 (clip_bounds _).1,
    (mul_le_of_le_one_right (clip_bounds _).1 (clip_bounds _).2).trans (clip_bounds _).2⟩

lemma ramp_one (hd : 0 < δ) (hl : δ ≤ x) (hu : x ≤ 1) : ramp δ x = 1 := by
  have h : 2 ≤ 2*x/δ := (le_div_iff₀ hd).mpr (by linarith)
  rw [ramp,clip_one (by linarith : 1 ≤ 2*x/δ-1),one_mul]
  exact clip_one ((le_div_iff₀ hd).mpr (by linarith))

lemma ramp_left (hd : 0 < δ) (hx : x ≤ δ/2) : ramp δ x = 0 := by
  have hh := (div_le_one hd).mpr (show 2*x ≤ δ by linarith)
  rw [ramp,clip_zero (sub_nonpos.mpr hh),zero_mul]

lemma ramp_right (hd : 0 < δ) (hx : 1+δ ≤ x) : ramp δ x = 0 := by
  rw [ramp,clip_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le),mul_zero]

lemma recover_point (δ x : ℝ) : recover δ (point x) = min (1+δ) x := by
  have ha : 0 < 4*π := by positivity
  have h : max (point (1+δ)) (point x) = point (min (1+δ) x) := by
    rcases le_total (1+δ) x with h|h
    · rw [min_eq_left h]
      exact max_eq_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h ha.le)))
    rw [min_eq_right h]
    exact max_eq_right (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h ha.le)))
  rw [recover,h,point,Real.log_exp,neg_neg,mul_div_cancel_left₀ _ ha.ne']

lemma continuous_quotient (k : ℕ) (hd : 0 < δ) : Continuous (quotient k δ) := by
  have hc : Continuous (recover δ) := by
    have h (u) : max (point (1+δ)) u ≠ 0 :=
      (lt_of_lt_of_le (by exact Real.exp_pos _ : 0 < point (1+δ)) (le_max_left _ _)).ne'
    unfold recover
    fun_prop (disch := exact h _)
  have hr : Continuous (ramp δ) := by unfold ramp clip; fun_prop
  have hk : Continuous (kernel k) := by unfold kernel; fun_prop
  exact (hr.comp hc).div (hk.comp (continuous_const.max hc)) fun u =>
    (kernel_pos _ ((by positivity : 0 < δ/2).trans_le (le_max_left _ _))).ne'

lemma quotient_eq (k : ℕ) (hd : 0 < δ) (x : ℝ) :
    profile k (quotient k δ) x = ramp δ x := by
  rw [profile,quotient,recover_point]
  rcases le_total x (1+δ) with h|h
  · rw [min_eq_right h]
    rcases le_total x (δ/2) with hl|hl
    · rw [ramp_left hd hl,zero_div,mul_zero]
    rw [max_eq_right hl,mul_div_cancel₀ _ (kernel_pos k ((by positivity : 0 < δ/2).trans_le hl)).ne']
  rw [min_eq_left h,ramp_right hd le_rfl,ramp_right hd h,zero_div,mul_zero]

end OGP.CL
end
end

section
/-! Polynomial approximation costs at most the uniform error times the
total mass of the smoothed sample. -/
noncomputable section
open Finset Filter OGP.Grid
open scoped Classical Real Topology
namespace OGP.CL

variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    {h : ℤ} {δ X ε M : ℝ} {g j : ℝ → ℝ}

lemma profiles_close (hk : 2 ≤ k) (a : ℕ → ℂ) (F : ℕ → ℕ) (t : ℝ) (hx : 0 < X)
    (he : ∀ v ∈ Set.Icc (0:ℝ) 1, |g v-j v| ≤ ε) :
    ‖test (wt k a) F (profile k g) t X - test (wt k a) F (profile k j) t X‖ ≤
      (dataAt k a X).total*ε := by
  rw [test,test,← sum_sub_distrib,Gain.Pairs.Sample.total,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  have hn0 := (mem_Icc.mp hn).1
  have h₀ := wt_nonneg (k := k) (a := a) n
  have hn' : 0 < (n:ℝ)/X := div_pos (Nat.cast_pos.mpr hn0) hx
  rw [← sub_mul,← Complex.ofReal_sub,← mul_sub,profile,profile,← mul_sub,
    norm_mul,probe_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    ← mul_assoc,← data_weight hk a hx hn0,abs_mul,abs_of_nonneg (show 0 ≤ (dataAt k a X).w n from
      sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (he _ (point_range hn'.le)) (sq_nonneg _)

def Near (W : ℕ → ℝ) (F : ℕ → ℕ) (U : ℝ → ℝ) (δ B : ℝ) : Prop :=
  ∀ t : ℝ, ∀ᶠ X : ℝ in atTop, ‖test W F U t X - (B:ℂ)*normal t‖ ≤ δ

theorem near_ramp (f : Form N k χ a) (hh : h ≠ 0)
    (hm : Tendsto (fun X => (dataAt k a X).total) atTop (𝓝 M)) (hd : 0 < δ) :
    ∃ B : ℝ, Near (wt k a) (trimCount N h) (ramp δ) δ B := by
  obtain ⟨D,hD,hu⟩ := total_limit f.wave
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 (quotient k δ)
    (continuous_quotient k hd).continuousOn (δ/(2*D)) (by positivity)
  obtain ⟨B,hB⟩ := polynomial f hh hm P
  refine ⟨B,fun t => ?_⟩
  filter_upwards [eventually_gt_atTop 0,(Metric.tendsto_nhds.mp (hB t) _ (half_pos hd))]
    with X hx hb
  rw [dist_eq_norm] at hb
  have hv := profiles_close f.weight a (trimCount N h) t hx
    (g := quotient k δ) (j := fun v => P.eval v)
    (fun v hv => (abs_sub_comm _ _).le.trans (hP v hv).le)
  rw [show profile k (quotient k δ) = ramp δ from funext (quotient_eq k hd)] at hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hv.trans (mul_le_mul_of_nonneg_right (hu X hx) (by positivity))) hb.le).trans_eq ?_)
  field_simp
  ring

end OGP.CL
end
end

section
/-! Compare the mass of a ramp at two nearby scales with the mass
of the sharp interval between them. -/
noncomputable section
open Finset Filter
open scoped Classical Real Topology
namespace OGP.CL

def mass (W : ℕ → ℝ) (δ X : ℝ) :=
  ∑ n ∈ Icc 1 (Grid.cut X), W n / X * ramp δ (n/X)

variable {W : ℕ → ℝ} {F : ℕ → ℕ} {X Y B δ D : ℝ}

lemma test_zero (W : ℕ → ℝ) (F : ℕ → ℕ) (δ X : ℝ) :
    test W F (ramp δ) 0 X = (mass W δ X:ℂ) := by
  simp only [test,probe_zero,mul_one,mass,Complex.ofReal_sum]

lemma Near.at_zero (hb : Near W F (ramp δ) δ B) :
    ∀ᶠ X : ℝ in atTop, |mass W δ X-B| ≤ δ := by
  filter_upwards [hb 0] with X h
  simpa only [test_zero,show normal 0 = 1 by simp [normal],Complex.ofReal_one,mul_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h

lemma upper_scaled (hd : 0 ≤ D) (hu : ∀ m : ℕ, ∑ n ∈ Ioc 0 m, W n ≤ D*m)
    (hx : 0 < X) (hy : 0 ≤ Y) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, W n/X ≤ D*Y/X := by
  rw [← sum_div,show Icc 1 ⌊Y⌋₊ = Ioc 0 ⌊Y⌋₊ by ext; simp; omega]
  exact div_le_div_of_nonneg_right ((hu _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hy) hd)) hx.le

lemma mean_upper (hd : 0 ≤ D) (hu : ∀ m : ℕ, ∑ n ∈ Ioc 0 m, W n ≤ D*m)
    (hx : 0 < X) : meanAt W X ≤ D := by
  rw [meanAt,sum_div]
  exact (upper_scaled hd hu hx hx.le).trans_eq (mul_div_cancel_right₀ _ hx.ne')

lemma ramp_lower (hW : ∀ n, 0 ≤ W n) (hd : 0 < δ) (hx : 0 < X) :
    mass W δ (X/(1+δ)) ≤ (1+δ)*meanAt W X := by
  let Y := X/(1+δ)
  have hy : 0 < Y := by unfold Y; positivity
  have he : (1+δ)*Y = X := mul_div_cancel₀ _ (by positivity)
  let S := (Icc 1 (Grid.cut Y)).filter (· ≤ ⌊X⌋₊)
  let g (n : ℕ) := W n/Y * ramp δ (n/Y)
  have hs : S ⊆ Icc 1 ⌊X⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have hh : mass W δ Y = ∑ n ∈ S, g n := by
    refine (sum_subset (filter_subset _ _) (fun n hn hn' => ?_)).symm
    have ht : ⌊X⌋₊ < n := lt_of_not_ge fun h => hn' (mem_filter.mpr ⟨hn,h⟩)
    have hq : 1+δ ≤ n/Y := (le_div_iff₀ hy).mpr (he.le.trans ((Nat.floor_lt hx.le).mp ht).le)
    rw [ramp_right hd hq,mul_zero]
  change mass W δ Y ≤ _
  rw [hh,meanAt,sum_div,mul_sum]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs fun n _ _ => mul_nonneg
    (div_nonneg (hW _) hy.le) (ramp_bounds _ _).1) (sum_le_sum fun n _ => ?_)
  exact (mul_le_of_le_one_right (div_nonneg (hW n) hy.le) (ramp_bounds _ _).2).trans_eq
    (by unfold Y; rw [div_div_eq_mul_div,mul_comm (W n),mul_div_assoc])

lemma Near.discrepancy (hb : Near W F (ramp δ) δ B) (hW : ∀ n, 0 ≤ W n)
    (hd : 0 < δ) (hD : 0 ≤ D) (hu : ∀ m : ℕ, ∑ n ∈ Ioc 0 m, W n ≤ D*m) :
    ∀ᶠ X : ℝ in atTop, mass W δ X - meanAt W X ≤ 2*δ+D*δ := by
  have ht : Tendsto (fun X : ℝ => X/(1+δ)) atTop atTop := tendsto_id.atTop_div_const (by positivity)
  filter_upwards [eventually_gt_atTop 0,hb.at_zero,ht.eventually hb.at_zero]
    with X hx h₁ h₂
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,ramp_lower hW hd hx,
    mul_le_mul_of_nonneg_right (mean_upper hD hu hx) hd.le]

end OGP.CL
end
end

section
/-! Only the small lower end of the ramp can cost mass inside
the sharp interval. The upper end is then controlled by total mass. -/
noncomputable section
open Finset Filter
open scoped Classical Real Topology
namespace OGP.CL

variable {W : ℕ → ℝ} {F : ℕ → ℕ} {X B δ D : ℝ}

def hard (W : ℕ → ℝ) (X : ℝ) (n : ℕ) := if n ≤ ⌊X⌋₊ then W n/X else 0
def low (W : ℕ → ℝ) (δ X : ℝ) (n : ℕ) := if n ≤ ⌊δ*X⌋₊ then W n/X else 0

lemma hard_support (hx : 1 ≤ X) :
    (Icc 1 (Grid.cut X)).filter (· ≤ ⌊X⌋₊) = Icc 1 ⌊X⌋₊ := by
  have hs := (Grid.cut_bounds hx).1
  ext
  simp only [mem_filter,mem_Icc]
  omega

lemma hard_sum (W : ℕ → ℝ) (hx : 1 ≤ X) :
    ∑ n ∈ Icc 1 (Grid.cut X), hard W X n = meanAt W X := by
  simp only [hard,← sum_filter,hard_support hx,meanAt,sum_div]

lemma hard_test (W : ℕ → ℝ) (F : ℕ → ℕ) (t : ℝ) (hx : 1 ≤ X) :
    sharp W F t X = ∑ n ∈ Icc 1 (Grid.cut X), Complex.ofReal (hard W X n)*probe F t X n := by
  simp only [hard,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,← sum_filter,
    hard_support hx,sharp]

lemma low_weight (hW : ∀ n, 0 ≤ W n) (hx : 0 < X) (hd : 0 < δ) (hD : 0 ≤ D)
    (hu : ∀ m : ℕ, ∑ n ∈ Ioc 0 m, W n ≤ D*m) :
    ∑ n ∈ Icc 1 (Grid.cut X), low W δ X n ≤ D*δ := by
  simp only [low,← sum_filter]
  have hs : (Icc 1 (Grid.cut X)).filter (· ≤ ⌊δ*X⌋₊) ⊆ Icc 1 ⌊δ*X⌋₊ :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs fun n _ _ => div_nonneg (hW n) hx.le).trans ?_
  exact (upper_scaled hD hu hx (by positivity : 0 ≤ δ*X)).trans_eq
    (by rw [← mul_assoc,mul_div_cancel_right₀ _ hx.ne'])

lemma ramp_error (hW : ∀ n, 0 ≤ W n) (hx : 0 < X) (hd : 0 < δ) (n : ℕ) :
    |W n/X*ramp δ (n/X) - hard W X n| ≤
      W n/X*ramp δ (n/X) - hard W X n + 2*low W δ X n := by
  have hp := div_nonneg (hW n) hx.le
  have ht := mul_nonneg hp (ramp_bounds δ (n/X)).1
  by_cases hl : n ≤ ⌊δ*X⌋₊
  · have hh : hard W X n ≤ W n/X := by unfold hard; split <;> first | exact le_rfl | exact hp
    rw [low,ite_eq_left hl,abs_le]
    constructor <;> linarith only [hh,ht,hp]
  rw [low,ite_eq_right hl,mul_zero,add_zero,hard]
  apply le_of_eq
  apply abs_of_nonneg
  split
  next hn =>
    have h₁ : δ ≤ n/X := (le_div_iff₀ hx).mpr ((Nat.floor_lt (by positivity)).mp (lt_of_not_ge hl)).le
    have h₂ : (n:ℝ)/X ≤ 1 := (div_le_one hx).mpr ((Nat.le_floor_iff hx.le).mp hn)
    rw [ramp_one hd h₁ h₂,mul_one,sub_self]
  simpa only [sub_zero] using ht

theorem test_error (hW : ∀ n, 0 ≤ W n) (hx : 1 ≤ X) (hd : 0 < δ) (hD : 0 ≤ D)
    (hu : ∀ m : ℕ, ∑ n ∈ Ioc 0 m, W n ≤ D*m) (F : ℕ → ℕ) (t : ℝ) :
    ‖sharp W F t X - test W F (ramp δ) t X‖ ≤ mass W δ X - meanAt W X + 2*(D*δ) := by
  have hp := zero_lt_one.trans_le hx
  rw [norm_sub_rev,test,hard_test W F t hx,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((sum_le_sum (s := Icc 1 (Grid.cut X)) (fun n _ => ramp_error hW hp hd n)).trans ?_)
  · refine sum_le_sum fun n _ => ?_
    rw [← sub_mul,norm_mul,probe_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [sum_add_distrib,sum_sub_distrib,hard_sum W hx,← mul_sum,mass]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (low_weight hW hp hd hD hu) (by norm_num))

def SharpNear (W : ℕ → ℝ) (F : ℕ → ℕ) (ε B : ℝ) : Prop :=
  ∀ t : ℝ, ∀ᶠ X : ℝ in atTop, ‖sharp W F t X - (B:ℂ)*normal t‖ ≤ ε

theorem Near.sharp_bound (hb : Near W F (ramp δ) δ B) (hW : ∀ n, 0 ≤ W n)
    (hd : 0 < δ) (hD : 0 ≤ D) (hu : ∀ m : ℕ, ∑ n ∈ Ioc 0 m, W n ≤ D*m) :
    SharpNear W F ((3+3*D)*δ) B := by
  intro t
  filter_upwards [eventually_ge_atTop 1,hb.discrepancy hW hd hD hu,hb t] with X hx he ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (test_error hW hx hd hD hu F t) ht).trans ?_)
  linarith only [he]

end OGP.CL
end
end

section
/-! The real sharp mean and the central limit have the same coefficient.
The coefficient equals the frozen natural-index limUnder. -/
noncomputable section
open Finset Filter
open scoped Classical Real Topology
namespace OGP.CL

def mean (W : ℕ → ℝ) := limUnder atTop
  (fun X : ℕ => (∑ n ∈ Icc 1 X, W n)/(X:ℝ))

def Coherent (W : ℕ → ℝ) (F : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, SharpNear W F ε B

variable {W : ℕ → ℝ} {F : ℕ → ℕ} {B ε : ℝ} {N k : ℕ}
    {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {h : ℤ}

lemma SharpNear.real (hb : SharpNear W F ε B) :
    ∀ᶠ X : ℝ in atTop, |meanAt W X-B| ≤ ε := by
  filter_upwards [hb 0] with X h
  simpa only [sharp_zero,show normal 0 = 1 by simp [normal],Complex.ofReal_one,mul_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h

theorem coherent (f : Form N k χ a) (hh : h ≠ 0) : Coherent (wt k a) (trimCount N h) := by
  obtain ⟨M,_,hm⟩ := Grid.convergence f
  obtain ⟨D,hD,h⟩ := f.weights.upper
  intro ε he
  have hu : 0 < 3+3*D := by positivity
  have hd := div_pos he hu
  obtain ⟨B,hB⟩ := near_ramp f hh hm hd
  have hb := hB.sharp_bound wt_nonneg hd hD.le h
  rw [mul_div_cancel₀ _ hu.ne'] at hb
  exact ⟨B,hb⟩

lemma Coherent.cauchy (h : Coherent W F) : Cauchy (map (meanAt W) atTop) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨B,hB⟩ := h (ε/3) (by positivity)
  refine ⟨{x : ℝ | |x-B| ≤ ε/3},mem_map.mpr hB.real,?_⟩
  intro x hx y hy
  rw [Real.dist_eq]
  have hh : |x-B| + |B-y| ≤ ε/3 + ε/3 :=
    by exact add_le_add hx (by rw [abs_sub_comm]; exact hy)
  exact (abs_sub_le _ B _).trans_lt (hh.trans_lt (by linarith))

theorem Coherent.mean_limit (h : Coherent W F) : Tendsto (meanAt W) atTop (𝓝 (mean W)) := by
  obtain ⟨M,hM⟩ := cauchy_iff_exists_le_nhds.mp h.cauchy
  change Tendsto (meanAt W) atTop (𝓝 M) at hM
  have hh : mean W = M := by
    have hn : Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, W n)/(X:ℝ)) atTop (𝓝 M) := by
      simpa only [Function.comp_def,meanAt,Nat.floor_natCast] using
        hM.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact hn.limUnder_eq
  rwa [hh]

lemma normal_le (t : ℝ) : normal t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem Coherent.limit (h : Coherent W F) (t : ℝ) :
    Tendsto (sharp W F t) atTop (𝓝 ((mean W:ℂ)*normal t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := h (ε/3) (by positivity)
  have hh : |mean W - B| ≤ ε/3 :=
    le_of_tendsto ((h.mean_limit.sub_const B).abs) hB.real
  have hb : ‖(B:ℂ)*normal t - (mean W:ℂ)*normal t‖ ≤ ε/3 := by
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
      Complex.norm_real,Real.norm_of_nonneg (normal_pos _).le]
    exact (mul_le_of_le_one_right (abs_nonneg _) (normal_le _)).trans hh
  filter_upwards [hB t] with X hx
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_le_add hx hb).trans_lt (by linarith))

theorem sharp_limit (f : Form N k χ a) (hh : h ≠ 0) (t : ℝ) :
    Tendsto (sharp (wt k a) (trimCount N h) t) atTop (𝓝 ((mean (wt k a):ℂ)*normal t)) :=
  (coherent f hh).limit t

end OGP.CL
end
end
