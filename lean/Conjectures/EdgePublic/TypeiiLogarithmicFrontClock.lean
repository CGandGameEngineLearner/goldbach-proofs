import Mathlib

theorem Conjectures.EdgePublic.TypeiiLogarithmicFrontClock : (by
  classical
  exact (∀ (T V : ℝ → ℝ) (M c C : ℝ), 0 < M → 0 < c → c ≤ C →
  (∀ᶠ R in Filter.atTop, HasDerivAt T (V R) R ∧
    c * Real.exp (R/M) / Real.sqrt R ≤ V R ∧
    V R ≤ C * Real.exp (R/M) / Real.sqrt R) →
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ R in Filter.atTop, 1 < T R ∧
    |R - M * (Real.log (T R) + Real.log (Real.log (T R))/2)| ≤ K)) := by
  intro T V M c C hM hc hC hex
  have hCp : 0 < C := hc.trans_le hC
  let F := fun x : ℝ => Real.exp (x/M - Real.log x/2)
  let q := fun x : ℝ => F x * (1/M - x⁻¹/2)
  have fp : ∀ x, 0 < F x := fun x => Real.exp_pos _
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.1 (hex.and (Filter.eventually_ge_atTop M))
  have key (x : ℝ) (hx : a ≤ x) :
      HasDerivAt F (q x) x ∧ HasDerivAt T (V x) x ∧
        M*c*q x ≤ V x ∧ V x ≤ 2*M*C*q x := by
    obtain ⟨⟨ht,hl,hu⟩,hm⟩ := ha x hx
    have xp : 0 < x := hM.trans_le hm
    refine ⟨(((hasDerivAt_id' x).div_const M).sub
      ((Real.hasDerivAt_log xp.ne').div_const 2)).exp, ht, ?_⟩
    have fe : F x = Real.exp (x/M) / Real.sqrt x := by
      dsimp [F]
      rw [Real.exp_sub, ← Real.log_sqrt xp.le, Real.exp_log (Real.sqrt_pos_of_pos xp)]
    rw [mul_div_assoc, ← fe] at hl hu
    have qr : 1/2 * F x ≤ M * q x ∧ M * q x ≤ F x := by
      dsimp [q]
      constructor <;> field_simp <;> nlinarith only [mul_le_mul_of_nonneg_right hm (fp x).le,
        mul_pos hM (fp x)]
    constructor
    · exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left qr.2 hc.le]) hl
    · exact le_trans hu (by nlinarith only [mul_le_mul_of_nonneg_left qr.1 hCp.le])
  have mono (f g : ℝ → ℝ) (hg : ∀ x, a ≤ x → HasDerivAt f (g x) x ∧ 0 ≤ g x)
      (x : ℝ) (hx : a ≤ x) : f a ≤ f x := by
    have h : MonotoneOn f (Set.Ici a) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici a)
        (fun t ht => (hg t ht).1.continuousAt.continuousWithinAt)
        (fun t ht => (hg t (interior_subset ht)).1.hasDerivWithinAt)
        (fun t ht => (hg t (interior_subset ht)).2)
    exact h (Set.mem_Ici.mpr (le_refl a)) hx hx
  have ml := mono (fun x => T x - M*c*F x) (fun x => V x - M*c*q x)
    (fun x hx => ⟨(key x hx).2.1.sub ((key x hx).1.const_mul _), sub_nonneg.mpr (key x hx).2.2.1⟩)
  have mu := mono (fun x => 2*M*C*F x - T x) (fun x => 2*M*C*q x - V x)
    (fun x hx => ⟨((key x hx).1.const_mul _).sub (key x hx).2.1, sub_nonneg.mpr (key x hx).2.2.2⟩)
  have hlog : ∀ᶠ (x : ℝ) in Filter.atTop, Real.log x ≤ x/M/2 := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/(2*M) by positivity),
      Filter.eventually_ge_atTop (1:ℝ)] with x h hx
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos (show 0 < x by linarith)] at h
    exact (le_abs_self _).trans (h.trans_eq (by ring))
  have grow (z : ℝ) : ∀ᶠ (x : ℝ) in Filter.atTop, z ≤ x/M := by
    filter_upwards [Filter.eventually_ge_atTop (z*M)] with x hx using (le_div_iff₀ hM).2 hx
  have far : Filter.Tendsto F Filter.atTop Filter.atTop := by
    apply Real.tendsto_exp_atTop.comp (f := fun x : ℝ => x/M - Real.log x/2)
    refine Filter.tendsto_atTop.2 fun z => ?_
    filter_upwards [hlog, grow (2*z), grow 0] with x h hx hz
    linarith
  let b := M*c/2
  let d := 4*M*C
  have bp : 0 < b := by dsimp [b]; positivity
  have dp : 0 < d := by dsimp [d]; positivity
  let A := M*(Real.log b + Real.log (1/(2*M))/2)
  let B := M*(Real.log d + Real.log (2/M)/2)
  refine ⟨1+|A|+|B|, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop a, Filter.eventually_gt_atTop (1:ℝ), hlog,
    grow (-4*Real.log b), grow (Real.log d),
    far.eventually (Filter.eventually_ge_atTop ((M*c*F a - T a)/b)),
    far.eventually (Filter.eventually_ge_atTop ((T a - 2*M*C*F a)/(2*M*C)))]
    with x hx hx1 hl hlo hhi hb hd
  have xp : 0 < x := by linarith
  have xp' : 0 < x/M := by positivity
  have lo : b * F x ≤ T x := by
    have h := (div_le_iff₀ bp).1 hb
    dsimp [b] at h ⊢
    linarith only [h, ml x hx]
  have hi : T x ≤ d * F x := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*M*C)).1 hd
    dsimp [d]
    linarith only [h, mu x hx]
  have tp := (mul_pos bp (fp x)).trans_le lo
  have lf := Real.log_le_log (mul_pos bp (fp x)) lo
  have uf := Real.log_le_log tp hi
  rw [Real.log_mul bp.ne' (fp x).ne', show Real.log (F x) = _ from Real.log_exp _] at lf
  rw [Real.log_mul dp.ne' (fp x).ne', show Real.log (F x) = _ from Real.log_exp _] at uf
  have lt1 : x*(1/(2*M)) ≤ Real.log (T x) := by
    rw [show x*(1/(2*M)) = x/M/2 by ring]
    linarith only [lf, hlo, hl]
  have lt2 : Real.log (T x) ≤ x*(2/M) := by
    rw [show x*(2/M) = 2*(x/M) by ring]
    linarith only [uf,hhi,Real.log_pos hx1]
  have pl : 0 < Real.log (T x) := lt_of_lt_of_le (by positivity) lt1
  have ll := Real.log_le_log (by positivity) lt1
  have uu := Real.log_le_log pl lt2
  rw [Real.log_mul xp.ne' (by positivity)] at ll
  rw [Real.log_mul xp.ne' (by positivity)] at uu
  have comb : A ≤ M*(Real.log (T x) + Real.log (Real.log (T x))/2) - x ∧
      M*(Real.log (T x) + Real.log (Real.log (T x))/2) - x ≤ B := by
    have he : M*(x/M) = x := by field_simp
    dsimp [A,B]
    constructor
    · linarith only [he, mul_le_mul_of_nonneg_left lf hM.le, mul_le_mul_of_nonneg_left ll hM.le]
    · linarith only [he, mul_le_mul_of_nonneg_left uf hM.le, mul_le_mul_of_nonneg_left uu hM.le]
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · by_contra! hh
    have hk := Real.log_le_log tp hh
    rw [Real.log_one] at hk
    exact pl.not_ge hk
  · linarith only [comb.2,le_abs_self B,abs_nonneg A]
  · linarith only [comb.1,neg_le_abs A,abs_nonneg B]
