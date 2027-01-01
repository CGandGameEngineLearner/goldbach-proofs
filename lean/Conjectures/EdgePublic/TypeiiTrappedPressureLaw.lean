import Mathlib

open Set Filter Topology

theorem Conjectures.EdgePublic.TypeiiTrappedPressureLaw : (by
  classical
  exact (∀ p : ℝ → ℝ, ContinuousOn p (Set.Ioi 0) →
  (∀ z : ℝ, 0 < z → IntervalIntegrable (fun u => p u / u) MeasureTheory.volume 0 z) →
  (∀ z : ℝ, 0 < z →
    IsGreatest ((fun r : ℝ => r * (1 + Real.log (2*z/r)) - Real.pi*r^2) '' Set.Ici 0)
      (2 * ∫ u in (0:ℝ)..z, p u / u)) →
  ∀ z : ℝ, 0 < z → 0 < p z ∧ p z * Real.exp (4*Real.pi*p z) = z)) := by
  intro p hp hi hm z hz
  let F := fun y r : ℝ => r * (1 + Real.log (2*y/r)) - Real.pi*r^2
  let G := fun y : ℝ => 2 * ∫ u in (0:ℝ)..y, p u / u
  obtain ⟨r, hr, he⟩ := (hm z hz).1
  change 0 ≤ r at hr
  change F z r = G z at he
  have major (y a : ℝ) (hy : 0 < y) (ha : 0 ≤ a) : F y a ≤ G y :=
    (hm y hy).2 ⟨a, ha, rfl⟩
  have hrp : 0 < r := by
    by_contra! h
    have hr0 := le_antisymm h hr
    have hg : G z = 0 := by rw [← he, hr0]; simp [F]
    let a := min z (1 / (2 * Real.pi))
    have ha : 0 < a := by unfold a; positivity
    have haz : a ≤ z := min_le_left _ _
    have hal : 0 ≤ Real.log (2*z/a) :=
      Real.log_nonneg ((le_div_iff₀ ha).2 (by linarith))
    have hap : a * (2 * Real.pi) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).1 (min_le_right _ _)
    have hbad := (major z a hz ha.le).trans_eq hg
    unfold F at hbad
    nlinarith [mul_nonneg ha.le hal, mul_le_mul_of_nonneg_left hap ha.le]
  have hmax : IsLocalMax (F z) r := by
    filter_upwards [lt_mem_nhds hrp] with a ha
    exact (major z a hz (le_of_lt ha)).trans_eq he.symm
  have hDr : HasDerivAt (F z) (Real.log (2*z/r) - 2 * Real.pi * r) r := by
    have hd := ((hasDerivAt_const r (2*z)).fun_div (hasDerivAt_id' r) hrp.ne').log
      (by dsimp; positivity)
    convert ((hasDerivAt_id' r).mul (hd.const_add 1)).sub
      ((hasDerivAt_pow 2 r).const_mul Real.pi) using 1
    norm_num
    field_simp
    ring
  have heq := hmax.hasDerivAt_eq_zero hDr
  have hmin : IsLocalMin (fun y => G y - F y r) z := by
    filter_upwards [lt_mem_nhds hz] with y hy
    change G z - F z r ≤ G y - F y r
    rw [he, sub_self]
    exact sub_nonneg.mpr (major y r hy hr)
  have hcont : ContinuousOn (fun u => p u / u) (Ioi 0) :=
    hp.div continuousOn_id (fun x hu => (show 0 < x from hu).ne')
  have hDG : HasDerivAt G (2 * (p z / z)) z :=
    (intervalIntegral.integral_hasDerivAt_right (hi z hz)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi z hz)
      (hcont.continuousAt (isOpen_Ioi.mem_nhds hz))).const_mul 2
  have hDF : HasDerivAt (fun y => F y r) (r / z) z := by
    have hd := (((hasDerivAt_id' z).const_mul 2).div_const r).log (by dsimp; positivity)
    convert ((hd.const_add 1).const_mul r).sub_const (Real.pi*r^2) using 1
    field_simp
  have hzero := hmin.hasDerivAt_eq_zero (hDG.sub hDF)
  have hpz : 2 * p z = r := by
    field_simp at hzero
    linarith
  have hlog : 4 * Real.pi * p z = Real.log (2*z/r) := by
    rw [← hpz] at heq ⊢
    linarith
  refine ⟨by linarith, ?_⟩
  rw [hlog, Real.exp_log (by positivity)]
  field_simp
  nlinarith [congrArg (fun u : ℝ => u * z) hpz]
